#!/usr/bin/env python3
"""Review quality metrics with explicit denominators; no PASS-as-truth assumption."""
import argparse, collections, json
from pathlib import Path

def rate(num, den):
    return {'numerator': num, 'denominator': den, 'rate': num / den if den else None}

def version_key(e):
    v=e.get('candidate_version') or {}
    if v.get('sha256'):
        return (e.get('attempt_id') or e['question_key'], 'sha256', v['sha256'])
    if v.get('git_commit') and v.get('source_path'):
        return (e.get('attempt_id') or e['question_key'], 'git', v['git_commit'], v['source_path'])
    return None

def covers(e, scopes):
    return scopes <= set(e.get('review_scope', [])) and all(e.get('scope_completion',{}).get(scope) is True for scope in scopes)

def classify(review_id, issue, legacy):
    annotation=legacy.get(review_id+'|'+issue['issue_id'], {})
    return (issue.get('issue_kind') or annotation.get('issue_kind', 'unclassified'),
            issue.get('metric_scope') or annotation.get('metric_scope', issue['scope']))

def summarize(events, classifications=None):
    legacy=(classifications or {}).get('issues', {})
    def alleged(rid, issue, scopes):
        kind, scope=classify(rid, issue, legacy)
        return kind=='defect_allegation' and scope in scopes
    ids=[e['event_id'] for e in events]
    if len(set(ids))!=len(ids): raise ValueError('Duplicate review event id')
    groups=collections.defaultdict(list)
    for e in events: groups[e['review_id']].append(e)
    reviews={k:next(e for e in es if e['event_type']=='review') for k,es in groups.items() if any(e['event_type']=='review' for e in es)}
    verdicts=collections.Counter(e['verdict'] for e in reviews.values())
    ready_episodes={k for k,e in reviews.items() if e.get('candidate_ready_before_review') is True}
    ready={version_key(reviews[k]) for k in ready_episodes if version_key(reviews[k]) is not None}
    ready_adjudicated=set(); math_adjudicated=set(); priority_adjudicated=set(); math_effect=set(); priority_effect=set(); issue_state={}
    effects_by_version={}; controlled={}; selected=collections.defaultdict(set)
    for k,es in groups.items():
        es.sort(key=lambda e:(e['timestamp_utc'],e['event_id']))
        for e in es:
            if e['event_type']=='control_selected': selected[e.get('control_cohort','unknown')].add(e.get('control_selection_id') or k)
            if e['event_type']=='control_completed': controlled[(e.get('control_cohort','unknown'),e.get('control_selection_id') or k)]=e
            for i in e['issues']:
                q=(k,i['issue_id']); prior=issue_state.get(q,{})
                issue_state[q]={**prior,**i}
        if k in ready_episodes and (v:=version_key(reviews[k])) is not None:
            # Explicit adjudication on a frozen version; group utility by version, not review.
            adj=[e for e in es if e['event_type']=='adjudication' and e.get('adjudication_complete') is True and e.get('adjudication_basis') not in (None,'unknown','not_applicable') and version_key(e)==v]
            if adj:
                ready_adjudicated.add(v)
                effect=adj[-1]['effect']
                # A changed version dominates an unchanged review of the same version.
                if v not in effects_by_version or effect in ('revised','held','rejected','corrected_after_publication'):
                    effects_by_version[v]=effect
                for scopes,eligible,affected in [({'mathematics','statement'},math_adjudicated,math_effect),({'priority'},priority_adjudicated,priority_effect)]:
                    scope_issues=[i for (rid,_),i in issue_state.items() if rid==k and i['scope'] in scopes]
                    if covers(reviews[k],scopes) and any(covers(e,scopes) for e in adj) and all(i['adjudication']!='unresolved' for i in scope_issues):
                        eligible.add(v)
                        if effect in ('revised','held','rejected','corrected_after_publication') and any(alleged(k,i,scopes) and i['adjudication']=='confirmed' and i['severity'] in ('critical','major') for i in scope_issues):
                            affected.add(v)
    # An objection is an initially raised issue, not a later miss.
    initial={(k,i['issue_id']) for k,e in reviews.items() for i in e['issues']}
    precision={}
    for label,scopes in [('math_statement',{'mathematics','statement'}),('priority',{'priority'}),('exposition',{'exposition'})]:
        z=[issue_state[q] for q in initial if alleged(q[0],issue_state[q],scopes)];confirmed=sum(i['adjudication']=='confirmed' for i in z);false=sum(i['adjudication']=='false_alarm' for i in z)
        precision[label]={'raised':len(z),'adjudicated':confirmed+false,'unresolved':len(z)-confirmed-false,'precision':rate(confirmed,confirmed+false)}
    non_objections=collections.Counter(classify(q[0],issue_state[q],legacy)[0] for q in initial if classify(q[0],issue_state[q],legacy)[0]!='defect_allegation')
    controls={}
    for cohort,selection in selected.items():
        finished=[controlled[(cohort,k)] for k in selection if (cohort,k) in controlled]
        # For prospective false-accept estimates require same frozen version and independent blinding.
        eligible=[e for e in finished if e['independence'].get('different_researcher') is True and e['independence'].get('blind_to_previous_verdict') is True and (cohort!='prospective_random_pass' or e.get('source_version_same_as_reviewed') is True) and e['verdict'] in ('pass','fail') and e.get('adjudication_basis') not in (None,'unknown','not_applicable') and covers(e,{'mathematics','statement'}) and all(i['adjudication']!='unresolved' and not (i['severity'] in ('critical','major','unknown') and classify(e['review_id'],i,legacy)[0]=='unclassified') for i in e['issues'] if i['scope'] in ('mathematics','statement'))]
        math_miss=sum(any(alleged(e['review_id'],i,{'mathematics','statement'}) and i['severity'] in ('critical','major') and i['adjudication']=='confirmed' and (cohort!='prospective_random_pass' or i.get('missed_by_initial_review') is True) for i in e['issues']) for e in eligible)
        control_issues=[(e['review_id'],i) for e in finished for i in e['issues']]
        objections={}
        for label,scopes in [('math_statement',{'mathematics','statement'}),('priority',{'priority'}),('exposition',{'exposition'})]:
            z=[i for rid,i in control_issues if alleged(rid,i,scopes)]
            objections[label]={'confirmed':sum(i['adjudication']=='confirmed' for i in z),'false_alarm':sum(i['adjudication']=='false_alarm' for i in z),'unresolved':sum(i['adjudication']=='unresolved' for i in z)}
        controls[cohort]={'selected':len(selection),'completed':len(finished),'eligible_completed':len(eligible),'material_math_or_statement_defect_rate':rate(math_miss,len(eligible)),'control_issue_dispositions':objections,'non_objection_records':dict(collections.Counter(classify(rid,i,legacy)[0] for rid,i in control_issues if classify(rid,i,legacy)[0]!='defect_allegation'))}
    return {'event_count':len(events),'recorded_review_episodes':len(reviews),'verdicts':dict(verdicts),'publication_ready_review_episodes':len(ready_episodes),'publication_ready_unidentified_version_episodes':sum(version_key(reviews[k]) is None for k in ready_episodes),'publication_ready_before_review':len(ready),'publication_ready_adjudicated':len(ready_adjudicated),'material_math_or_statement_effect_among_adjudicated_ready':rate(len(math_effect),len(math_adjudicated)),'priority_effect_among_adjudicated_ready':rate(len(priority_effect),len(priority_adjudicated)),'effects':dict(collections.Counter(effects_by_version.values())),'objection_precision':precision,'non_objection_records':dict(non_objections),'control_cohorts':controls,'warning':'These are observed and adjudicated episodes, not an error rate over all SLOP notes.'}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--events',type=Path,default=Path(__file__).with_name('events.jsonl'));p.add_argument('--classifications',type=Path,default=Path(__file__).with_name('issue-classifications.json'));a=p.parse_args();events=[json.loads(l) for l in a.events.read_text().splitlines() if l.strip()];classifications=json.loads(a.classifications.read_text()) if a.classifications.exists() else {};print(json.dumps(summarize(events,classifications),indent=2))
