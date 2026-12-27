#!/usr/bin/env python3
"""Review quality metrics with explicit denominators; no PASS-as-truth assumption."""
import argparse, collections, json
from pathlib import Path

def rate(num, den):
    return {'numerator': num, 'denominator': den, 'rate': num / den if den else None}

def summarize(events):
    ids=[e['event_id'] for e in events]
    if len(set(ids))!=len(ids): raise ValueError('Duplicate review event id')
    groups=collections.defaultdict(list)
    for e in events: groups[e['review_id']].append(e)
    reviews={k:next(e for e in es if e['event_type']=='review') for k,es in groups.items() if any(e['event_type']=='review' for e in es)}
    verdicts=collections.Counter(e['verdict'] for e in reviews.values())
    ready={k for k,e in reviews.items() if e.get('candidate_ready_before_review') is True}
    ready_adjudicated=set(); math_effect=set(); priority_effect=set(); issue_state={}
    effects=collections.Counter(); controlled={}; selected=collections.defaultdict(set)
    for k,es in groups.items():
        es.sort(key=lambda e:(e['timestamp_utc'],e['event_id']))
        for e in es:
            if e['event_type']=='control_selected': selected[e.get('control_cohort','unknown')].add(e.get('control_selection_id') or k)
            if e['event_type']=='control_completed': controlled[(e.get('control_cohort','unknown'),e.get('control_selection_id') or k)]=e
            for i in e['issues']:
                q=(k,i['issue_id']); prior=issue_state.get(q,{})
                issue_state[q]={**prior,**i}
        if k in ready:
            # Explicit adjudication is required; no unadjudicated PASS denominator.
            adj=[e for e in es if e['event_type']=='adjudication' and e.get('adjudication_complete') is True and e.get('adjudication_basis') not in (None,'unknown','not_applicable') and all(i['adjudication']!='unresolved' for i in e['issues'])]
            if adj:
                ready_adjudicated.add(k)
                effect=adj[-1]['effect']; effects[effect]+=1
                if effect in ('revised','held','rejected','corrected_after_publication'):
                    confirmed=[i for e in adj for i in e['issues'] if i['adjudication']=='confirmed' and i['severity'] in ('critical','major')]
                    if any(i['scope'] in ('mathematics','statement') for i in confirmed):math_effect.add(k)
                    if any(i['scope']=='priority' for i in confirmed):priority_effect.add(k)
    # An objection is an initially raised issue, not a later miss.
    initial={(k,i['issue_id']) for k,e in reviews.items() for i in e['issues']}
    precision={}
    for label,scopes in [('math_statement',{'mathematics','statement'}),('priority',{'priority'}),('exposition',{'exposition'})]:
        z=[issue_state[q] for q in initial if issue_state[q]['scope'] in scopes];confirmed=sum(i['adjudication']=='confirmed' for i in z);false=sum(i['adjudication']=='false_alarm' for i in z)
        precision[label]={'raised':len(z),'adjudicated':confirmed+false,'unresolved':len(z)-confirmed-false,'precision':rate(confirmed,confirmed+false)}
    controls={}
    for cohort,selection in selected.items():
        finished=[controlled[(cohort,k)] for k in selection if (cohort,k) in controlled]
        # For prospective false-accept estimates require same frozen version and independent blinding.
        eligible=[e for e in finished if e['independence'].get('different_researcher') is True and e['independence'].get('blind_to_previous_verdict') is True and (cohort!='prospective_random_pass' or e.get('source_version_same_as_reviewed') is True) and e['verdict'] in ('pass','fail') and e.get('adjudication_basis') not in (None,'unknown','not_applicable') and all(i['adjudication']!='unresolved' for i in e['issues'])]
        math_miss=sum(any(i['scope'] in ('mathematics','statement') and i['severity'] in ('critical','major') and i['adjudication']=='confirmed' and (cohort!='prospective_random_pass' or i.get('missed_by_initial_review') is True) for i in e['issues']) for e in eligible)
        controls[cohort]={'selected':len(selection),'completed':len(finished),'eligible_completed':len(eligible),'material_math_or_statement_defect_rate':rate(math_miss,len(eligible))}
    return {'event_count':len(events),'recorded_review_episodes':len(reviews),'verdicts':dict(verdicts),'publication_ready_before_review':len(ready),'publication_ready_adjudicated':len(ready_adjudicated),'material_math_or_statement_effect_among_adjudicated_ready':rate(len(math_effect),len(ready_adjudicated)),'priority_effect_among_adjudicated_ready':rate(len(priority_effect),len(ready_adjudicated)),'effects':dict(effects),'objection_precision':precision,'control_cohorts':controls,'warning':'These are observed and adjudicated episodes, not an error rate over all SLOP notes.'}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--events',type=Path,default=Path(__file__).with_name('events.jsonl'));a=p.parse_args();events=[json.loads(l) for l in a.events.read_text().splitlines() if l.strip()];print(json.dumps(summarize(events),indent=2))
