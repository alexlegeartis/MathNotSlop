import unittest
from summarize import summarize

def e(id, rid, event_type='review', verdict='pass', **kw):
    kw.setdefault('scope_completion',{'mathematics':True,'statement':True,'priority':True})
    return dict(event_id=id,review_id=rid,event_type=event_type,timestamp_utc='2026-12-27T18:00:00Z',question_key='test-key',attempt_id='test-attempt',candidate_version={'sha256':'a'*64},review_scope=['mathematics','statement','priority'],reviewer_role='test',independence={'different_researcher':True,'blind_to_previous_verdict':True},verdict=verdict,issues=[],effect='unknown',discovery_event_ids=[],**kw)

class ReviewMetrics(unittest.TestCase):
    def test_missing_adjudication_not_error_rate(self):
        x=summarize([e('a','r',candidate_ready_before_review=True)])
        self.assertEqual(x['recorded_review_episodes'],1)
        self.assertIsNone(x['material_math_or_statement_effect_among_adjudicated_ready']['rate'])
    def test_confirmed_material_fix(self):
        a=e('a','r',candidate_ready_before_review=True)
        issue=dict(issue_kind='defect_allegation',issue_id='gap',scope='mathematics',severity='major',description='A missing hypothesis',adjudication='unresolved')
        a['issues']=[issue]
        b=e('b','r','adjudication');b.update(issues=[dict(issue,adjudication='confirmed')],effect='revised',adjudication_complete=True,adjudication_basis='explicit_counterexample')
        x=summarize([a,b]);self.assertEqual(x['material_math_or_statement_effect_among_adjudicated_ready']['rate'],1)
        self.assertEqual(x['objection_precision']['math_statement']['precision']['rate'],1)
    def test_control_missing_version_not_eligible(self):
        a=e('a','r','control_selected',control_cohort='prospective_random_pass',control_selection_id='s')
        b=e('b','r','control_completed',control_cohort='prospective_random_pass',control_selection_id='s',source_version_same_as_reviewed=None,adjudication_basis='independent_mathematical_check')
        x=summarize([a,b]); self.assertEqual(x['control_cohorts']['prospective_random_pass']['completed'],1);self.assertIsNone(x['control_cohorts']['prospective_random_pass']['material_math_or_statement_defect_rate']['rate'])
    def test_risk_not_pooled(self):
        a=e('a','r','control_selected',control_cohort='risk_targeted',control_selection_id='s')
        b=e('b','r','control_completed',control_cohort='risk_targeted',control_selection_id='s',adjudication_basis='independent_mathematical_check');b['issues']=[dict(issue_kind='defect_allegation',issue_id='gap',scope='statement',severity='critical',description='wrong source',adjudication='confirmed')]
        x=summarize([a,b]);self.assertEqual(x['control_cohorts']['risk_targeted']['material_math_or_statement_defect_rate']['rate'],1);self.assertNotIn('legacy_random_published',x['control_cohorts'])

    def test_unique_candidate_version(self):
        a=e('a','r1',candidate_ready_before_review=True)
        a['issues']=[dict(issue_kind='defect_allegation',issue_id='gap',scope='statement',severity='major',description='wrong source',adjudication='unresolved')]
        b=e('b','r1','adjudication'); b.update(issues=[dict(a['issues'][0],adjudication='confirmed')],effect='revised',adjudication_complete=True,adjudication_basis='primary_source_comparison')
        c=e('c','r2',candidate_ready_before_review=True)
        d=e('d','r2','adjudication'); d.update(effect='unchanged',adjudication_complete=True,adjudication_basis='independent_mathematical_check')
        x=summarize([a,b,c,d]); self.assertEqual(x['recorded_review_episodes'],2)
        self.assertEqual(x['publication_ready_before_review'],1)
        self.assertEqual(x['material_math_or_statement_effect_among_adjudicated_ready'],{'numerator':1,'denominator':1,'rate':1.0})

    def test_unrelated_unresolved_does_not_block_math(self):
        a=e('a','r','control_selected',control_cohort='legacy_random_published',control_selection_id='s')
        b=e('b','r','control_completed',control_cohort='legacy_random_published',control_selection_id='s',adjudication_basis='independent_mathematical_check')
        b['issues']=[dict(issue_kind='defect_allegation',issue_id='punct',scope='exposition',severity='minor',description='punctuation',adjudication='unresolved')]
        x=summarize([a,b]); self.assertEqual(x['control_cohorts']['legacy_random_published']['eligible_completed'],1)
        b['issues'][0]['scope']='statement'; x=summarize([a,b]);self.assertEqual(x['control_cohorts']['legacy_random_published']['eligible_completed'],0)
        b['issues']=[];b['scope_completion']={'statement':False}; x=summarize([a,b]);self.assertEqual(x['control_cohorts']['legacy_random_published']['eligible_completed'],0)
        b['scope_completion']={}; b['independence']['different_researcher']=None;x=summarize([a,b]);self.assertEqual(x['control_cohorts']['legacy_random_published']['eligible_completed'],0)

    def test_missing_scope_is_not_completed(self):
        a=e('a','r','control_selected',control_cohort='legacy_random_published',control_selection_id='s')
        b=e('b','r','control_completed',control_cohort='legacy_random_published',control_selection_id='s',adjudication_basis='independent_mathematical_check')
        del b['scope_completion']
        self.assertEqual(summarize([a,b])['control_cohorts']['legacy_random_published']['eligible_completed'],0)
        b['scope_completion']={'mathematics':True,'statement':False}
        self.assertEqual(summarize([a,b])['control_cohorts']['legacy_random_published']['eligible_completed'],0)
        b['scope_completion']['statement']=True
        self.assertEqual(summarize([a,b])['control_cohorts']['legacy_random_published']['eligible_completed'],1)
    def test_non_objections_excluded_and_true_prior_kept(self):
        a=e('a','r')
        a['issues']=[
          dict(issue_id='scope',scope='statement',severity='minor',description='Confirmed original scope',adjudication='confirmed',issue_kind='scope_confirmation'),
          dict(issue_id='access',scope='priority',severity='minor',description='Source unavailable',adjudication='confirmed',issue_kind='access_limitation'),
          dict(issue_id='prior',scope='priority',severity='major',description='Exact prior proof',adjudication='confirmed',issue_kind='defect_allegation'),
          dict(issue_id='false',scope='priority',severity='major',description='Overbroad prior',adjudication='false_alarm',issue_kind='defect_allegation'),
          dict(issue_id='old',scope='statement',severity='minor',description='Unclassified legacy issue',adjudication='confirmed')]
        out=summarize([a])
        self.assertIsNone(out['objection_precision']['math_statement']['precision']['rate'])
        self.assertEqual(out['objection_precision']['priority']['precision'],{'numerator':1,'denominator':2,'rate':.5})
        self.assertEqual(out['non_objection_records'],{'scope_confirmation':1,'access_limitation':1,'unclassified':1})
    def test_legacy_classification_does_not_rewrite_receipt(self):
        a=e('a','r')
        a['issues']=[dict(issue_id='scope',scope='statement',severity='minor',description='Confirmed original scope',adjudication='confirmed')]
        out=summarize([a],{'issues':{'r|scope':{'issue_kind':'scope_confirmation','metric_scope':'statement'}}})
        self.assertEqual(out['non_objection_records'],{'scope_confirmation':1})
        self.assertNotIn('issue_kind',a['issues'][0])
    def test_unknown_candidate_version_excluded(self):
        a=e('a','r',candidate_ready_before_review=True);a['candidate_version']=None
        x=summarize([a]);self.assertEqual(x['publication_ready_unidentified_version_episodes'],1);self.assertEqual(x['publication_ready_before_review'],0)

if __name__=='__main__': unittest.main()
