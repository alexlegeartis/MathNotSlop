import unittest
from summarize import summarize

def e(id, rid, event_type='review', verdict='pass', **kw):
    return dict(event_id=id,review_id=rid,event_type=event_type,timestamp_utc='2026-12-27T18:00:00Z',question_key='test-key',attempt_id='test-attempt',candidate_version=None,review_scope=['mathematics'],reviewer_role='test',independence={'different_researcher':True,'blind_to_previous_verdict':True},verdict=verdict,issues=[],effect='unknown',discovery_event_ids=[],**kw)

class ReviewMetrics(unittest.TestCase):
    def test_missing_adjudication_not_error_rate(self):
        x=summarize([e('a','r',candidate_ready_before_review=True)])
        self.assertEqual(x['recorded_review_episodes'],1)
        self.assertIsNone(x['material_math_or_statement_effect_among_adjudicated_ready']['rate'])
    def test_confirmed_material_fix(self):
        a=e('a','r',candidate_ready_before_review=True)
        issue=dict(issue_id='gap',scope='mathematics',severity='major',description='A missing hypothesis',adjudication='unresolved')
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
        b=e('b','r','control_completed',control_cohort='risk_targeted',control_selection_id='s',adjudication_basis='independent_mathematical_check');b['issues']=[dict(issue_id='gap',scope='statement',severity='critical',description='wrong source',adjudication='confirmed')]
        x=summarize([a,b]);self.assertEqual(x['control_cohorts']['risk_targeted']['material_math_or_statement_defect_rate']['rate'],1);self.assertNotIn('legacy_random_published',x['control_cohorts'])

if __name__=='__main__': unittest.main()
