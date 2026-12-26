import unittest
from followup import summarize_followup


def event(i, key, when, stage, outcome, **kw):
    return dict(event_id=str(i), question_key=key, timestamp_utc=when,
                stage=stage, outcome=outcome, retrospective=False,
                cohort_origin="prospective", **kw)


class FixedWindowTests(unittest.TestCase):
    def test_immature_denominator_is_null(self):
        rows = [event(1, "A", "2026-12-22T22:00:00Z", "screen", "considered")]
        result = summarize_followup(rows, "2026-12-26T06:00:00Z")
        for window in result["primary_explicit_first_screen"]:
            self.assertEqual(window["mature_questions_with_unambiguous_endpoint"], 0)
            self.assertEqual(window["immature_questions"], 1)
            self.assertIsNone(window["end_to_end_yield_at_deadline"])

    def test_age_matched_endpoints_and_inferred_sensitivity(self):
        rows = [
            event(1,"A","2026-12-22T22:00:00Z","screen","considered"),
            event(2,"A","2026-12-23T00:00:00Z","attempt","started"),
            event(3,"A","2026-12-29T22:00:00Z","review","verified_full_new"),
            event(4,"A","2026-12-30T02:00:00Z","correction","prior_solved"),
            event(5,"B","2026-12-22T23:00:00Z","screen","considered",screen_inferred=True),
            event(6,"B","2026-12-23T00:00:00Z","attempt","started"),
            event(7,"B","2026-12-24T00:00:00Z","publish","published_full_new"),
            event(8,"C","2026-12-25T00:00:00Z","screen","considered"),
            event(9,"C","2026-12-25T02:00:00Z","attempt","started"),
            event(10,"C","2027-01-02T00:00:01Z","publish","published_full_new"),
            event(11,"historical","2026-12-24T00:00:00Z","publish","published_full_new"),
        ]
        out = summarize_followup(rows, "2027-01-30T00:00:00Z")
        a,b = out["primary_explicit_first_screen"]
        self.assertEqual((a["mature_questions_with_unambiguous_endpoint"],a["verified_full_new_by_deadline"],a["published_full_new_by_deadline"]),(2,1,0))
        self.assertEqual((b["verified_full_new_by_deadline"],b["published_full_new_by_deadline"],b["prior_or_known_at_deadline"]),(1,1,1))
        self.assertEqual(a["excluded_inferred_enrollment"],1)
        self.assertEqual(out["sensitivity_including_inferred_first_screen"][0]["verified_full_new_by_deadline"],2)

    def test_interval_crossing_is_excluded(self):
        rows = [
            event(1,"A","2026-12-23T00:00:00Z","screen","considered",event_time_interval={"not_before":"2026-12-22T22:00:00Z","not_after":"2026-12-23T00:00:00Z"}),
            event(2,"A","2026-12-29T23:00:00Z","review","verified_full_new"),
            event(3,"B","2026-12-23T00:00:00Z","screen","considered"),
            event(4,"B","2026-12-30T00:05:00Z","review","verified_full_new",event_time_interval={"not_before":"2026-12-29T23:50:00Z","not_after":"2026-12-30T00:05:00Z"})
        ]
        r = summarize_followup(rows,"2027-01-10T00:00:00Z",windows=(7,))["primary_explicit_first_screen"][0]
        self.assertEqual(r["mature_questions_with_unambiguous_endpoint"],0)
        self.assertEqual(r["excluded_ambiguous_timing_or_pre_enrollment_attempt"],2)

    def test_alias_and_override(self):
        rows = [
            event(1,"A","2026-12-22T22:00:00Z","screen","considered"),
            event(2,"alias-A","2026-12-23T00:00:00Z","attempt","started"),
            event(3,"alias-A","2026-12-23T01:00:00Z","review","verified_full_new"),
        ]
        r=summarize_followup(rows,"2027-01-10T00:00:00Z",{"alias-A":"A"},{"3":{"outcome":"prior_solved"}},windows=(7,))["primary_explicit_first_screen"][0]
        self.assertEqual((r["mature_questions_with_unambiguous_endpoint"],r["attempted_by_deadline"],r["verified_full_new_by_deadline"],r["prior_or_known_at_deadline"]),(1,1,0,1))

if __name__ == "__main__":
    unittest.main()
