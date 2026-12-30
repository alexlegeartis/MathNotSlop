import unittest
from summarize import summarize, load_events
from pathlib import Path
import json
import tempfile
T="2026-12-24T20:00:00Z"
def ev(i,k,s,o,**extra):
    return dict(event_id=str(i),question_key=k,timestamp_utc=T,retrospective=False,
                stage=s,outcome=o,lane="test",cohort_origin="prospective",**extra)
class TestLedger(unittest.TestCase):
    def test_shard_loader(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            prefix = ev(1, "a", "screen", "considered")
            second = ev(2, "a", "attempt", "candidate", attempt_id="a1")
            third = ev(3, "a", "publish", "published_full_new")
            (root / "events.jsonl").write_text(json.dumps(prefix) + "\n", encoding="utf-8")
            self.assertEqual(list(load_events(root)), [prefix])
            (root / "events.d").mkdir()
            (root / "events.d" / "000002.jsonl").write_text(json.dumps(third) + "\n", encoding="utf-8")
            (root / "events.d" / "000001.jsonl").write_text(json.dumps(second) + "\n", encoding="utf-8")
            rows = list(load_events(root))
            self.assertEqual(rows, [prefix, second, third])
            self.assertEqual(summarize(rows, T), summarize([prefix, second, third], T))
    def test_timestamp_override_applied_before_sort(self):
        row=ev(1,"a","screen","considered")
        row["timestamp_utc"]="2026-12-24T20:00Z (approximate:00Z"
        out=summarize([row],T,overrides={"1":{"timestamp_utc":T,"timestamp_precision":"approximate_observation"}})
        self.assertEqual(out["distinct_screened_questions"],1)
    def test_published_duplicate_and_retraction(self):
        events=[ev(1,"a","screen","considered"),ev(2,"a","attempt","candidate",attempt_id="a1"),
                ev(3,"a","publish","published_full_new",publication_url="https://mathnotslop.github.io/notes/a/"),
                ev(4,"a","correction","unresolved")]
        out=summarize(events,T,overrides={"4":{"outcome":"duplicate"}})
        self.assertEqual(out["latest_outcome_counts"],{"published_full_new":1})
        self.assertEqual(out["current_scientific_status_counts"],{"published_full_new":1})
        out=summarize(events+[ev(5,"a","correction","retracted")],T,overrides={"4":{"outcome":"duplicate"}})
        self.assertEqual(out["published_full_new_questions"],0)
        self.assertEqual(out["current_scientific_status_counts"],{"retracted":1})
    def test_pending_prior_claim_not_counted_as_new(self):
        events = [ev(1, "a", "screen", "considered"),
                  ev(2, "a", "attempt", "candidate", attempt_id="a1"),
                  ev(3, "a", "publish", "published_full_new"),
                  ev(4, "a", "correction", "unresolved", novelty_status="prior_claim_pending",
                     prior_art_found_stage="after_publication")]
        out = summarize(events, T)
        self.assertEqual(out["distinct_attempted_questions"], 1)
        self.assertEqual(out["published_full_new_questions"], 0)
        self.assertEqual(out["verified_full_new_questions"], 0)
        self.assertEqual(out["current_scientific_status_counts"], {"prior_claim_pending": 1})
    def test_alias_links_switch_and_resume(self):
        events=[ev(1,"a","screen","considered"),ev(2,"a2","screen","considered"),
                ev(3,"b","screen","considered",screen_inferred=True),
                ev(4,"a2","attempt","candidate",attempt_id="a1"),
                ev(5,"a","publish","published_full_new",publication_url="https://mathnotslop.github.io/notes/group/"),
                ev(6,"b","publish","published_full_new",note_path="results/x/group/note.pdf"),
                ev(7,"a","switch","switched",from_question_key="a",to_question_key="a2",switch_kind="resume"),
                ev(8,"a","switch","switched",from_question_key="a",to_question_key="b",attempt_id="a1",switch_kind="after_verified",disposition="verified"),
                ev(9,"b","switch","switched",from_question_key="b",to_question_key="a",switch_kind="resume",disposition="pause")]
        out=summarize(events,T,aliases={"a2":"a"})
        self.assertEqual(out["distinct_screened_questions"],2)
        self.assertEqual(out["screened_with_inferred_screen_only"],1)
        self.assertEqual(out["distinct_attempted_questions"],1)
        self.assertEqual(out["published_full_new_with_recorded_attempt"],1)
        self.assertEqual(out["questions_per_linked_note_histogram"],{2:1})
        self.assertEqual(out["logged_distinct_switch_receipts"],2)
        self.assertEqual(out["invalid_or_same_question_switch_receipts"],1)
    def test_prior_chronology_no_double_count(self):
        a = ev(1,"a","screen","considered")
        a["timestamp_utc"]="2026-12-24T19:57:00Z"
        b = ev(2,"a","attempt","candidate",attempt_id="a1")
        b["timestamp_utc"]="2026-12-24T19:58:00Z"
        c = ev(3,"a","correction","prior_solved",attempt_id="a1",duplicate_kind="external_prior_solution",prior_art_found_stage="after_candidate")
        c["timestamp_utc"]="2026-12-24T19:59:00Z"
        d = ev(4,"a","correction","candidate",attempt_id="a1",chronology_annotation_only=True,prior_art_found_stage="after_candidate")
        out=summarize([a,b,c,d],T)
        self.assertEqual(out["all_logged_prior_stage_relation_counts"]["after_candidate:external_prior_solution"],{"events":1,"distinct_question_keys":1,"distinct_keys_with_separately_timestamped_candidate_same_attempt":1})
        self.assertEqual(out["prior_chronology_annotation_counts_separate"],{"after_candidate":1})
        self.assertEqual(out["latest_outcome_counts"],{"prior_solved":1})
        self.assertEqual(out["prior_art_discovery_stage_event_counts"],{"after_candidate":1})
if __name__=="__main__":unittest.main()
