#!/usr/bin/env python3
"""Daily significance distributions from a catalogue snapshot and publication ledger."""
import argparse
import collections
import datetime as dt
import json
from pathlib import Path
import re
from zoneinfo import ZoneInfo


def distribution(rows):
    groups = collections.defaultdict(collections.Counter)
    for day, rating in rows:
        groups[day][rating] += 1
    result = []
    for day, counts in sorted(groups.items()):
        n = sum(counts.values())
        result.append(dict(date=day, count=n, stars={str(k): counts[k] for k in range(1, 6)}, mean=round(sum(k*v for k,v in counts.items())/n, 4), at_least_3=sum(counts[k] for k in (3,4,5)), at_least_4=counts[4]+counts[5]))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue", type=Path, help="Matching public catalogue.json snapshot")
    p.add_argument("--source", type=Path, default=Path(__file__).resolve().parents[1])
    p.add_argument("--timezone", default="Europe/Moscow")
    args = p.parse_args()
    ratings = json.loads(args.catalogue.read_text())["ratings"]
    rows = {}; undated = set(); unknown = set()
    for line in (args.source/"README.md").read_text().splitlines():
        if not line.startswith("|"): continue
        links = re.findall(r"(?:\]\(results/|/results/)[^/]+/([^/)\s]+)/\)", line)
        if not links: continue
        slug = links[-1]
        if slug not in ratings: unknown.add(slug); continue
        dates = re.findall(r"\b(\d{1,2}\s+[A-Za-z]+\s+\d{4})\b", line.split(" · ")[-1])
        day = None
        if dates:
            for fmt in ("%d %B %Y", "%d %b %Y"):
                try: day = dt.datetime.strptime(dates[-1], fmt).date().isoformat(); break
                except ValueError: pass
        if day is None: undated.add(slug); continue
        rows.setdefault(slug, (day, int(ratings[slug])))
    publications = {}; missing_publication_rating = 0
    for path in [args.source/"statistics/events.jsonl", *sorted((args.source/"statistics/events.d").glob("*.jsonl"))]:
        for line in path.read_text().splitlines():
            if not line.strip(): continue
            e = json.loads(line)
            if e.get("stage") != "publish" or e.get("outcome") != "published_full_new" or e.get("retrospective"): continue
            k = e.get("question_key"); slug = (e.get("note_path") or "").rstrip("/").split("/")[-1]
            rating = ratings.get(slug)
            if rating is None: missing_publication_rating += 1; continue
            t = dt.datetime.fromisoformat(e["timestamp_utc"].replace("Z", "+00:00")).astimezone(ZoneInfo(args.timezone))
            if k not in publications or t < publications[k][0]: publications[k] = (t, int(rating))
    print(json.dumps({"catalogue_ratings": len(ratings), "dated_matched_notes": len(rows), "undated_matched_notes": len(undated - rows.keys()), "unmatched_rating_slugs": len(set(ratings) - rows.keys() - undated), "unknown_catalogue_links": len(unknown), "date_basis": "displayed note date, current snapshot rating; not necessarily live publication time", "daily_note_dates": distribution(rows.values()), "prospective_verified_publications": len(publications), "publication_records_without_matching_rating": missing_publication_rating, "publication_date_basis": "first recorded full new publication per canonical question, current snapshot rating; coverage not complete", "timezone": args.timezone, "daily_verified_question_publications": distribution((t.date().isoformat(),r) for t,r in publications.values()), "limitations": "Rating calibration may change. Dates are partial for the current day. Compute-hours are not inferred from incomplete wall-clock logs."}, indent=2, ensure_ascii=False))

if __name__ == "__main__": main()
