import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "verify"), str(ROOT / "experiments" / "witness")]

import publish_site as PS  # noqa: E402


class LivingProjectionTests(unittest.TestCase):
    def test_publish_determinism_and_living_metadata(self):
        with tempfile.TemporaryDirectory() as d1, tempfile.TemporaryDirectory() as d2:
            idx1 = PS.publish(Path(d1))
            PS.publish(Path(d2))
            self.assertEqual((Path(d1) / "index.json").read_bytes(), (Path(d2) / "index.json").read_bytes())
        living = idx1.get("living")
        self.assertIsInstance(living, dict)
        self.assertIn("frame_reads", living)
        self.assertIn("quorum", living)
        self.assertIn("main_drift", living)

        fr = living["frame_reads"]
        self.assertIn("does_not_establish", fr)
        self.assertTrue(len(fr["decisions"]) >= 1)
        rel_did = idx1["attestation"]["decision"]
        self.assertIn(rel_did, fr["decisions"])
        entry = fr["decisions"][rel_did]
        self.assertTrue(entry["settled"])
        self.assertTrue(len(entry["frame_cells"]) >= 1)

        q = living["quorum"]
        self.assertEqual(q["decision"], rel_did)
        self.assertEqual(q["margin"], q["counted_count"] - q["threshold"])
        self.assertIn("does_not_establish", q)

        dr = living["main_drift"]
        self.assertIn("does_not_establish", dr)
        self.assertIsNotNone(dr["main_head"])
        if dr["release_commit"]:
            self.assertIsNotNone(dr["commits_ahead"])
            self.assertGreaterEqual(dr["commits_ahead"], 0)

    def test_claims_touched_matching(self):
        touched = PS._claims_touched_by(["tools/publish_site.py", "site/page.mjs"], ROOT / "claims.json")
        self.assertIsInstance(touched, list)


if __name__ == "__main__":
    unittest.main()
