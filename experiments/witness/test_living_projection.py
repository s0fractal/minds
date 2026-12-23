import os
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "verify"), str(ROOT / "experiments" / "witness")]

import publish_site as PS  # noqa: E402


class LivingProjectionTests(unittest.TestCase):
    def test_publish_determinism_and_living_metadata(self):
        if PS.V.GitVarsRepo(ROOT).ref_commit("minds") is None:
            if os.environ.get("MINDS_REQUIRE_CHAIN") == "1":
                self.fail("refs/vars/heads/minds is not fetched, and MINDS_REQUIRE_CHAIN=1 requires it")
            self.skipTest("refs/vars/heads/minds is not fetched in this clone")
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
        lens = PS.V.GitVarsRepo(ROOT).lens("minds", at=fr["tip"])
        self.assertEqual({k: v["settled"] for k, v in fr["decisions"].items()},
                         {k: bool(lens["settled"][bytes.fromhex(k)]) for k in fr["decisions"]})
        self.assertTrue(len(entry["frame_cells"]) >= 1)

        q = living["quorum"]
        self.assertEqual(q["decision"], rel_did)
        self.assertEqual(q["margin"], q["counted_count"] - q["threshold"])
        self.assertIn("does_not_establish", q)

        dr = living["main_drift"]
        self.assertIn("does_not_establish", dr)
        self.assertIsNotNone(dr["main_head"])
        # The distance is known where the history from the release to HEAD is whole. A shallow clone, as CI's is, may hold
        # the released commit and still not what lies between, and a release may lie off HEAD's line: unknown, and said so.
        known = (dr["release_commit"] and PS._git_output(ROOT, "rev-parse", "--is-shallow-repository") == "false"
                 and PS._git_output(ROOT, "merge-base", "--is-ancestor", dr["release_commit"], "HEAD") is not None)
        self.assertEqual(dr["commits_ahead"] is not None, bool(known), dr)
        if known:
            self.assertGreaterEqual(dr["commits_ahead"], 0)


if __name__ == "__main__":
    unittest.main()
