"""Offline clock controls for the four-way pilot."""
from datetime import datetime, timezone
import unittest

from measure import measure


def stamp(seconds):
    return datetime.fromtimestamp(seconds, timezone.utc).isoformat()


class Timing(unittest.TestCase):
    def setUp(self):
        self.run = dict(status="completed", conclusion="success", id=9, run_attempt=1,
                        created_at=stamp(0), updated_at=stamp(100), head_sha="a")
        self.jobs = []
        for i, name in enumerate(("scanner", "todo", "cli", "fixtures")):
            self.add("Serial " + name, 2 + i*12, 12 + i*12)
            self.add("Parallel " + name, 50 + i, 60 + 2*i)
        self.add("Shadow join", 70, 99)

    def add(self, name, start, end):
        self.jobs.append(dict(name=name, runner_name="runner", run_id=9, run_attempt=1, head_sha="a",
                              conclusion="success", started_at=stamp(start), completed_at=stamp(end)))

    def test_waits_and_minutes(self):
        result = measure(self.run, self.jobs)
        self.assertEqual(result["jobs"]["Serial cli"]["dependency_wait"], 26)
        self.assertEqual(result["jobs"]["Serial cli"]["after_previous_worker"], 2)
        self.assertEqual(result["jobs"]["Parallel fixtures"]["dependency_wait"], 5)
        self.assertEqual(result["jobs"]["Shadow join"]["dependency_wait"], 4)
        self.assertEqual(result["total_runner_minutes"], 115/60)
        self.assertEqual(result["Parallel"]["wall_seconds"], 18)
        self.assertEqual(result["Serial"]["wall_seconds"], 48)

    def test_wrong_identity_or_overlap(self):
        for change in (dict(head_sha="other"), dict(started_at=stamp(4)), dict(run_attempt=2),
                       dict(conclusion="skipped"), dict(runner_name="")):
            jobs = self.jobs.copy()
            jobs[1] = dict(jobs[1], **change)
            with self.assertRaises(ValueError):
                measure(self.run, jobs)
        with self.assertRaises(ValueError):
            measure(self.run, self.jobs[:-1])


if __name__ == "__main__":
    unittest.main()
