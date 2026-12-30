"""Tests use a mock child and never invoke a compiler."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest
from unittest.mock import patch, Mock
import lean_guard as g

class GuardTest(unittest.TestCase):
    def test_lock(self):
        with tempfile.TemporaryDirectory() as work:
            lock = Path(work)/'lock'
            a = g.exclusive(lock)
            try:
                self.assertRaises(g.Stopped, g.exclusive, lock)
            finally:
                os.close(a)
            os.close(g.exclusive(lock))

    def test_limits(self):
        self.assertEqual(g.command('lean',['file.lean']), ['lean','-j1','-M1024','file.lean'])
        for arg in ['-M0','--memory=0','-j4','--threads=5','-Dmax_memory=0','--server']:
            self.assertRaises(g.Stopped, g.command,'lean',[arg])

    def test_refusal_before_start(self):
        for error in (g.Stopped(), PermissionError()):
            with patch.object(g,'check',side_effect=error), patch.object(subprocess,'Popen') as new:
                self.assertRaises(type(error),g.supervise,['mock'],0)
                new.assert_not_called()

    def test_stop_active(self):
        for error in (g.Stopped(), ValueError(), subprocess.TimeoutExpired('monitor',1)):
            child=Mock()
            child.wait.side_effect=[subprocess.TimeoutExpired('child',0.25),-9]
            child.poll.return_value=None
            with patch.object(g,'check',side_effect=[None,error]), patch.object(subprocess,'Popen',return_value=child):
                self.assertRaises(type(error),g.supervise,['mock'],0)
                child.kill.assert_called_once_with()
                self.assertEqual(child.wait.call_count,2)

    def test_target(self):
        with patch.object(g,'rss_kib',return_value=1536*1024):
            self.assertRaises(g.Stopped,g.check,13)
        with patch.object(g,'rss_kib',return_value=300):
            self.assertIsNone(g.check(13))

    def test_only_process_rss_and_overlap_are_polled(self):
        with patch.object(subprocess,'check_output',return_value='13 512 lean') as snapshot:
            g.check(13)
            snapshot.assert_called_once()
            self.assertEqual(snapshot.call_args.args[0][0],'/bin/ps')

    def test_process_list(self):
        for snapshot in ('', '24 5000 other', '13 10 /path with spaces/lean\n23 40 /bin/lake',
                         '18 56 lean\n13 10 /bin/lean'):
            with patch.object(subprocess, 'check_output', return_value=snapshot):
                self.assertRaises(g.Stopped, g.rss_kib, 13)
        with patch.object(subprocess, 'check_output',
                          return_value='13 234 /path with spaces/lean\n14 400 cleanup'):
            self.assertEqual(g.rss_kib(13), 234)

    def test_unguarded_job_before_start(self):
        for exe in g.PROOF_JOBS:
            snapshot = f'{os.getpid()} 500 python3\n999991 900 /tool chain/bin/{exe}'
            with patch.object(subprocess, 'check_output', return_value=snapshot), \
                 patch.object(subprocess, 'Popen') as new:
                self.assertRaises(g.Stopped, g.supervise, ['mock'], 0)
                new.assert_not_called()

    def test_unguarded_job_during_run(self):
        child = Mock(pid=13)
        child.wait.side_effect = [subprocess.TimeoutExpired('child', 0.25), -9]
        child.poll.return_value = None
        samples = [f'{os.getpid()} 500 python3', '13 512 lean\n19 3000 /bin/lean']
        with patch.object(subprocess, 'check_output', side_effect=samples), \
             patch.object(subprocess, 'Popen', return_value=child), \
             patch.object(os, 'kill') as signal_other:
            self.assertRaises(g.Stopped, g.supervise, ['mock'], 0)
            child.kill.assert_called_once_with()
            signal_other.assert_not_called()

    def test_three_large_jobs_prevent_launch(self):
        # Only simulated process data. Never allocate the reported memory.
        kib = 22 * 1024 * 1024
        jobs = [f'{os.getpid()+i} {kib} /tool chain/bin/lean' for i in (1, 2, 3)]
        snapshot = '\n'.join([f'{os.getpid()} 500 python3', *jobs])
        with patch.object(subprocess, 'check_output', return_value=snapshot), \
             patch.object(subprocess, 'Popen') as launch, \
             patch.object(os, 'kill') as signal_other:
            self.assertRaises(g.Stopped, g.supervise, ['mock'], 0)
            launch.assert_not_called()
            signal_other.assert_not_called()

    def test_large_rss_jump_stops_only_child(self):
        child = Mock(pid=13)
        child.wait.side_effect = [subprocess.TimeoutExpired('child', 0.25)] * 2 + [-9]
        child.poll.return_value = None
        samples = [f'{os.getpid()} 500 python3', '13 4096 lean', f'13 {22*1024*1024} lean']
        with patch.object(subprocess, 'check_output', side_effect=samples), \
             patch.object(subprocess, 'Popen', return_value=child) as launch, \
             patch.object(os, 'kill') as signal_other:
            self.assertRaises(g.Stopped, g.supervise, ['mock'], 0)
            launch.assert_called_once()
            child.kill.assert_called_once_with()
            signal_other.assert_not_called()

    def test_success(self):
        child=Mock()
        child.wait.return_value=0
        child.poll.return_value=0
        with patch.object(g,'check'),patch.object(subprocess,'Popen',return_value=child) as new:
            self.assertEqual(g.supervise(['mock'],0),0)
            self.assertEqual(new.call_args.kwargs['env']['LEAN_NUM_THREADS'],'1')
            child.kill.assert_not_called()

if __name__=='__main__':
    unittest.main()
