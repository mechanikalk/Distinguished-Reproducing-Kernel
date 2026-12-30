"""Check the row theorems against the prepared selection build, then replay their proof terms."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / 'audit'))
import check_exact_line as prior
from check_exact_line import NS, JOINT, require
import datum_lock as lock
sys.path.insert(0, str(prior.BASE))
import check as base

SOURCE = HERE / 'RHRowMatching.lean'
MAIN = NS + 'row_matching'
MODEL = MAIN + '_model'
GENERAL = [NS + name for name in ('shared_record_iff', 'entry_row_match',
           'row_reader_iff', 'row_agreement_obstruction', 'row_matching')]


def compile_pair(paths):
    """Reserve one turn under the repository guard for both sequential checks."""
    while True:
        try:
            fd = base.guard.exclusive(base.guard.LOCK)
            break
        except base.guard.Stopped as exc:
            if 'Another guarded process is active' not in str(exc):
                raise
            time.sleep(0.25)
    try:
        for path in paths:
            args = [*base.FLAGS, '-R', '.', '-o', path.stem + '.olean', path.name]
            command = base.guard.command(str(base.LEAN), args)
            require(base.guard.supervise(command, fd) == 0, 'Failed ' + path.name)
    finally:
        os.close(fd)


def replay():
    lock.sources()
    lock.local_header(SOURCE.read_text(), {'RHPolarSelection'})
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, 'Compiler or budget changed')
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, 'Unexpected replay driver')
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    prepared = Path(os.environ.get('SELECTION_BUILD', ROOT / '.build/thermal-stage')).resolve()
    sources = prior.inputs()[:-1]
    driver = prior.pivot.AUDIT.read_text().replace('import Response\nimport Model', 'import RHRowMatching')
    driver = driver.replace('.hs_response_exists]?', '.RH.row_matching]?').replace(
        'Corrupted existence proof', 'Corrupted row_matching proof')
    marker = '  let (checked, generated) ← replay input\n'
    require(driver.count(marker) == 1 and MAIN + ']?' in driver, 'Audit hook changed')
    with TemporaryDirectory(dir=ROOT / '.build') as tmp:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(['patch', '-s', '-p1', '-i', str(prior.PATCH)], cwd=stage, check=True)
        for p in sources:
            require((stage / p.name).read_bytes() == (prepared / p.name).read_bytes()
                    and (prepared / (p.stem + '.olean')).is_file(), 'Check selection build for ' + p.name)
        shutil.copyfile(SOURCE, stage / SOURCE.name)
        driver_path = stage / 'CheckRows.lean'
        driver_path.write_text(driver.replace(marker, marker + lock.kernel_probe([MAIN])))
        (stage / 'roots').write_text('\n'.join([MAIN, MODEL, JOINT + 'hs_member_write']))
        (stage / 'groups').write_text('\n'.join(n.split('.')[-1] + ' ' + n for n in [*GENERAL, MODEL]))
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ['LEAN_PATH'] = os.pathsep.join([tmp, str(prepared), str(base.BUILD)])
            compile_pair([SOURCE, driver_path])
            return json.loads((stage / 'audit.json').read_bytes())
        finally:
            os.chdir(cwd)


def inspect(result):
    rows, records, _, _, count = result
    data = {r[0]: r for r in rows}
    binders = {r[0]: r[1] for r in records}
    require(count == len(binders) and binders[MODEL] == [], 'Wrong records or closed witness')
    lock.validate(data, binders, [MAIN])
    lock.no_new_foundation(data, GENERAL)
    require(set(GENERAL) <= lock.closure(data, MAIN), 'Missing lemma')
    require({MAIN, NS + 'polar_closed'} <= lock.closure(data, MODEL), 'Wrong witness')
    for n in GENERAL:
        scope = lock.closure(data, n)
        require(not any(k.startswith('Nat.') for k in scope), 'Unexpected Nat dependency')
        forbidden = {'ReadThrough', 'SameViews', 'polar_select'} if n in [GENERAL[0], GENERAL[1], GENERAL[3]] else set()
        if n == GENERAL[0]:
            forbidden.update({'ActiveLink', 'Origin'})
        require(not {k.split('.')[-1] for k in scope} & forbidden, 'Unexpected dependency ' + n)
    print('Locked input verified. Shared-record proof independent of ActiveLink and Origin.')
    print('Entry proof and blank obstruction independent of SameViews and ReadThrough.')


if __name__ == '__main__':
    inspect(replay())
