"""Replay the independent supplement over the checked RH package, one Lean worker."""
from pathlib import Path
import os
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import verify


def main():
    base = verify.foundation()
    import replay
    fd = base.guard.exclusive(base.guard.LOCK)
    try:
        base.BUILD.mkdir(exist_ok=True, parents=True)
        os.chdir(base.BUILD)
        base.prepare()
        verify.height_data(base.BUILD)
        cache = {}
        audit = (base.ROOT/'tools/Audit.lean').read_text()
        for chapter in base.CHAPTERS:
            base.build(chapter, cache, fd, False)
        base.ROOT = ROOT
        base.CHAPTERS = [*base.CHAPTERS, *verify.LOCAL]
        for chapter in verify.LOCAL:
            base.build(chapter, cache, fd, False)
        base.ROOT = HERE
        base.CHAPTERS.append('DatumSuppliers')
        base.build('DatumSuppliers', cache, fd, True)
        source = (HERE/'DatumSuppliers.lean').read_text()
        names = re.findall(r'^theorem (\w+)', source, re.M)
        verify.require(names == re.findall(r'^#print axioms (\w+)', source, re.M), 'incomplete axiom list')
        verify.require(names[-1] == 'suppliers_from_datum', 'missing datum root')
        # Use the pinned collector, empty kernel and readback code verbatim.
        marker = 'open Elab Command in\nrun_cmd do'
        verify.require(audit.count(marker) == 1, 'unexpected base driver')
        driver = 'import DatumSuppliers\n' + audit.split(marker)[0] + marker + '''
  let src ← getEnv
  let roots := ((← IO.FS.readFile "supplier_names").splitOn "\\n").map String.toName
  let forward ← collect src [roots.getLast!]
  for n in roots do
    unless forward.contains n do throwError "Unused supplement proof {n}"
  for (n, _) in forward.toList do
    if n == `Nat || n.toString.startsWith "Nat." then throwError "External dependency {n}"
  let input ← collect src [roots.getLast!, `''' + replay.ALIAS + '''hs_member_write]
  let (checked, generated) ← replay input
  let count ← record input checked
  IO.println s!"Forward closure {forward.size}, replay with writer {input.size}, additional recursors {generated}, recorded theorems {count}"
end ModularAudit
'''
        (base.BUILD/'supplier_names').write_text('\n'.join(replay.NS+n for n in names))
        (base.BUILD/'SupplierCheck.lean').write_text(driver)
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'SupplierCheck.lean'])
        verify.require(base.guard.supervise(cmd, fd) == 0, 'supplier replay failed')
    finally:
        os.close(fd)


if __name__ == '__main__':
    main()
