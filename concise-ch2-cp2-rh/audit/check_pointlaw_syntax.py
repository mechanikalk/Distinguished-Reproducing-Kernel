"""Inspect the compiled point formulas after check_pointlaw.py has built the sources."""
import json
import os
from pathlib import Path

import check_pointlaw as audit


def main():
    base=audit.verify.foundation()
    fd=base.guard.exclusive(base.guard.LOCK)
    try:
        build=base.BUILD
        audit.require((build/'RHPointLawClosure.olean').exists(),
                      'Build with python3 -B audit/check_pointlaw.py first')
        base.prepare()
        for mod in audit.NEW:
            src=audit.ROOT/audit.SOURCE[mod]/(mod+'.lean')
            audit.require(src.read_bytes()==(build/src.name).read_bytes(),'stale source '+mod)
            tag=json.loads((build/(mod+'.json')).read_bytes())
            audit.require(base.digest(build/(mod+'.olean'))==tag[1],'stale module '+mod)
        script=Path(__file__).with_name('PointLawSyntax.lean.inc')
        output=build/'PointLawSyntax.lean'
        output.write_bytes(script.read_bytes())
        os.chdir(build)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.',output.name])
        audit.require(base.guard.supervise(cmd,fd)==0,'syntax audit failed')
    finally:
        os.close(fd)


if __name__=='__main__':
    main()
