"""Optional project replay with the audited base worker, v2 imports and no Lake builds."""
from pathlib import Path
import sys, os
here = Path(__file__).resolve().parent
v2 = here.parents[1]
sys.path.insert(0, str(v2.parent/'concise-ch2-cp2-rh/.build/base'))
import check as base
if base.digest(base.LEAN) != base.COMPILER or base.BUDGET != 9536:
    sys.exit('Unexpected compiler or project budget')
paths=[v2/'.lake/build/lib/lean'] + sorted((v2/'.lake/packages').glob('*/.lake/build/lib/lean'))
os.environ['LEAN_PATH']=os.pathsep.join(map(str,paths))
# Same serial worker, flags and project budget as polarization/replay_polarization.py.
base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
os.chdir(here)
sys.exit(base.guard.main(str(base.LEAN), [*base.FLAGS,'-R','.','SelectedDistinction.lean']))
