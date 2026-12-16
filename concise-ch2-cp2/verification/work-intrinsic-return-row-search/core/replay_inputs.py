"""Collect all search, probe and counting-row inputs for the standalone replay."""
import re
from pathlib import Path

from core.prepare import declarations, inventory, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROBES = ('ProbeSignal','ProbeLogic','ProbeCube','ProbeIndex','ProbeSample','ProbeRead',
          'ProbeLimits','ProbeDecide','ProbeModels')
ARITHMETIC = ('SearchCore','ExactChecker','CubicData','Certificate')
CORE = ARITHMETIC + ('RowProduct','RowMeaning','RowSearch','RowFixed','RowCircuit',
                     'RowCertificates','RowExample','Contact')
MODULES = PROBES + CORE
SYNTAX = 'Drk.Logicality.NativeArithmetic'
LOCAL = 'Concise.ReplayArithmetic'


def material():
    """Restrict relocation to the local arithmetic syntax in the Init-only file.

    Its source namespace is also used in historical external libraries, whose
    entire namespace is barred by the archive checker. Keep that ban intact.
    """
    require(set(PROBES) == {p.stem for p in ROOT.glob('*.lean')},'probe coverage')
    require(set(CORE) == {p.stem for p in HERE.glob('*.lean')},'arithmetic coverage')
    sections, names, seen = [], {}, set()
    for m in MODULES:
        p = (ROOT if m in PROBES else HERE) / (m + '.lean')
        original = p.read_text()
        imports = re.findall(r'^import (\w+)$',original,re.M)
        require(set(imports) & set(MODULES) <= seen,'module order '+m)
        require(m not in ARITHMETIC or set(imports) <= set(ARITHMETIC)|{'Init'},m)
        require(m!='SearchCore' or imports==['Init'],m)
        code = re.sub(r'\A(?:import [\w.]+\n)+','',original)
        require(LOCAL not in code and not re.search(r'^(?:private|opaque|unsafe) ',code,re.M),m)
        require(m=='SearchCore' or ('namespace '+SYNTAX) not in code,m)
        inventory({m:original})  # each explicit name has a corresponding axiom command
        for name,(line,kind,vis) in declarations(original).items():
            target = name.replace(SYNTAX, LOCAL)
            require(vis=='public' and target not in names,name)
            names[target] = (m,line,kind,name)
        code = code.replace(SYNTAX, LOCAL)
        code = re.sub(r'^#print axioms ([\w.]+)$',r'-- audited \1',code,flags=re.M)
        require(not re.search(r'\b(?:Mathlib|Drk|import|sorry|admit|axiom|unsafe|native_decide|run_cmd|'
                              r'extern|partial|implemented_by|noncomputable|classical|Quot|Classical)\b|^#',
                              code,re.M),m+' unexpected source command')
        sections.append('-- search '+m+'\n'+code)
        seen.add(m)
    require(sum(m in PROBES for m,_,_,_ in names.values())==51 and len(names)==355,
            'unexpected number of search inputs')
    return sections, names


if __name__=='__main__':
    parts,rows = material()
    print(len(parts),'modules and',len(rows),'declarations including',
          sum(k=='theorem' for _,_,k,_ in rows.values()),'theorems')
