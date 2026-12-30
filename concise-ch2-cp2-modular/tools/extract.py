"""Build readable proof chapters from the selected declarations in the checkpoint."""
import re
from collections import defaultdict
from plan import ROOT, VER, NS, ALIAS, need, sha, plan, read, FIELD

HEADER = """set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)"""
BASE_ORDER = 'SignedExactKernel SignedExactReturn SignedMatch SignedFlipMotion SignedFlipGrid SignedFlipReturn SignedExactSelection SignedExactPowers SignedExactSentence'.split()
GEO_ORDER = ('SignedProbe SignedPair SignedScale SignedProjection SignedReturn SignedMeasure SignedPole SignedSkew SignedDependence SignedMinors SignedIncidence SignedCollision SignedDomains SignedCorrection SignedBinet SignedMatch SignedLagrange SignedTableLift SignedLines SignedDecoder SignedRecovery SignedComparison SignedExactGeometry').split()
BLOCK = re.compile(r'^(?:(?:theorem|def) |/--|#print |end\b|open |variable |set_option |section\b)', re.M)
IMPORTS = {'Selection':['Foundations'],'Arithmetic':['Selection'],'Signs':['Selection'],
           'Geometry':['Signs'],'Recording':['Arithmetic'],'Witness':['Opposites','Lean.Meta.Tactic.Delta'],
           'Opposites':['Signs'],'Reconstruction':['Geometry','Opposites']}


def path(m):
    return 'signed/' + ('next/' if m == 'SignedExactSentence' else '') + m+'.lean'


def declaration(text, line, n):
    i = sum(map(len,text.splitlines(True)[:line-1]))
    need(text.startswith(('theorem '+n, 'def '+n), i), n)
    end = BLOCK.search(text,i+1)
    term = text[i:end.start() if end else None].strip()
    comment = text.rfind('\n/--', 0, i)
    if comment>=0 and text.find('-/',comment)+2==len(text[:i].rstrip()):
        term=text[comment+1:i]+term
    return term


def tactic():
    src=(VER/'work-field-witness/ClaudeField.lean').read_bytes()
    need(sha(src)=='ad8a506abc5fcc940eec1bb320a272a085c6f51b3fc050512729b566c233a253', 'field tactic')
    text=src.decode()
    fields=' '.join(FIELD)
    return ('attribute [class] Concise.ClaudeModel.Fld\n'
            'attribute [implicit_reducible] '+fields+'\n'
            'attribute [instance] '+fields+'\nnamespace Concise.ClaudeModel\n'
            +text[text.index('notation "𝟘"'):text.index('theorem addA ')]
            +text[text.index('namespace RingNF'):text.index('section Tests')]
            +'end Concise.ClaudeModel\n')


def chapter(label, wanted, inputs, edges, sites, refs):
    by_module=defaultdict(list)
    for n in wanted:
        module,line=sites[n]
        by_module[module].append((line,n))
    source={m:read(path(m)) for m in sorted(by_module)}
    order=[]
    if label in ('Selection','Geometry'):
        order=BASE_ORDER if label=='Selection' else GEO_ORDER
    else:
        left=set(by_module)
        while left:
            for m in sorted(left):
                needs={sites[x][0] for _,n in by_module[m] for x in edges[n]&wanted}
                if not ((needs-{m}) & left):
                    left.remove(m)
                    order.append(m)
                    break
            else:
                raise ValueError('module cycle '+str(left))
    need(set(order)==by_module.keys(), label)
    chunks=['\n'.join('import '+m for m in IMPORTS[label])]
    if inputs and label!='Selection':
        chunks.append('run_cmd ProofLoader.load "'+label+'"')
    if label=='Witness':
        chunks.append(tactic())
    chunks.append(HEADER)
    for m in order:
        text=source[m]
        prefix=re.split(r'^(?:def|theorem) ',text,1,flags=re.M)[0]
        vars=[s for s in prefix.splitlines() if s.startswith(('variable ', 'section', 'open Concise.ClaudeModel','open Concise.ContactInput','open PencilMoves'))]
        chunks.append('section\n'+'\n'.join(vars))
        for line,n in sorted(by_module[m]):
            short=n.removeprefix(ALIAS)
            if m=='SignedMirror' and short=='hs_form':
                chunks.append('end\n'+text.split('\nend\n',1)[1].split('/--',1)[0].strip())
            chunks.append(declaration(text,line,short))
            refs.append((label,short,path(m),line))
        chunks.append('end')
    chunks.append('end '+NS)
    return '\n\n'.join(chunks)+'\n'


def sources():
    edges,old,sites,groups,inputs=plan()
    refs=[('chapter','name','checkpoint_file','line')]
    out={}
    for label,part in groups.items():
        if label in ('Rows','Comparison'):  # only the supplier list, the proofs are new
            need(part==inputs[label],'unexpected row source')
            continue
        names=part & sites.keys()-old
        out[label+'.lean']=chapter(label,names,inputs[label],edges,sites,refs)
    out['source-map.tsv']=''.join('\t'.join(map(str,row))+'\n' for row in refs)
    names=['ReturnSingleInput','RowObservation','ReturnOneInput','ReturnBareInput']
    out['Datum.lean']='import Init\n\n'+'\n'.join(
        'namespace '+read('prior/'+n+'.lean').split('namespace ',1)[1] for n in names)
    return out


if __name__=='__main__':
    for name,text in sources().items():
        p=ROOT/name
        if p.exists():
            need(p.read_text()==text, 'differs from pinned source '+name)
        else:
            p.write_text(text)
        print(name,len(text.splitlines()))
