"""Source and term inventories for the modular proof, computed from the signed checkpoint."""
from pathlib import Path
import csv
import gzip
import hashlib
import json
import re
import subprocess
import io
from collections import defaultdict

ROOT = Path(__file__).resolve().parents[1]
REV = 'b67a28a699def7b90fc5af28f4a0b5c19d781e89'
CHECKPOINT = 'concise-ch2-cp2/verification/work-intrinsic-return-row-search/'
VER = ROOT.parent/'concise-ch2-cp2/verification'
OLD = VER/'work-intrinsic-return-row-orbit'
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint'
ALIAS = NS + '.'
MAIN = ('hs_exact_criterion','hs_exact_joint_selection','hs_exact_restart','hs_exact_scale_relation')
EXIST = ('hs_frame_support','hs_model_base','hs_constructed_closure')
FIELD = ['Concise.ClaudeModel.Fld.inst'+op for op in ('Add','Mul','Neg')] + [
    'Concise.FieldModel.'+inst for inst in ('Euclid.lineField','Euclid.complexField')]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read(name):
    return subprocess.check_output(['git','-C',str(ROOT),'show',REV+':'+CHECKPOINT+name]).decode()


def dependency_closure(edges, names):
    seen = set()
    todo = list(names)
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges[name] - seen)
    return seen


def plan():
    raw = (OLD/'audit.json.gz').read_bytes()
    need(sha(raw)=='0ae80831191c1978dcd5d714cba28b03a7b4f507d7102730ed21f548cbb95ce3','predecessor changed')
    edges = {n:set(d) for n,_,_,_,d in json.loads(gzip.decompress(raw))['entries']}
    old = set(edges)
    receipt = json.loads(read('signed/standalone/fold-receipt.json'))
    need(receipt['input']['source']=='5b0c4d61ed49543913ec86ef446d1d56fd3ff77123b36838d554a241190e22b0','input changed')
    for n,_,ds in receipt['result'][6]:
        need(n not in edges,n)
        edges[n]=set(ds)
    need(len(old)==14313 and len(edges)==17000, 'wrong ledger sizes')
    def visit(*names):
        return dependency_closure(edges,[ALIAS+n for n in names])
    main = visit(*MAIN)
    arith = visit('hs_exact_arithmetic')
    geo = visit('hs_exact_geometry')
    model = visit(*EXIST) | dependency_closure(edges,['Concise.ClaudeModel.row_inj'])
    joint = visit('hs_exact_readback','hs_exact_register','au_both')
    rebuild = visit('hs_rebuild_kept','hs_face_of','hs_literal_solution','hs_exact_name')
    common = (geo & model) - main
    opp = (model & rebuild) - main - common
    slices = {'Selection':main, 'Arithmetic':arith-main, 'Signs':common,
              'Geometry':geo-main-common, 'Opposites':opp,
              'Witness':model-main-common-opp, 'Recording':joint-main-arith,
              'Reconstruction':rebuild-main-geo-opp}
    need([len(x) for x in slices.values()]==[2824,6,13,170,10,1369,3,249], 'unexpected module counts')
    need(sum(map(len,slices.values()))==len(set.union(*slices.values())), 'duplicate assignment')
    sites = {}
    for name in ['signed/inventory.tsv','paths/extensions.tsv']:
        for row in csv.DictReader(io.StringIO(read(name)), delimiter='\t'):
            if row['module'].startswith('Signed'):
                sites[row['name']] = (row['module'], int(row['line']))
    rows = visit('rw_construct','rw_index_of_frame','un_compact','un_partner') - set.union(*slices.values())
    need(len(rows)==11 and rows<=old,'unexpected row dependencies')
    slices['Rows'] = rows
    comparison = visit('tmh_cube','ent_pairing','ab_value','kp_rows') | dependency_closure(edges,
        [NS.removesuffix('.Joint')+'.'+n for n in ('datum_full','MatchesAll.same','tests_reconstruct','stop_thin')])
    reply = comparison - set.union(*slices.values())
    need(len(reply)==1747 and reply<=old,'unexpected full comparison dependencies')
    need(all('.' not in n or n.startswith(('Bool.','Decidable.'))
             for n in comparison & slices['Witness']), 'comparison depends on the constructed example')
    slices['Comparison'] = reply
    inputs = {label: part & old for label,part in slices.items()}
    need(dependency_closure(edges,FIELD) <= model,'elaborator would need extra declarations')
    return edges, old, sites, slices, inputs


if __name__=='__main__':
    e,o,s,groups,inputs=plan()
    for k,v in groups.items():
        print(k,len(v),len(v&o),len(v&s.keys()-o),len(inputs[k]), [n.split('.')[-1] for n in v-o-s.keys()][:15])
