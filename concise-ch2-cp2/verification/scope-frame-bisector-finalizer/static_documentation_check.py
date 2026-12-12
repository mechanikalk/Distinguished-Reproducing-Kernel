"""AST-only sequential anchor simulation; never imports or executes the finalizer."""
from pathlib import Path
import ast,json,hashlib,difflib
D=Path(__file__).parent;R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
tree=ast.parse((D/'documentation.py').read_text());env={}
def val(node):
    if isinstance(node,ast.Constant): return node.value
    if isinstance(node,ast.Name): return env[node.id]
    if isinstance(node,ast.Tuple): return tuple(val(x) for x in node.elts)
    if isinstance(node,ast.List):
        out=[]
        for x in node.elts:
            if isinstance(x,ast.Starred):out.extend(val(x.value))
            else:out.append(val(x))
        return out
    if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Add):return val(node.left)+val(node.right)
    if isinstance(node,ast.JoinedStr):
        return ''.join(x.value if isinstance(x,ast.Constant) else '<<fresh '+ast.unparse(x.value)+'>>' for x in node.values)
    raise ValueError(ast.dump(node))
for node in tree.body:
    if isinstance(node,ast.Assign) and isinstance(node.value,ast.Constant):env[node.targets[0].id]=val(node.value)
func=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='changes')
out=D/'documentation-preview';out.mkdir(exist_ok=True);records=[];diff=[]
for node in func.body:
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in {'totals','stages'}:
        env[node.targets[0].id]=val(node.value)
    if isinstance(node,ast.Expr) and isinstance(node.value,ast.Call) and isinstance(node.value.func,ast.Name) and node.value.func.id=='edit':
        call=node.value;name=val(call.args[0]);replacements=val(call.args[1]) if len(call.args)>1 else [];append=val(call.args[2]) if len(call.args)>2 else ''
        for kw in call.keywords:
            if kw.arg=='append':append=val(kw.value)
            else:raise ValueError(kw.arg)
        original=(R/name).read_text();text=original;found=[]
        for before,after in replacements:
            assert text.count(before)>0,(name,before)
            found.append({'before':before,'occurrences':text.count(before)})
            text=text.replace(before,after)
        text+=append;p=out/name;p.parent.mkdir(exist_ok=True,parents=True);p.write_text(text)
        diff.extend(difflib.unified_diff(original.splitlines(True),text.splitlines(True),fromfile=name,tofile='preview/'+name))
        records.append({'path':name,'source_sha256':hashlib.sha256(original.encode()).hexdigest(),'anchors':found,'preview_sha256':hashlib.sha256(text.encode()).hexdigest()})
assert len(records)==5
(out/'documentation.diff').write_text(''.join(diff))
result={'status':'static-sequential-anchors-passed','scope':'AST-only simulation; fresh report values are explicit placeholders, not asserted counts. No helper imports, finalizer execution, main writes or audit claims.','files':records,'documentation_helper_sha256':hashlib.sha256((D/'documentation.py').read_bytes()).hexdigest()}
(D/'static-documentation-review.json').write_text(json.dumps(result,indent=2)+'\n');print('Static sequential anchors passed for',len(records),'documents')
