from peek import *
def load_table(f): return [line.rstrip('\n').split('\t') for line in open(f)]
def dep_roots(g,test):
 marked={k:k for k in g if test(k)}
 while True:
  l=len(marked)
  for k,(_,_,ds) in g.items():
   if k in marked: continue
   for d in ds:
    if d in marked:
     marked[k]=d; break
  if l==len(marked): return marked
g={n:(m,a,d.split()) for n,m,a,d in load_table('fast-graph.tsv')}
ax=dep_roots(g,lambda n:g[n][1]=='true')
ml=dep_roots(g,lambda n:g[n][0].startswith('Mathlib'))
nb=dep_roots(g,lambda n:n in ('Nat','Bool'))
def witness(roots,refs):
 return next((r for r in refs if r in roots),'')
rows=[]
for n,s,d in load_table('quick.tsv'):
 refs=d.split()
 rows.append((n,classes[n],s,witness(ax,refs),witness(ml,refs),witness(nb,refs)))
print('pending',len(rows))
print('by case',collections.Counter((s, bool(a),bool(m),bool(b)) for n,c,s,a,m,b in rows))
for n,c,s,a,m,b in rows:
 if not a and not m and s!='prop_eq': print(n,s,b)
print('Other')
for row in rows:
 if row[1]=='other':print(row)
with open('report.tsv','w') as f:
 print('name','class','head','axiom-affected','mathlib-affected','nat-bool-affected',sep='\t',file=f)
 for row in rows:print(*row,sep='\t',file=f)
