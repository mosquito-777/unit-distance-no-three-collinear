from collections import deque,Counter
import csv,sys
rows=list(csv.reader(open(sys.argv[1]),delimiter='\t'))
graph={n:set(ds) for m,k,n,*ds in rows}
assert len(graph)==len(rows)
mods={n:m for m,k,n,*ds in rows}
P='UnitDistance.'
print('modules',len(set(mods.values())),Counter(r[1] for r in rows))
roots=['unitDistanceLowerBound_unfolded','unitDistanceLowerBound','Cases.paper_exclusion','Full.exact_unit_graph','Full.full_sizes']
roots+=sys.argv[2:]
def reach(n):
 path={n:[n]}
 q=deque([n])
 while q:
  v=q.popleft()
  for w in sorted(graph[v]):
   if w not in path:
    path[w]=path[v]+[w]; q.append(w)
 return path
paths=[reach(P+r) for r in roots]
with open(sys.argv[1]+'.matrix.tsv','w') as o:
 print('module','name',*roots,sep='\t',file=o)
 for m,k,n,*_ in sorted(rows):
  print(m,n,*[int(n in p) for p in paths],sep='\t',file=o)
for r,p in zip(roots,paths):
 print('\nROOT',r,'project closure incl. root',len(p))
 assert not any(k=='exec' and n in p for m,k,n,*_ in rows)
 for suffix in ['.Model.exclude','.Cases.paper_exclusion','.no_heavy','.missing_pair','.absent_bound','.spread','.singleton','.case_one','.case_two','.case_three','.no_common_direction','.letter_sums','.label_sums','.sameLayerOfIdentity','.v_injective','.binary','.mask_product','.rep_injective','.Adj_coset','.same_of_coset','.coset_exclusion','.exact_unit_graph','.dimension_step','.ratio_asymptotic','.ratio_error','.dimension_log','.edges_eq_once','.maximum_attained','.log_factor','.all_sizes','.avoid','.clear_cross','.line_count','.diagonal_counts','.aligned_counts','.two_poles','.unitDistanceLowerBound_unfolded']:
  matches=[n for n in graph if n.endswith(suffix)]
  assert matches,suffix
  for n in sorted(matches):
   if n in p:print(' > '.join(a.removeprefix(P) for a in p[n]))
   else: print('absent',n.removeprefix(P))
