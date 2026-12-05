"""Render all 294 finite certificates for arbitrary column functions."""
from pathlib import Path
import ast
home=Path(__file__).resolve().parent
src=(home/'BalancedCore.lean').read_text(encoding='utf8')
src+='\nset_option maxHeartbeats 20000000\nset_option maxRecDepth 200000\n'
records=(home/'balanced-traps.txt').read_text().splitlines()
names=[]
for start in range(0,len(records),7):
    name=f'traps{start//7}';names.append(name);group=[]
    for l in records[start:start+7]:
        inp,w=l.split('|');ax,*v=map(int,inp.split());a,i,d,J,_=ast.literal_eval(w.strip())
        pairs=','.join(f'({x},{h})' for x,h in zip(v[:5],v[5:]))
        r=f'⟨{str(bool(ax)).lower()},[{pairs}],{a},{i},{d},{J[0]}⟩'
        group.append(f'⟨{r},{J}⟩')
    src+=f'private def {name} : List Trap := [\n'+',\n'.join(group)+']\n'
    src+=f'private theorem {name}_ok : {name}.all (fun z => decide (Fast z)) = true := by decide +kernel\n'
src+='def allTraps : List Trap := '+' ++ '.join(names)+'\n'
src+='theorem all_valid : allTraps.all (fun z => decide (Fast z)) = true := by\n  simp only [allTraps,List.all_append,'+','.join(n+'_ok' for n in names)+',Bool.and_self]\n'
src+='''
theorem all_excluded (z : Trap) (hz : z ∈ allTraps) (f g : L → L)
    (par : ∀ p ∈ z.r.pairs, f p.2 = p.1) (miss : ∀ p ∈ z.r.pairs, ∀ x, f x ≠ p.2)
    (single : ∀ a, f a = z.r.i → a = z.r.a) (next : f z.r.i = z.r.d) :
    ¬ ∃ P, ∀ i j, j ∈ K z.r.axis i ↔ Step f g P i j :=
  excludes z (valid_of_fast z (of_decide_eq_true ((List.all_eq_true.mp all_valid) z hz))) f g par miss single next
#print axioms all_excluded
end BalancedCuts
'''
(home/'BalancedCells.lean').write_text(src,encoding='utf8')
