"""Generate the batch declarations of the direct cell certificates from two text inputs."""
from pathlib import Path
import ast
home=Path(__file__).resolve().parent
text=(home/'FamilyCore.lean').read_text(encoding='utf8')
lines=(home/'residual-counts.txt').read_text().splitlines()
names=[]
for start in range(0,len(lines),14):
    name='batch'+str(start//14);names.append(name);recs=[]
    for line in lines[start:start+14]:
        head,_,wit=line.split('|');ax,*v=map(int,head.split())
        pairs=','.join(f'({x},{y})' for x,y in zip(v[:5],v[5:]))
        a,i,d,j=ast.literal_eval(wit.strip())
        recs.append(f'⟨{str(bool(ax)).lower()},[{pairs}],{a},{i},{d},{j}⟩')
    text+=f'\nprivate def {name} : List Rec := [\n'+',\n'.join(recs)+']\n'
    text+=f'private theorem {name}_ok : {name}.all test = true := by decide +kernel\n'
text+='\ndef records : List Rec := '+' ++ '.join(names)+'\n'
text+='theorem records_ok : records.all test = true := by\n  simp only [records,List.all_append,'+','.join(n+'_ok' for n in names)+',Bool.and_self]\n'
text+='''
theorem every_record (r : Rec) (hr : r ∈ records) (f g : L → L)
    (par : ∀ p ∈ r.pairs, f p.2 = p.1) (miss : ∀ p ∈ r.pairs, ∀ x, f x ≠ p.2)
    (inj : Function.Injective g) (single : ∀ a, f a = r.i → a = r.a)
    (next : f r.i = r.d) : ¬ ∃ P, ∀ i j, j ∈ K r.axis i ↔ Step f g P i j :=
  excludes r ((List.all_eq_true.mp records_ok) r hr) f g par miss inj single next
#print axioms every_record
end FamilyCuts
'''
(home/'FamilyCells.lean').write_text(text,encoding='utf8')
