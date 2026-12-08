# Inverse-step cover for shuffle determinization

Fix maps f:A→A, g:B→B and a target relation Q⊆A×B. A letter maps each
source (i,j) to the two cells (f(i),j) and (i,g(j)). Define Safe(Q) to
consist of those sources for which both cells are in Q.

There exists P whose image under that letter is exactly Q if and only if
the image of Safe(Q) covers Q. Necessity: any such P is contained in Safe(Q).
Sufficiency: take P=Safe(Q); its image cannot leave Q by definition.
This criterion is valid without either map being a permutation and does
not require a choice of predecessors for different target cells.

A separate necessary condition is included for distinct demanded target
columns: if all those columns must be hit by a column transition from a
common allowed source set U, the number of demanded columns is at most
|U|. This follows directly from containment in g(U), without assuming g
surjective on all columns.

InverseStepCover.lean checks both statements. They concern a fixed
letter and arbitrary predecessor, not reachability from the initial cell,
and do not settle the 70×70 candidate.
