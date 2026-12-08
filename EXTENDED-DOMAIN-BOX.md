# A second domain box for the order-70 shuffle target

The target is the unchanged `candidate70.txt`. The new row domains are in
`alternative-box.json`; the forced column remains 45 (zero-based). For every row map f in the new box and every column map g, there is no predecessor relation P whose one-step image is this target. This statement does not assume that f or g is a permutation.

The proof is the same symbolic domain-box argument as in DomainBox.lean, instantiated with a second certified domain table. Its finite predicates are different: the domains change in 42 rows. The new table preserves the original displayed 70-cycle, but several rows now have only one allowed choice; no two-choice guarantee is assumed for this table.

Let d_i and e_i denote the old and new row domains. The boxes have sizes
`prod |d_i|` and `prod |e_i|`; their intersection has size `prod |d_i ∩ e_i|`, by independent choices of a row image. Therefore the number of additional excluded row maps is exactly
`4759651794505258689494583730163811133826576872036313905851711338556948480000`,
about 376.95 times the entire original certified box. The union is about 377.95 times the original size. These are counts of arbitrary **row functions**, not counts of permutations and not a global unreachability claim.

Run `python3 -O verify_alternative_box.py`. It uses standard-library sets to verify the bitmap digest, both finite separation conditions and the intersection count, and checks that ExtendedDomainBox.lean matches the source data. The Lean theorem `ExtendedDomainBox.impossible` discharges the universal quantifiers by symbolic reasoning from those finite facts; it does not enumerate functions f or g. The method of finding the domains is separate from the certificate.
