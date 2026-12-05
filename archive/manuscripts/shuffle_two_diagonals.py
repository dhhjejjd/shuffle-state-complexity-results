"""Hall obstruction bound for prescribing K[i,i]=1 and K[i+1,i]=0 cyclically."""
from fractions import Fraction
from math import comb

def bad_diagonals(n,b,a,d):
    p=Fraction(a,d)
    z=1-p
    cutoff=sum(comb(n,w)*p**w*z**(n-w) for w in range(b+1))
    q=1-p*z
    # One row demand uses two rows; the other n-2 row caps are independent.
    fail=n*q**n*cutoff**(n-2)
    for s in range(2,n):
        fail+=comb(n,s)*comb(n,s-1)*q**(s*(n-s+1))
    # For the whole cycle a failing column has only zeros or only ones.
    fail+=n*(p**n+z**n)
    return fail
if __name__=='__main__':
    failure=bad_diagonals(70,33,26,64)
    cost=-((-failure.numerator*(1<<144))//failure.denominator)
    gap=620484511705753289938473843241684135
    assert gap>cost
    print('scaled failure upper', cost,'remaining lower',gap-cost)
