"""Independent coefficient checks for the two signed congruences. Uses only Python 3."""
from math import comb
from fractions import Fraction


def order(n):
    if not n:
        raise ValueError("zero has no finite 2-adic order")
    n = abs(n)
    return (n & -n).bit_length() - 1


def catalan(n):
    return comb(2*n, n) // (n+1)


def quartic_coefficients(max_degree):
    powers = [[1] for _ in range(4)]
    for n in range(1,max_degree+1):
        a = powers[2][n-1] + (powers[3][n-2] if n>=2 else 0)
        powers[0].append(a)
        for p in range(1,4):
            powers[p].append(sum(powers[0][i] * powers[p-1][n-i] for i in range(n+1)))
    return powers[0]


def mathar_coefficients(max_degree):
    # The integer D-finite recurrence credited to R. J. Mathar in A186997.
    a = [1,1,4,19]
    for n in range(4,max_degree+1):
        num = (n*(28*n*n-27*n+8)*a[-1] - 6*(11*n**3-36*n*n+32*n-5)*a[-2]
               - 8*(2*n-5)*(14*n*n-52*n+51)*a[-3]
               - 32*(2*n-5)*(2*n-7)*(n-3)*a[-4])
        value, rem = divmod(num, n*(n+1)*(2*n+1))
        if rem: raise AssertionError((n, rem))
        a.append(value)
    return a


def term(h, ell):
    j = 2*ell + 1
    m = 2*(h-ell)
    coeff, rem = divmod(m * comb(2*j+m,j), 2*j+m)
    if rem: raise AssertionError((h, ell, rem))
    return catalan(h-ell-1) * (2**j) * coeff


def main():
    limit = 2048
    a = mathar_coefficients(2*limit)
    direct = quartic_coefficients(256)
    assert direct == a[:len(direct)]
    cat = 1
    for h in range(1, limit+1):
        if h>1:
            cat, rem = divmod(2*(2*h-3)*cat,h)
            assert rem==0
        leading = 4*h*cat
        e1 = 1 if h==1 else 1+order(h*(h-1))
        e2 = 1 if h==1 or h%2==0 else (5 if h==3 else 3+order(h*h-1))
        assert order(a[2*h-1]+cat) == order(cat)+e1, h
        assert order(a[2*h]+leading) == order(leading)+e2, h
        if 3<=h<=101:
            r = Fraction(term(h,1)+term(h,2),leading)
            expected = Fraction(2*(h*h-1)*(2*h+3)*(2*h**3+5*h*h+2*h-45),
                                15*(2*h-5)*(2*h-3))
            assert r==expected,h
    print('Quartic power-series recurrence matches the D-finite recurrence at indices 0..256.')
    print('Both exact signed orders hold in all 4096 tests, h=1..2048.')
    print('The exact combined rational ratio holds for 99 indices, h=3..101.')


if __name__=='__main__':
    main()
