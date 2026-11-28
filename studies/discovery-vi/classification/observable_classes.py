"""Least polynomial drivers for the observables of the solution S=xP(S).

Supply integer coefficients in ascending order. Representatives are tuples over
the chosen residue ring with no trailing zeros. The empty tuple denotes zero.
Shortlex first compares tuple lengths, then compares residues lexicographically.
"""

from itertools import product
from math import gcd

if __package__:
    from . import repunit_decision as engine
else:
    import repunit_decision as engine


def _trim(residues):
    while residues and residues[-1] == 0:
        residues.pop()
    return tuple(residues)


def _standard(coefficients, modulus):
    if modulus < 1:
        raise ValueError("modulus must be positive")
    return _trim([c % modulus for c in coefficients])


def _earlier_nonzero_slopes(bound, modulus, min_degree=0):
    """Yield earlier trimmed tuples with nonzero slope and degree at least min_degree."""
    for length in range(min_degree + 1, len(bound) + 1):
        if length == 1:
            words = ((v,) for v in range(1, modulus))
        else:
            # The slope and the leading coefficient must both be nonzero.
            words = (
                (slope, *middle, leading)
                for slope in range(1, modulus)
                for middle in product(range(modulus), repeat=length - 2)
                for leading in range(1, modulus)
            )
        for word in words:
            if word == bound:
                return
            yield word


def canonical_values(coefficients, modulus):
    """Return the shortlex-least driver producing the exact coefficient values.

    For fixed slope c the jth coefficient is observable modulo
    modulus/gcd(modulus,c**j). Successive modular products avoid constructing
    c**j as an integer. The one-element ring also has the representative ().
    """
    if modulus < 1:
        raise ValueError("modulus must be positive")
    entries = iter(coefficients)
    slope = next(entries, 0) % modulus
    if slope == 0:
        return ()
    result = [slope]
    power = 1
    for coefficient in entries:
        power = (power * slope) % modulus
        if power == 0:
            break
        result.append(coefficient % (modulus // gcd(modulus, power)))
    return _trim(result)


def canonical_primary_support(coefficients, p, exponent):
    """Return the least driver having this nonzero support modulo p**exponent.

    Every candidate before the input can be tested by the exact same-base
    automaton product. This finite search may be expensive.
    """
    if exponent < 1 or p < 2 or engine.prime_powers(p) != [(p, 1)]:
        raise ValueError("a prime and a positive exponent are required")
    modulus = p**exponent
    source = _standard(coefficients, modulus)
    if not source or source[0] == 0:
        return ()
    for candidate in _earlier_nonzero_slopes(source, modulus):
        same, _ = engine.equivalent_primary(source, candidate, p, exponent)
        if same:
            return candidate
    return source


def canonical_repunit_support(coefficients, modulus, base):
    """Return the least driver for full positive base-d repunit support, or None.

    None means that the supplied polynomial is outside the specified class.
    The input provides a finite search bound once its membership is established.
    The modulus may have any number of prime factors.
    """
    source = _standard(coefficients, modulus)
    if not engine.decide(source, modulus, base)["equals"]:
        return None
    # Until the second positive repunit d+1 we must have S=c*x mod x^(d+1).
    # Consequently [x^(d+1)]xP(S) = c^d [Y^d]P must be nonzero.
    for candidate in _earlier_nonzero_slopes(source, modulus, min_degree=base):
        second_term = candidate[base] * pow(candidate[0], base, modulus) % modulus
        if second_term and engine.decide(candidate, modulus, base)["equals"]:
            return candidate
    return source
