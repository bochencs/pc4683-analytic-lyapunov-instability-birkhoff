#!/usr/bin/env python3
"""Exact offline checks for the resonant transport construction.

Run with python3 -I -B verify_pc4683.py. These finite checks do not certify
integrability of the limiting complex structure or the infinite construction.
"""
from fractions import Fraction as Q
from random import Random


def check(ok, label):
    if not ok:
        raise AssertionError(label)


# A key is a sorted monomial in one-character indeterminates.
def add(*ps):
    ans = {}
    for p in ps:
        for k, v in p.items():
            ans[k] = ans.get(k, 0) + v
    return {k: v for k, v in ans.items() if v}


def mul(*ps):
    ans = {"": 1}
    for p in ps:
        ans = add(*({"".join(sorted(k + h)): v * w}
                    for k, v in ans.items() for h, w in p.items()))
    return ans


def sub(p, q):
    return add(p, {k: -v for k, v in q.items()})


def cubic(z):
    return mul(z, z, sub({"": 3}, mul({"": 2}, z)))


def pairing(x, y):
    return add(*(sub(mul(x[i], y[i+2]), mul(y[i], x[i+2])) for i in (0, 1)))


def differential(x, vertical, broken):
    a, b, d = ({s: 1} for s in "abd")
    i, j = (2, 0) if vertical else (0, 2)
    y = x.copy()
    y[i] = add(x[i], mul(a, x[j]), mul(b, x[j+1]))
    y[i+1] = add(x[i+1], mul({} if broken else b, x[j]), mul(d, x[j+1]))
    return y


def symbolic():
    unit, z = {"": 1}, {"z": 1}
    check(cubic(sub(unit, z)) == sub(unit, cubic(z)), "cutoff reflection")
    check(mul(z, z) != sub(unit, mul(sub(unit, z), sub(unit, z))),
          "bad cutoff passed reflection")
    x, y = [[{s: 1} for s in letters] for letters in ("efgh", "jklm")]
    for vertical in (False, True):
        for broken in (False, True):
            lhs = pairing(*(differential(v, vertical, broken) for v in (x, y)))
            check((lhs == pairing(x, y)) == (not broken), "symplectic block")
    u, v, r, s, k, delta = ({c: 1} for c in "uvrskd")
    # k is an arbitrary cutoff. H_new - H_old = delta * new_action_2.
    un = add(u, mul(k, r, s))
    vn = add(v, mul(k, s))
    old = sub(u, mul(r, v))
    new = sub(un, mul(sub(r, delta), vn))
    check(sub(new, old) == mul(delta, vn), "frequency increment")
    check(sub(new, old) != mul(delta, v), "wrong action in increment")


# Angles and times are measured in multiples of pi. Only rational sine
# values are used. Keys are phases measured in multiples of pi/6.
SINE = {0: 0, 1: Q(1, 2), 3: 1, 5: Q(1, 2),
        6: 0, 7: -Q(1, 2), 9: -1, 11: -Q(1, 2)}


def phase_sine(x, y, p, q):
    return SINE[(12 * (p*x + q*y)) % 12]


def run_word(p, q, n, a, b, x, y, flip=True):
    r = Q(p, q)
    c = (b-a) / (2*n)
    u, v = r*a, a
    for _ in range(n):
        for sign in (1, -1):
            f = sign*c*phase_sine(x, y, p, q)
            u, v = u+r*f, v+f
            check(u == r*v, "resonance along word")
            if flip:
                y += Q(sign, 2*q)
    return x, y, u, v


def stress():
    rng = Random(4683)
    for _ in range(256):
        q = rng.randrange(9, 10**6)
        p = rng.randrange(q//4 + 1, (q+1)//2)
        r = Q(p, q)
        n = rng.randrange(1, 48)
        a = Q(1, 2**rng.randrange(2, 129))
        b = 1-Q(1, 2**rng.randrange(2, 129))
        alpha = r - (r-Q(1, 4)) / 2**rng.randrange(1, 257)
        t = 1/(4*(p-q*alpha))
        check(t > 0 and 2*(p-q*alpha)*t == Q(1, 2), "detuning")
        check(run_word(p, q, n, a, b, Q(0), Q(0)) == (0, 0, r*a, a), "rest")
        check(run_word(p, q, n, a, b, t, -alpha*t) ==
              (t, -alpha*t, r*b, b), "advance")
        check(run_word(p, q, n, a, b, t, -alpha*t, False)[3] != b,
              "missing twist has gone undetected")
        y = Q(rng.choice(tuple(SINE)), 12*q)
        x = Q(rng.randint(-5, 5), p)
        v = a + (b-a)*phase_sine(x, y, p, q)
        check(run_word(p, q, n, a, b, x, y) == (x, y, r*v, v), "general phase")


def certificate(r, a, b, n):
    # Along I=(r*t,t), P >= lower on [a/2,(1+b)/2], |P'| <= 4.
    lower = r*(a/2)**2 * (1-r) * (1-b)/2
    power = 1 + int(16/lower)
    delta = Q(1, 100*power)
    check(lower > 8*delta, "collar separation")
    # Bernoulli gives (1-P)^power <= 1/(1+power*lower).
    e = 1/(1+power*lower)
    check(e < Q(1, 16), "plateau initialization")
    # For |s|<=5*delta bound |1-(1-s)^power| by the geometric sum,
    # using binom(power,j) <= power^j.
    h = 5*power*delta
    check(h < 1 and h/(1-h) < Q(1, 8), "complex collar")
    # If B = w^m(u(P)), e bounds 1-B and d bounds |dB/dt|.
    # Along the real ray the twist adds pi*(B + t*dB/dt) to the phase.
    d = Q(4*power)
    for _ in range(9):
        e, d = 3*e*e, 6*e*d
    phase_error = 2*n*(e+d)  # in units of pi
    # Each shear costs at most c*pi*phase_error in t. This bound on
    # every prefix keeps every input inside the above enlarged interval.
    action_error = (b-a)*4*phase_error
    check(action_error < min(a, 1-b)/2, "prefix bootstrap")
    check(action_error < Q(1, 10**30), "finite transport tolerance")


if __name__ == "__main__":
    symbolic()
    stress()
    for k in (3, 8, 16, 32, 64, 128):
        certificate(Q(3, 8), Q(1, 2**k), 1-Q(1, 2**k), 2**(4*k))
    print("PASS symbolic identities and negative controls")
    print("PASS 256 exact resonant transport stress cases")
    print("PASS 6 finite polynomial twist error certificates")
    print("Scope: algebra and finite estimates only.")
