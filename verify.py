#!/usr/bin/env python3
"""Independent exact verification of a cyclic subtraction-game certificate.

Uses only Python's standard library. No hashes, random choices, or solvers.
Input JSON: {"moves": [a,b,c], "word": "010..."}.
Optional "period" must equal the word length. --require-counterexample
fails unless the exact original hypotheses and bound are violated.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path


def prime_divisors(n):
    result = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def verify(data):
    moves = data["moves"]
    if len(moves) != 3 or any(type(x) is not int for x in moves):
        raise ValueError("Exactly three integer moves are required")
    a, b, c = moves
    if not 0 < a < b < c:
        raise ValueError("Moves must satisfy 0 < a < b < c")
    word = data["word"]
    if not isinstance(word, str) or not word or set(word) - set("01"):
        raise ValueError("Nonempty binary word required")
    p = len(word)
    if "period" in data and data["period"] != p:
        raise ValueError("Claimed period differs from word length")
    w = [int(x) for x in word]
    for i in range(p):
        expected = 1 - w[(i-a) % p] * w[(i-b) % p] * w[(i-c) % p]
        if w[i] != expected:
            raise ValueError(f"Recurrence fails at index {i}")
    # The stabilizer of a cyclic word is a subgroup of Z/pZ. Its least
    # period d divides p. If d < p then d divides p/r for some prime r|p.
    # Therefore these prime-quotient checks certify primitivity exactly.
    mismatches = []
    primitive = True
    for r in prime_divisors(p):
        q = p // r
        i = next((i for i in range(p) if w[i] != w[(i+q) % p]), None)
        if i is None:
            primitive = False
        mismatches.append({"prime": r, "shift": q, "index": i})
    # Independently compute the least period using the prefix-function.
    pi = [0] * p
    for i in range(1, p):
        j = pi[i-1]
        while j and w[i] != w[j]:
            j = pi[j-1]
        if w[i] == w[j]:
            j += 1
        pi[i] = j
    d = p - pi[-1]
    if p % d:
        d = p
    if primitive != (d == p):
        raise AssertionError("Independent primitivity checks disagree")
    g = math.gcd(a, b, c)
    seed = "".join(word[i % p] for i in range(-c, 0))
    return {"moves": moves, "gcd": g, "word_length": p,
            "least_period": d, "primitive": primitive, "threshold": c*c,
            "counterexample": g == 1 and d >= c*c,
            "prime_shift_mismatches": mismatches, "seed": seed,
            "word_sha256": hashlib.sha256(word.encode("ascii")).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--require-counterexample", action="store_true")
    args = parser.parse_args()
    result = verify(json.loads(args.certificate.read_text()))
    print(json.dumps(result, indent=2))
    if args.require_counterexample and not result["counterexample"]:
        raise SystemExit("Valid cycle, but NOT a counterexample to Conjecture 4")
