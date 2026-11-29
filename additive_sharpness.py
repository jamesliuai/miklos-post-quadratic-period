#!/usr/bin/env python3
"""Generate and exactly check an asymptotically sharp additive family.

The general family is proved in additive_sharpness_proof.md (ordinary math,
not Lean). Each emitted word is also independently checked exactly;
none is claimed to refute Conjecture 4.
"""
import argparse
import json
from pathlib import Path
from verify import verify


def candidate(t):
    if t < 1:
        raise ValueError("t must be positive")
    a = 3*t+1
    b = a+3
    p = 27*t*t+33*t+8
    zeros = {(a*(2*m+n-(n>0))+b*(m-(m>0)+2*n)) % p
             for m in range(a+1) for n in range(a)}
    return {"moves": [a,b,a+b], "period": p,
            "word": "".join("0" if n in zeros else "1" for n in range(p))}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("t", type=int)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    data = candidate(args.t)
    result = verify(data)
    if args.output:
        args.output.write_text(json.dumps(data)+"\n")
    print(json.dumps(result, indent=2))
