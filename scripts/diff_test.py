#!/usr/bin/env python3
"""
Differential testing harness for the verified Lean 4 exact-rational WCV_taumod
executable (`daidalus_eval`).

Compares `daidalus_eval` against:
  1. An independent exact arbitrary-precision Python `fractions.Fraction` oracle
     (must agree on 100% of all cases; exits non-zero on any mismatch).
  2. Optionally (`--nasa-cpp <path>`), NASA's compiled C++ DAIDALUS v2.0.4
     `larcfm::WCV_TAUMOD::WCV_interval` oracle, reporting both literal PVS-style
     nonemptiness (`time_in <= time_out`) and operational `LossData::conflict()`
     (`Util::almost_less(time_in, time_out)`) discrepancies.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
import random
import subprocess
import sys
from typing import List, Tuple

Case = Tuple[
    str,  # category
    Fraction, Fraction, Fraction, Fraction,  # TTHR, DTHR, TCOA, ZTHR
    Fraction, Fraction,  # B, T
    Fraction, Fraction, Fraction,  # sx, sy, sz
    Fraction, Fraction, Fraction,  # vx, vy, vz
]


# ---------------------------------------------------------------------------
# Independent exact rational oracle (re-implemented directly from PVS specs)
# ---------------------------------------------------------------------------

def _dot(sx: Fraction, sy: Fraction, vx: Fraction, vy: Fraction) -> Fraction:
    return sx * vx + sy * vy


def _sqv(x: Fraction, y: Fraction) -> Fraction:
    return x * x + y * y


def _det(sx: Fraction, sy: Fraction, vx: Fraction, vy: Fraction) -> Fraction:
    return sx * vy - sy * vx


def _vertical_wcv(zthr: Fraction, tcoa: Fraction, sz: Fraction, vz: Fraction) -> bool:
    if abs(sz) <= zthr:
        return True
    if sz * vz < 0:
        t = -(sz / vz)
        return 0 <= t <= tcoa
    return False


def _vertical_interval(
    zthr: Fraction, tcoa: Fraction, B: Fraction, T: Fraction, sz: Fraction, vz: Fraction
) -> Tuple[Fraction, Fraction]:
    if vz == 0:
        return (B, T) if abs(sz) <= zthr else (T, B)
    sgn = Fraction(-1) if vz < 0 else Fraction(1)
    h_in = max(zthr, abs(vz) * tcoa)
    t_in = (-sgn * h_in - sz) / vz
    t_out = (sgn * zthr - sz) / vz
    if T < t_in or t_out < B:
        return (T, B)
    return (max(B, t_in), min(T, t_out))


def _horiz_taumod_point(
    tthr: Fraction, dthr: Fraction, sx: Fraction, sy: Fraction, vx: Fraction, vy: Fraction
) -> bool:
    sqd = dthr * dthr
    sqs = _sqv(sx, sy)
    if sqs <= sqd:
        return True
    sv = _dot(sx, sy, vx, vy)
    if sv >= 0:
        return False
    sqv = _sqv(vx, vy)
    tca = -sv / sqv
    miss = _sqv(sx + tca * vx, sy + tca * vy)
    if miss > sqd:
        return False
    tmod = (sqd - sqs) / sv
    return tmod <= tthr


def _horiz_taumod_detect(
    tthr: Fraction, dthr: Fraction, H: Fraction,
    sx: Fraction, sy: Fraction, vx: Fraction, vy: Fraction,
) -> bool:
    sqd = dthr * dthr
    sqs = _sqv(sx, sy)
    if sqs <= sqd:
        return True
    sqv = _sqv(vx, vy)
    if sqv == 0:
        return False
    sv = _dot(sx, sy, vx, vy)
    if sv >= 0:
        return False
    delta = sqd * sqv - _det(sx, sy, vx, vy) ** 2
    if delta < 0:
        return False
    # Exact sqrt-free equivalence for lower root <= H
    a = sqv
    b = 2 * sv + tthr * sqv
    c = sqs + tthr * sv - sqd
    return (2 * a * H + b >= 0) or (a * H * H + b * H + c <= 0)


def exact_python_oracle(case: Case) -> bool:
    _, tthr, dthr, tcoa, zthr, B, T, sx, sy, sz, vx, vy, vz = case
    if T < B:
        return False
    if B == T:
        return (
            _horiz_taumod_point(tthr, dthr, sx + B * vx, sy + B * vy, vx, vy)
            and _vertical_wcv(zthr, tcoa, sz + B * vz, vz)
        )
    ve_in, ve_out = _vertical_interval(zthr, tcoa, B, T, sz, vz)
    if ve_out < ve_in:
        return False
    sx1 = sx + ve_in * vx
    sy1 = sy + ve_in * vy
    if ve_in == ve_out:
        return _horiz_taumod_point(tthr, dthr, sx1, sy1, vx, vy)
    return _horiz_taumod_detect(tthr, dthr, ve_out - ve_in, sx1, sy1, vx, vy)


# ---------------------------------------------------------------------------
# Test-case generation
# ---------------------------------------------------------------------------

def _rand_frac(rng: random.Random, lo: int, hi: int, max_den: int = 10) -> Fraction:
    den = rng.randint(1, max_den)
    num = rng.randint(lo * den, hi * den)
    return Fraction(num, den)


def generate_cases(seed: int = 20261202) -> List[Case]:
    rng = random.Random(seed)
    cases: List[Case] = []

    # Standard RTCA DO-365 threshold profiles (in feet / seconds)
    profiles = [
        (Fraction(35), Fraction(4000), Fraction(0), Fraction(450)),    # DO-365 Phase I DWC
        (Fraction(35), Fraction(4000), Fraction(0), Fraction(700)),    # DO-365 Phase I Preventive
        (Fraction(0), Fraction(1500), Fraction(0), Fraction(450)),     # DO-365 Phase II (DTA)
        (Fraction(0), Fraction(2200), Fraction(0), Fraction(450)),     # DO-365 Non-Coop
        (Fraction(35), Fraction(6076), Fraction(20), Fraction(450)),   # Buffered Phase I
        (Fraction(35), Fraction(6076), Fraction(20), Fraction(750)),   # Buffered Preventive
    ]

    # 1. 1200 randomized RTCA DO-365 encounters
    for i in range(1200):
        tthr, dthr, tcoa, zthr = profiles[i % len(profiles)]
        B = Fraction(0) if i % 3 != 0 else _rand_frac(rng, 0, 30, 4)
        T = B + _rand_frac(rng, 1, 240, 4)
        sx = _rand_frac(rng, -40000, 40000, 4)
        sy = _rand_frac(rng, -40000, 40000, 4)
        sz = _rand_frac(rng, -3000, 3000, 4)
        vx = Fraction(0) if i % 25 == 0 else _rand_frac(rng, -600, 600, 4)
        vy = Fraction(0) if i % 25 == 0 else _rand_frac(rng, -600, 600, 4)
        vz = Fraction(0) if i % 10 == 0 else _rand_frac(rng, -40, 40, 4)
        cases.append(("random_do365", tthr, dthr, tcoa, zthr, B, T, sx, sy, sz, vx, vy, vz))

    # 2. 300 structured exact boundary & special-branch cases
    for i in range(300):
        tthr, dthr, tcoa, zthr = profiles[i % len(profiles)]
        mode = i % 6
        if mode == 0:
            # Exact grazing (Delta = 0): sy = dthr, vy = 0
            B = Fraction(0)
            T = Fraction(120)
            vx = Fraction(-rng.randint(50, 400))
            sx = -vx * Fraction(rng.randint(10, 180))
            sy = dthr
            sz = Fraction(0)
            vz = Fraction(0)
            cases.append(("boundary_grazing", tthr, dthr, tcoa, zthr, B, T, sx, sy, sz, vx, Fraction(0), vz))
        elif mode == 1:
            # Vertical singleton touching window boundary
            B = Fraction(0)
            T = Fraction(100)
            vz = Fraction(-10)
            sz = zthr + 10 * T  # vertical entry = T (singleton!)
            cases.append(("boundary_vsingleton", tthr, dthr, Fraction(0), zthr, B, T,
                          Fraction(5000), Fraction(0), sz, Fraction(-100), Fraction(0), vz))
        elif mode == 2:
            # Point window B == T and reversed window B > T
            B = Fraction(rng.randint(1, 100))
            T = B if i % 2 == 0 else B - Fraction(1, 2)
            cases.append(("boundary_window", tthr, dthr, tcoa, zthr, B, T,
                          Fraction(8000), Fraction(500), Fraction(200),
                          Fraction(-150), Fraction(0), Fraction(-2)))
        elif mode == 3:
            # HMD filter divergence (Delta < 0 while discr > 0)
            cases.append(("boundary_hmd_filter", Fraction(35), Fraction(4000), Fraction(0), Fraction(450),
                          Fraction(0), Fraction(200),
                          Fraction(20000), Fraction(4001 + (i % 50)), Fraction(0),
                          Fraction(-200), Fraction(0), Fraction(0)))
        elif mode == 4:
            # Stationary horizontal or vertical
            cases.append(("boundary_stationary", tthr, dthr, tcoa, zthr,
                          Fraction(0), Fraction(100),
                          dthr if i % 2 == 0 else dthr + 1, Fraction(0),
                          zthr if i % 4 < 2 else zthr + 1,
                          Fraction(0), Fraction(0), Fraction(0)))
        else:
            # Exact Pythagorean RTCA DO-365 entry = 70s, perturbed by 0, -1/1000, +1/1000
            delta_T = [Fraction(0), Fraction(-1, 1000), Fraction(1, 1000)][i % 3]
            cases.append(("boundary_do365_entry", Fraction(35), Fraction(4000), Fraction(0), Fraction(450),
                          Fraction(0), Fraction(70) + delta_T,
                          Fraction(10000), Fraction(0), Fraction(0),
                          Fraction(-200, 3), Fraction(0), Fraction(0)))

    # 3. 500 IEEE-754 adversarial boundary cases (tiny perturbations, tiny speeds, cancellation)
    for i in range(500):
        mode = i % 5
        if mode == 0:
            # Near-grazing at 10^-11 .. 10^-14 around DTHR = 4000 ft (tests Delta >= 0 rounding)
            exp = rng.randint(11, 14)
            eps = Fraction(1, 10**exp) * (1 if i % 2 == 0 else -1)
            cases.append(("adv_delta_eps", Fraction(35), Fraction(4000), Fraction(0), Fraction(450),
                          Fraction(0), Fraction(150),
                          Fraction(20000), Fraction(4000) + eps, Fraction(0),
                          Fraction(-200), Fraction(0), Fraction(0)))
        elif mode == 1:
            # Tiny velocity inside/outside DTHR (tests Util::almost_equals(a, 0) in C++)
            # Note: C++ Util::almost_equals(a, 0) triggers when |v|^2 < ~1e-13, i.e., |v| ~ 1e-7!
            den = 10 ** rng.randint(6, 9)
            vx = Fraction(-1, den)
            sx = Fraction(4000) + Fraction(1 if i % 2 == 0 else -1, 10**6)
            cases.append(("adv_tiny_vel", Fraction(35), Fraction(4000), Fraction(0), Fraction(450),
                          Fraction(0), Fraction(1000),
                          sx, Fraction(0), Fraction(0), vx, Fraction(0), Fraction(0)))
        elif mode == 2:
            # Near-singleton vertical interval (ve_out - ve_in ~ 10^-12 .. 10^-15)
            # Tests Util::almost_equals(ii.low, ii.up) in C++ WCV_tvar.cpp!
            exp = rng.randint(11, 15)
            eps = Fraction(1, 10**exp)
            # vz = -10, zthr = 450, tcoa = 0, sz = 1450 - 10*eps -> v_in = 100 - eps, T = 100
            cases.append(("adv_vsingleton_eps", Fraction(35), Fraction(4000), Fraction(0), Fraction(450),
                          Fraction(0), Fraction(100),
                          Fraction(10000), Fraction(0), Fraction(1450) - 10 * eps,
                          Fraction(-200, 3), Fraction(0), Fraction(-10)))
        elif mode == 3:
            # Diagonal grazing with large range causing cancellation in Delta = D^2*sqv - det^2
            # v = (-300, -400), |v| = 500; unit normal = (4/5, -3/5); offset = 4000 ± eps
            k = rng.randint(100, 500)
            exp = rng.randint(10, 13)
            eps = Fraction(1, 10**exp) * (1 if i % 2 == 0 else -1)
            d = Fraction(4000) + eps
            sx = Fraction(300 * k) + d * Fraction(4, 5)
            sy = Fraction(400 * k) - d * Fraction(3, 5)
            cases.append(("adv_diag_cancel", Fraction(35), Fraction(4000), Fraction(0), Fraction(450),
                          Fraction(0), Fraction(k + 50),
                          sx, sy, Fraction(0), Fraction(-300), Fraction(-400), Fraction(0)))
        else:
            # Irrational root boundary for TTHR=5, DTHR=10, s=(100,0), v=(-10,0):
            # exact entry = (15 - sqrt(29))/2 = 4.8074175964327462...
            base = Fraction(4807417596432746, 10**15)
            shift = Fraction((i % 7) - 3, 10**15)
            cases.append(("adv_irrat_root", Fraction(5), Fraction(10), Fraction(0), Fraction(10),
                          Fraction(0), base + shift,
                          Fraction(100), Fraction(0), Fraction(0),
                          Fraction(-10), Fraction(0), Fraction(0)))

    return cases


def format_line(c: Case) -> str:
    vals = c[1:]
    return " ".join(f"{x.numerator} {x.denominator}" for x in vals)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--lean-bin",
        default=str(Path(__file__).resolve().parent.parent / ".lake/build/bin/daidalus_eval"),
        help="Path to compiled Lean 4 daidalus_eval binary",
    )
    ap.add_argument(
        "--nasa-cpp",
        default=None,
        help="Optional path to compiled NASA C++ DAIDALUS v2.0.4 wcv_taumod_oracle binary",
    )
    args = ap.parse_args()

    cases = generate_cases()
    payload = "\n".join(format_line(c) for c in cases) + "\n"

    # 1. Run verified Lean 4 binary
    lean_proc = subprocess.run(
        [args.lean_bin], input=payload, text=True, capture_output=True, check=True
    )
    lean_out = [line.strip() == "1" for line in lean_proc.stdout.splitlines() if line.strip()]
    assert len(lean_out) == len(cases), f"Expected {len(cases)} Lean outputs, got {len(lean_out)}"

    # 2. Run independent Python Fraction oracle
    py_out = [exact_python_oracle(c) for c in cases]
    py_mismatches = [i for i in range(len(cases)) if lean_out[i] != py_out[i]]

    print(f"Total differential test cases: {len(cases)}")
    print(f"Lean 4 verified `daidalus_eval` vs exact Python `Fraction` oracle: "
          f"{len(cases) - len(py_mismatches)}/{len(cases)} agreed ({len(py_mismatches)} mismatches)")
    if py_mismatches:
        for idx in py_mismatches[:5]:
            print(f"  MISMATCH #{idx}: {cases[idx]} lean={lean_out[idx]} py={py_out[idx]}")
        return 1

    # 3. Optional comparison against NASA C++ DAIDALUS v2.0.4
    if args.nasa_cpp:
        cpp_proc = subprocess.run(
            [args.nasa_cpp], input=payload, text=True, capture_output=True, check=True
        )
        cpp_rows = [line.strip().split() for line in cpp_proc.stdout.splitlines() if line.strip()]
        assert len(cpp_rows) == len(cases)
        cpp_pvs = [r[0] == "1" for r in cpp_rows]
        cpp_conf = [r[1] == "1" for r in cpp_rows]

        pvs_diff = [i for i in range(len(cases)) if lean_out[i] != cpp_pvs[i]]
        conf_diff = [i for i in range(len(cases)) if lean_out[i] != cpp_conf[i]]

        print(f"Lean 4 exact vs NASA C++ `WCV_interval` (time_in <= time_out): "
              f"{len(cases) - len(pvs_diff)}/{len(cases)} agreed ({len(pvs_diff)} discrepancies)")
        print(f"Lean 4 exact vs NASA C++ `LossData::conflict()` (almost_less): "
              f"{len(cases) - len(conf_diff)}/{len(cases)} agreed ({len(conf_diff)} discrepancies)")

        by_cat: dict[str, Tuple[int, int, int]] = {}
        for i, c in enumerate(cases):
            cat = c[0]
            tot, dp, dc = by_cat.get(cat, (0, 0, 0))
            by_cat[cat] = (
                tot + 1,
                dp + (1 if lean_out[i] != cpp_pvs[i] else 0),
                dc + (1 if lean_out[i] != cpp_conf[i] else 0),
            )
        print("\nBreakdown by category (total | time_in<=time_out diffs | conflict() diffs):")
        for cat, (tot, dp, dc) in by_cat.items():
            print(f"  {cat:22s}: {tot:4d} | {dp:4d} | {dc:4d}")

        if pvs_diff:
            print("\nSample IEEE-754 / numerical discrepancies (Lean exact vs C++ time_in<=time_out):")
            seen_cats = set()
            for idx in pvs_diff:
                cat = cases[idx][0]
                if cat in seen_cats:
                    continue
                seen_cats.add(cat)
                c = cases[idx]
                kind = "C++ FALSE NEGATIVE" if lean_out[idx] and not cpp_pvs[idx] else "C++ FALSE POSITIVE"
                print(f"  [{cat}] case #{idx} ({kind}): lean={lean_out[idx]} cpp_pvs={cpp_pvs[idx]} cpp_conf={cpp_conf[idx]}")
                print(f"    TTHR={c[1]} DTHR={c[2]} TCOA={c[3]} ZTHR={c[4]} [B,T]=[{float(c[5]):.15g},{float(c[6]):.15g}]")
                print(f"    s=({float(c[7]):.15g}, {float(c[8]):.15g}, {float(c[9]):.15g}) "
                      f"v=({float(c[10]):.15g}, {float(c[11]):.15g}, {float(c[12]):.15g})")

    return 0


if __name__ == "__main__":
    sys.exit(main())
