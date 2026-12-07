#!/usr/bin/env python3
"""Fail if the documentation disagrees with the code about what is ported.

The mapped PVS results are listed by hand in four places: the `ports` array in
scripts/Audit.lean (the source of truth, checked by the axiom audit), the
"What is proved" table in README.md, SOURCE_MAP.md, and the counts stated in
README.md, SOURCE_MAP.md and VALIDATION.md. The regression-example count is
also stated by hand. This script checks that all of them agree.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ["README.md", "SOURCE_MAP.md", "VALIDATION.md"]

errors: list[str] = []


def read(rel: str) -> str:
    return (ROOT / rel).read_text(encoding="utf-8")


# 1. The mapped results, from scripts/Audit.lean.
audit = read("scripts/Audit.lean")
block = re.search(r"let ports : Array Name := #\[(.*?)\]", audit, re.S)
if block is None:
    sys.exit("check_docs: could not find the `ports` array in scripts/Audit.lean")
ports = re.findall(r"`(Daidalus\.[\w.]+)", block.group(1))
if len(ports) != len(set(ports)):
    dupes = sorted({p for p in ports if ports.count(p) > 1})
    errors.append(f"scripts/Audit.lean lists these results twice: {dupes}")
port_set = set(ports)
n_ports = len(port_set)

# 2. The README "What is proved" table must list exactly the mapped results.
readme = read("README.md")
section = re.search(r"## What is proved\n(.*?)\n## ", readme, re.S)
if section is None:
    errors.append("README.md: no '## What is proved' section")
else:
    table = set(re.findall(r"^\| `[^`]+` \| `(Daidalus\.[\w.]+)` \|", section.group(1), re.M))
    if missing := sorted(port_set - table):
        errors.append(f"README.md table is missing mapped results: {missing}")
    if extra := sorted(table - port_set):
        errors.append(f"README.md table lists results not in scripts/Audit.lean: {extra}")

# 3. SOURCE_MAP.md must mention every mapped result.
source_map = read("SOURCE_MAP.md")
if missing := sorted(p for p in port_set if not re.search(re.escape(p) + r"(?![\w.])", source_map)):
    errors.append(f"SOURCE_MAP.md does not mention mapped results: {missing}")

# 4. Every stated count of mapped results must match.
for rel in DOCS:
    text = read(rel)
    for m in re.finditer(r"\**(\d+)\**\s+named (?:source )?results", text):
        # Section histories such as "adding **25** named source results" are subtotals.
        if re.search(r"\badd(?:ing|s)?\s*$", text[max(0, m.start() - 12):m.start()]):
            continue
        if int(m.group(1)) != n_ports:
            line = text.count("\n", 0, m.start()) + 1
            errors.append(f"{rel}:{line}: states {m.group(1)} named results, but scripts/Audit.lean maps {n_ports}")

# 5. Every stated count of regression examples, and its breakdown, must match.
example_re = re.compile(r"^\s*example\b", re.M)
n_examples = sum(len(example_re.findall(p.read_text(encoding="utf-8")))
                 for p in sorted((ROOT / "Tests").rglob("*.lean")))
for rel in DOCS:
    text = read(rel)
    for m in re.finditer(r"(\d+) kernel-checked regression examples", text):
        line = text.count("\n", 0, m.start()) + 1
        if int(m.group(1)) != n_examples:
            errors.append(f"{rel}:{line}: states {m.group(1)} examples, but Tests/ has {n_examples}")
        # The breakdown that follows, e.g. "(24 vertical, ..., and 4 executable dispatch examples)".
        tail = re.match(r"[^\n]*?examples[^\n]*?examples", text[m.start():])
        if tail:
            parts = [int(n) for n in re.findall(r"(?<![\w-])(\d+) (?=[A-Za-z`])", tail.group(0)[len(m.group(0)):])]
            if parts and sum(parts) != n_examples:
                errors.append(f"{rel}:{line}: example breakdown sums to {sum(parts)}, but Tests/ has {n_examples}")

if errors:
    print("check_docs: documentation disagrees with the code:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"Docs consistent: {n_ports} mapped results and {n_examples} regression examples.")
