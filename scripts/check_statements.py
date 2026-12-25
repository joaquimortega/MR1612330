#!/usr/bin/env python3
"""Check that no declaration statement changed between a reference commit and a target tree.

Usage: python3 scripts/check_statements.py [REF] [TARGET_DIR]
  REF         git ref of the reviewed scaffold (default: scaffold-reviewed)
  TARGET_DIR  working tree to compare (default: repository root)

For every `theorem`/`lemma`/`def`/`abbrev`/`structure`/`instance` in `BrunaOrtegaCerda/**`
present at REF, the statement (text from the keyword to the first top-level `:=`, `where` or
`|`, whitespace-normalised, comments removed) must be identical in TARGET_DIR.  New declarations
are allowed; a declaration moved to another file with the same statement is accepted; removed or
changed ones are reported.  Exit code 1 if anything changed.
"""
import pathlib, re, subprocess, sys

root = pathlib.Path(__file__).resolve().parent.parent
ref = sys.argv[1] if len(sys.argv) > 1 else "scaffold-reviewed"
target = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else root

KW = r"(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*(theorem|lemma|def|abbrev|structure|instance|class)\s+"
decl_re = re.compile(r"^" + KW + r"([^\s:(\[{]+)", re.M)


def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)  # block and doc comments (non-nested is enough here)
    return re.sub(r"--[^\n]*", " ", s)


def statements(text: str) -> dict:
    text = strip_comments(text)
    out = {}
    ms = list(decl_re.finditer(text))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(text)
        chunk = text[m.start():end]
        # cut at the first top-level ':=' / ' where' / leading '|' (pattern-matching defs)
        cut = len(chunk)
        for pat in (":=", "\nwhere", " where\n", "\n  |"):
            j = chunk.find(pat)
            if j != -1:
                cut = min(cut, j)
        key = m.group(2)
        out[key] = " ".join(chunk[:cut].split())
    return out


def files_at_ref():
    ls = subprocess.run(["git", "-C", str(root), "ls-tree", "-r", "--name-only", ref,
                         "BrunaOrtegaCerda"], capture_output=True, text=True, check=True)
    for path in ls.stdout.split():
        if path.endswith(".lean"):
            txt = subprocess.run(["git", "-C", str(root), "show", f"{ref}:{path}"],
                                 capture_output=True, text=True, check=True).stdout
            yield path, txt


# Coordinator-approved removals/changes of non-main helper statements found false during
# implementation (each recorded in NOTEBOOK.md, implementation log).
APPROVED: dict[str, str] = {
    "lintegral_inner_u1_le": "unnecessary hypothesis ζ ∈ disc dropped, ζ explicit (NOTEBOOK I-03)",
    "exists_harmonicOnNhd_ae_eq": "unused hypothesis hfin dropped (NOTEBOOK I-02)",
    "ofReal_rpow_two_sub_le": "false as parsed (the ∫⁻ binder swallowed `+ ofReal ε ^ (2 - m)`); integral parenthesised (NOTEBOOK I-01)",
    "IsRadonOn.sigmaFinite": "unused instance [OpensMeasurableSpace E] dropped (quality pass, NOTEBOOK I-04)",
    "mollifier_le_div_volume": "unused instance [Nontrivial E] dropped (quality pass, NOTEBOOK I-05)",
    "ae_tendsto_mollify_of_locallyIntegrable": "unused instance [Nontrivial E] dropped after I-05 (quality pass, NOTEBOOK I-07)",
    "ae_tendsto_mollify": "unused instance [Nontrivial E] dropped after I-05 (quality pass, NOTEBOOK I-07)",
    "exists_pos_le_of_isCompact": "removed: restates Mathlib's IsCompact.exists_forall_le' (quality pass Q1, NOTEBOOK I-06)",
    "IsCarlesonOn.exists_measure_ball_inter_le": "generalized from the ball to domains: Domain/Carleson.lean (NOTEBOOK I-08)",
    "cond3_of_isCarlesonOn": "generalized from the ball to domains: Domain/Carleson.lean (NOTEBOOK I-08)",
    "measure_ball_inter_le_of_cond3": "removed: replaced by withDensity_le_of_cond3_of_ball_subset and IsC2Domain.ne_univ (NOTEBOOK I-08)",
    "withDensity_ball_lt_top_of_cond3": "removed: replaced by withDensity_le_of_cond3_of_ball_subset and IsC2Domain.ne_univ (NOTEBOOK I-08)",
    "isCarlesonOn_of_cond3": "generalized from the ball to domains: Domain/Carleson.lean (NOTEBOOK I-08)",
    "withDensity_le_of_cond3": "generalized from the ball to domains: Domain/Carleson.lean (NOTEBOOK I-08)",
    "ball_subset_cond3_region": "removed: replaced by withDensity_le_of_cond3_of_ball_subset and IsC2Domain.ne_univ (NOTEBOOK I-08)",
    "ball_ne_univ": "removed: replaced by withDensity_le_of_cond3_of_ball_subset and IsC2Domain.ne_univ (NOTEBOOK I-08)",
    "hasDerivAt_scaledRamp": "no longer private, used in Domain/Necessity.lean (NOTEBOOK I-08)",
    "deriv_scaledRamp": "no longer private, used in Domain/Necessity.lean (NOTEBOOK I-08)",
    "deriv_deriv_scaledRamp_nonneg": "no longer private, used in Domain/Necessity.lean (NOTEBOOK I-08)",
    "contDiff_scaledRamp": "no longer private, used in Domain/Necessity.lean (NOTEBOOK I-08)",
}

# Statements of the whole target tree, to recognise a declaration moved to another file (for
# instance when a long file is split): it counts as unchanged if its statement is identical there.
tree = {}
for p in sorted((target / "BrunaOrtegaCerda").rglob("*.lean")):
    for name, st in statements(p.read_text()).items():
        tree.setdefault(name, set()).add(st)

bad = 0
for path, old in files_at_ref():
    new_path = target / path
    if not new_path.exists():
        print(f"REMOVED FILE {path}")
        bad += 1
        continue
    olds, news = statements(old), statements(new_path.read_text())
    for name, st in olds.items():
        if name in APPROVED:
            if name not in news or news[name] != st:
                print(f"approved change {path}: {name} ({APPROVED[name]})")
            continue
        if name not in news:
            if st in tree.get(name, set()):
                continue  # moved to another file, statement unchanged
            print(f"REMOVED {path}: {name}")
            bad += 1
        elif news[name] != st:
            print(f"CHANGED {path}: {name}\n  old: {st}\n  new: {news[name]}")
            bad += 1
print("OK: no statement changed" if bad == 0 else f"{bad} problem(s)")
sys.exit(1 if bad else 0)
