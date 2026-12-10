#!/usr/bin/env python3
"""Compile-time hygiene of the hand-written Lean sources, checked textually.

Three patterns each made single commands of the Logos proofs take tens of
seconds. The optimization passes of scripts/perfopt/ removed them everywhere
(scripts/perfopt/fixes.md says why each is slow and what replaces it), and this
check keeps them out:

1. `rw [f]` (or `rwa`, `erw`, `rewrite`, `nth_rewrite`) with `f` a match
   function of a generated file. `rw [f]` tries `f`'s equation lemmas one by
   one until one applies, and makes them all first. Use the arm's named lemma,
   or `simp only [f]`.
2. `split ... <;> simp_all`. The last goal of a `split` carries one negated
   pattern per earlier arm, and `simp_all` rewrites every hypothesis with every
   other. Close each goal directly.
3. A theorem over 1,000 lines. Elaboration time grows faster than its length,
   and nothing in such a theorem can be reused. Split it into lemmas.

Generated files (the list in install/install-sig.sh) are not checked: their
fixes belong in the generator. An exception goes in EXCEPTIONS with its
reason. Nothing is built; the check reads every Lean source git tracks under
Cpc/ and CpcMini/ and takes about a second.
"""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PACKAGES = ("Cpc", "CpcMini")

# (path, check, declaration) -> reason. `check` is "rw", "split" or "long";
# `declaration` is the name of the declaration the hit is in.
EXCEPTIONS: dict[tuple[str, str, str], str] = {}

# A generated function with this many arms or more is a "match function" for
# check 1: with one or two arms, `rw [f]` costs nothing worth flagging.
MIN_ARMS = 3
MAX_THEOREM_LINES = 1000

# A column-0 line that starts a new command: it ends the declaration above it.
COMMAND = re.compile(
    r"^(theorem|lemma|def|private|protected|public|noncomputable|partial|unsafe|@\[|/-|--|"
    r"namespace|end\b|section|open|instance|abbrev|set_option|variable|example|attribute|#|"
    r"mutual|inductive|structure|class|macro|syntax|local|scoped|universe|opaque|axiom|module|"
    r"import|meta)")
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)")
REWRITE = re.compile(r"\b(?:rw|rwa|erw|rewrite|nth_rewrite\s+\d+|nth_rw\s+\d+)\s*\[")
SPLIT_SIMP_ALL = re.compile(r"\bsplit\b[^\n<]*<;>\s*simp_all\b")


def generated_files():
    """Package-relative paths of the files Ethos writes (LEAN_OUTPUTS)."""
    text = (ROOT / "install" / "install-sig.sh").read_text()
    block = re.search(r"^LEAN_OUTPUTS=\((.*?)^\)", text, re.M | re.S)
    if not block:
        raise SystemExit("error: LEAN_OUTPUTS not found in install/install-sig.sh")
    return set(re.findall(r'"([^"]+\.lean)"', block.group(1)))


def strip_comments(text):
    """`text` with comments blanked out (newlines kept, so line numbers hold)."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def match_functions(gen):
    """Names of the generated functions with at least MIN_ARMS match arms."""
    names = set()
    for pkg in PACKAGES:
        for rel in gen:
            path = ROOT / pkg / rel
            if not path.is_file():
                continue
            lines = strip_comments(path.read_text()).split("\n")
            for i, line in enumerate(lines):
                m = DECL.match(line)
                if not m or m.group(1) != "def":
                    continue
                arms, j = 0, i + 1
                while j < len(lines) and (lines[j][:1] in (" ", "\t", "") or not COMMAND.match(lines[j])):
                    arms += bool(re.match(r"\s+\|", lines[j]))
                    j += 1
                if arms >= MIN_ARMS:
                    names.add(m.group(2))
    return names


def rewrite_items(text, start):
    """The top-level items of the `[...]` list opening at text[start - 1]."""
    items, depth, k, i = [], 0, start, start
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")}⟩":
            depth -= 1
        elif c == "]":
            if depth == 0:
                items.append(text[k:i])
                return items
            depth -= 1
        elif c == "," and depth == 0:
            items.append(text[k:i])
            k = i + 1
        i += 1
    return items


def sources(gen):
    listed = subprocess.run(
        ["git", "ls-files", "-co", "--exclude-standard", "--", "*.lean"],
        cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    for rel in sorted(listed):
        pkg, _, inner = rel.partition("/")
        if pkg in PACKAGES and inner not in gen:
            yield rel


def main():
    gen = generated_files()
    fns = match_functions(gen)
    hits = {"rw": [], "split": [], "long": []}
    n_files = 0
    for rel in sources(gen):
        n_files += 1
        text = strip_comments((ROOT / rel).read_text())
        lines = text.split("\n")
        starts = [0]
        for line in lines:
            starts.append(starts[-1] + len(line) + 1)
        decl_at = []  # (line index, name) of each column-0 declaration
        for i, line in enumerate(lines):
            m = DECL.match(line)
            if m:
                decl_at.append((i, m.group(2)))

        def owner(pos):
            line = next(i for i in range(len(starts)) if starts[i + 1] > pos)
            name = "?"
            for i, n in decl_at:
                if i > line:
                    break
                name = n
            return line + 1, name

        for m in REWRITE.finditer(text):
            for item in rewrite_items(text, m.end()):
                t = item.strip()
                t = re.sub(r"^(←|<-)\s*", "", t)
                if t in fns:
                    line, name = owner(m.start())
                    hits["rw"].append((rel, line, name, f"rw with `{t}`"))
        for m in SPLIT_SIMP_ALL.finditer(text):
            line, name = owner(m.start())
            hits["split"].append((rel, line, name, "split <;> simp_all"))
        for i, name in decl_at:
            if DECL.match(lines[i]).group(1) not in ("theorem", "lemma"):
                continue
            j = i + 1
            while j < len(lines) and (lines[j][:1] in (" ", "\t", "") or not COMMAND.match(lines[j])):
                j += 1
            while j > i + 1 and not lines[j - 1].strip():
                j -= 1
            if j - i > MAX_THEOREM_LINES:
                hits["long"].append((rel, i + 1, name, f"{j - i} lines"))

    fail = False
    titles = {"rw": f"`rw` with a generated match function ({len(fns)} functions)",
              "split": "`split ... <;> simp_all`",
              "long": f"theorems over {MAX_THEOREM_LINES:,} lines"}
    for check, found in hits.items():
        print(f"Checking for {titles[check]}...")
        allowed = [h for h in found if (h[0], check, h[2]) in EXCEPTIONS]
        bad = [h for h in found if (h[0], check, h[2]) not in EXCEPTIONS]
        for rel, line, name, what in allowed:
            print(f"  exception: {rel}:{line} ({name}): "
                  f"{EXCEPTIONS[(rel, check, name)]}")
        for rel, line, name, what in bad:
            print(f"  FAIL: {rel}:{line} ({name}): {what}", file=sys.stderr)
        fail |= bool(bad)
        if not found:
            print(f"  {n_files} Lean sources: none")
    print()
    if fail:
        print("Proof performance check FAILED. The docstring of scripts/check-proof-performance.py "
              "says why each pattern is slow and what replaces it.", file=sys.stderr)
        return 1
    print("Proof performance check passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
