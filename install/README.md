# Regenerating the calculus

`Cpc` and `CpcMini` are compiled from the Eunoia definition of CPC rather than
written by hand. This directory is what does that.

## Updating CPC

If you changed CPC (anything under cvc5's `proofs/eo`), there are three steps,
run from the root of this repository:

```bash
# 1. Build the pinned Eunoia compiler.
install/get-eo-compiler.sh

# 2. Regenerate Cpc and CpcMini from your cvc5 checkout.
install/install-cpc.sh --all <cvc5>/proofs/eo/cpc/Cpc.eo
```

**3. Fix the proofs.** How is up to you. We recommend simply asking an AI agent
to fix them. These scripts may help, but you don't have to use them:

```bash
scripts/build.sh Cpc CpcMini                     # build the checker
scripts/build.sh Cpc.Proofs.Rules.<Rule>         # build one rule
scripts/build-all-cpc-rules.sh --with-checker    # build every proof
bash scripts/run-ci.sh                           # run what CI runs
```

Then commit everything that changed under `Cpc/`, `CpcMini/` and
`install/defs/`, in one commit.

Notes:

* Step 1 is only needed once per pinned compiler. If `ETHOS_VERSION` in
  `get-eo-compiler.sh` has changed since, for example after a pull, step 2 stops
  with an error that says to rerun it.
* Step 2 takes the whole calculus from your cvc5 checkout, so an old checkout
  undoes updates already made here.
* If step 2 stops with `ERROR: no model semantics found for <symbol>`, CPC has a
  new symbol. Say what it means in `install/defs/Cpc.eos` (and in
  `install/defs/smt.eos` if it needs a new SMT-LIB symbol), then rerun.
* Building every proof takes around an hour from scratch, and resumes where it
  stopped. Run `bash scripts/cache-mathlib.sh` before the first build.

What needs fixing in step 3 is mostly in `Cpc/Proofs/Rules/<Rule>.lean`. An
install never overwrites or deletes these files:

* a new rule gets a file with `sorry` for a proof
* a rule that changed keeps its old proof, which may fail to build
* a rule removed from CPC keeps its file, which fails to build: delete it

## Other changes

| What you want | What to run |
| ------------- | ----------- |
| Change `install/defs/Cpc.eos` or `install/defs/smt.eos` | `install/install-cpc.sh --all --cached`, then step 3. No cvc5 checkout is needed. |
| Move to the latest Ethos `main` | `scripts/bump-eoc-version.py`, then step 3. |
| Move to another Ethos commit | Edit `ETHOS_VERSION` in `install/get-eo-compiler.sh`, then step 1, `install/install-cpc.sh --all --cached` and step 3. |
| Check that `Cpc` and `CpcMini` are up to date | `install/install-cpc.sh --all --cached --check` |

`install-cpc.sh` runs `install-sig.sh` once per package. Use `install-sig.sh`
directly to compile a reduced calculus or a package of your own; `--rules`
reduces the whole package to the rules given, so use it with `--package` or
`--mini`, not on `Cpc`. Both scripts document their options under `--help`.

Requirements: `cmake` >= 3.12, a C++17 compiler, the GMP development headers
(`libgmp-dev` on Debian and Ubuntu, `gmp` on Homebrew), `python3`, `tar`, and
either `wget` or `curl`.

## What is generated

Do not edit these by hand, in either `Cpc/` or `CpcMini/`, since the next install
of that package overwrites them:

```text
Logos.lean            LogosTerm.lean        LogosTermOrder.lean
Parser.lean           SmtEval.lean          SmtSyntax.lean
SmtTyping.lean        SmtTranslate.lean     SmtModel.lean
SmtModelDefs.lean     SmtValueOrder.lean    SmtReal.lean
Spec.lean             CmdTranslation.lean   Proofs/RuleLemmas.lean
```

`CpcMini` has no `Parser.lean`.

Everything else is hand-written, apart from the initial stub of each rule file.

## The definitions

These are kept in git under `install/defs/`:

* `Cpc.cached.eo` is the signature the packages were last compiled from,
  flattened into one file. A full install of `Cpc` or `CpcMini` updates it, and
  `--cached` compiles it. The `regeneration` CI group uses it to check that the
  generated packages are up to date.
* `Cpc.eos` says what each symbol of CPC means, and `smt.eos` what each symbol of
  SMT-LIB means. `Spec.lean` and the `SmtModel` modules are compiled from them, so
  changing them changes what satisfiability means in Logos.

Declare each model key beside the operation that uses it. For example,
`Cpc.eos` declares `set_choose_id` with `declare-native` and a string
literal under `:op`. In `smt.eos`, `wrong_apply_sel_id` uses `:is` to
build a key from the constructor and field indices. EOC generates the
Lean and SMT-LIB definitions from the same declaration.

`smt.eos` has to stay compatible with the pinned compiler. When moving the pin,
compare it with `tools/eoc/semantics/smt.eos` at the new Ethos commit and bring
over what has changed.
