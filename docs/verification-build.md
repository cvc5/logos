# Building and checking the correctness proof

The front page, [`../README.md`](../README.md), gives the commands to build
Logos and to check its correctness proof. This page has the rest: how the build
is split between two Lake projects, what the proof build's options do, and what
CI checks, caches and publishes.

## Two Lake projects

Both executables, `logos` and `logos-native`, build from the root Lake project
without the model semantics or proof dependencies. The separate
[`verification/`](../verification/lakefile.toml) project depends on the checker
project and owns the model semantics and correctness proofs. Mathematical
libraries needed by the semantics belong in that project; compiling the checker
does not fetch or compile them. `scripts/build.sh` routes proof targets to the
verification project, so `scripts/build.sh Cpc.Proofs.Rules.<Rule>` is
equivalent to `lake -d verification build Cpc.Proofs.Rules.<Rule>`.

`scripts/build.sh` uses the Lean version pinned in `lean-toolchain`. A direct
`lake build logos` is equivalent on supported hosts; the script additionally
falls back to the host C compiler and archiver on older Linux systems, where
Lean's bundled Clang cannot run against the host's glibc. The header of
`scripts/lean-toolchain-env.sh` describes that fallback and what to do when it
is not enough.

To remove Lake build artifacts from both projects, run `scripts/clean-build.sh`.

## Mathlib

Before the first verification build, or after updating verification
dependencies, download the precompiled Mathlib modules and their dependencies
with `bash scripts/cache-mathlib.sh`. It fetches the Mathlib modules imported
by the model and real-number bridge. Keep its module list in sync when adding
Mathlib imports. CI runs it on a dependency-cache miss for `cpc-proofs` and
`cpcmini`; on main, it then saves the shared dependencies before running proof
checks.

## Building the proof

The theorem `correct___logos_check_proof` depends on a correctness proof for
every CPC proof rule. `scripts/build-all-cpc-rules.sh --with-checker` builds
every rule and then the rest of the verification library, theorem included.
Without `--with-checker` it builds the rules only, and
`scripts/build.sh Cpc.ApiCorrect` builds the theorem afterwards.

The script builds every rule in one Lake invocation, which runs a Lean process
a core; `--jobs N` runs N at most. It is resumable: Lake caches completed
targets, so an interrupted run picks up where it left off, and
`--budget MINUTES` stops it on purpose. A failed rule does not stop the build;
its errors are printed and the script exits 1 at the end. `--check` says whether
everything is built, without building anything. `--help` lists the rest.

To work on a single rule, build just that one with
`scripts/build.sh Cpc.Proofs.Rules.<Rule>`. To typecheck `Cpc.Proofs.Checker`
and `Cpc.ApiCorrect` without building the rules, with the per-rule proofs
stubbed out, run `scripts/check-checker-soundness.sh` (about a second, once
`Cpc.Proofs.CheckerCore` is built).

## Running CI's checks locally

`bash scripts/run-ci.sh` runs the same checks as CI. This includes the full
proof build (the `cpc-proofs` group), which takes around an hour from scratch;
set `CPC_PROOFS_JOBS=N` for N Lean processes at a time at most, or run the groups
you need, e.g. `bash scripts/run-ci.sh regressions`. In CI, the `regressions`,
`cpcmini`, `checker-boundary` and `regeneration` groups are limited to 30
minutes each; the `cpc-proofs` jobs have a longer limit.

The `regeneration` group recompiles the calculus and is skipped until
`install/get-eo-compiler.sh` has been run once; see
[`../install/README.md`](../install/README.md).

## What CI checks

CI checks the full proof on every pull request that is not a draft, and on main
(the `cpc-proofs` jobs of `.github/workflows/ci.yml`, defined in
`.github/workflows/cpc-proofs.yml`; locally, `scripts/run-ci.sh cpc-proofs`):

- Every rule, `Cpc.Proofs.Checker`, `Cpc.ApiCorrect` and the rest of the
  `CpcVerification` library are built. From scratch this would take about 80
  minutes in one job, so it is split: a base job builds what the rules share,
  six jobs build the rules side by side (they do not import each other), and a
  final job gathers their builds and builds the checker
  (`scripts/cpc-proofs-plan.py` makes the split). That takes 53 minutes cold
  (2026-12-06). When little is left to build, the base job does it all.
- A failed batch does not stop the others. What every job built is saved, and
  re-running the failed jobs resumes from it.
- A pull request's first run starts from main's cached build, and Lake rebuilds
  only what changed. One that changes proofs only takes minutes. One that adds
  a rule or changes a definition many proofs share rebuilds most of the proof,
  and takes around an hour: every proof imports the generated
  `Cpc/Logos.lean`, which lists the rules. Its later pushes start from its own
  last build, and rebuild only what changed since. One that changes the
  lakefiles' `weakLeanArgs` starts from scratch: Lake does not record them, so
  it would otherwise keep what was built with the old ones.
- Drafts get the quick checks only; the full proof is built when the pull
  request is marked ready for review, and on every push after that.
- The repository's cache is limited to 10 GB. Only main saves the dependencies;
  main and each open pull request keep one build each, and a pull request's is
  removed when it is merged (the `cpc_proofs_cleanup` job of main's run of the
  merge commit); a pull request closed without merging keeps it until GitHub
  evicts it, after 7 days unused.
- A failed proof's Lean errors are printed in the job's log (after the
  collapsed output of the Lake invocation that failed) and shown as annotations
  on the run's summary page.
- A Lean command (a theorem, a definition, an attribute, ...) that uses more
  than 2*10^9 heartbeats fails the build, once the build is over. A heartbeat is
  a small memory allocation (`maxHeartbeats` counts them in thousands), so the
  count does not depend on how fast or busy the machine is. Both lakefiles turn
  on Lean's profiler, in heartbeats, for commands of 10^9 or more, so the log
  also shows those getting close, and `scripts/check-command-heartbeats.py`
  reads the build's output.
  A command that cannot be made faster yet can be allowed to take longer by
  listing it there, with a TODO.

Other CI groups check the boundaries the proof relies on:

- The `checker-boundary` group builds both executables in a temporary tree
  containing only their source imports, with all semantic and verification
  sources absent. This also excludes caches from earlier proof builds.
- `scripts/check-proof-hygiene.sh` (the `proof-hygiene` group) rejects
  `sorry`, `admit` and `axiom` textually without building anything, so an
  unproven rule cannot land silently.

## The published proof build

On main, once the whole proof is built, the `publish` job makes the build
(`.lake/build` and `verification/.lake/build`, with CpcMini's proof added) the
pre-release `build-<commit>` of this repository, for the projects that import
the proof (pathos, kairos), so that they download it instead of building it
again (`scripts/cpc-proofs-publish.sh`, whose header says how to use one). It
is a tar compressed with zstd, about 2 GB, in parts below GitHub's 2 GiB a file,
with `SHA256SUMS`; its notes name the commit, Lean and Mathlib.

A pull request never publishes, and `publish` is the only job that may write to
the repository. The ten most recent build releases are kept, and those of the
last 30 days; older ones are deleted with their tags, unless a line of their
notes starts with `pinned` (edit the release's notes on GitHub to pin or unpin
one). A run dispatched by hand with `publish_test` publishes too, from any
branch: that is for testing, in a fork.

## Measuring the pieces

`scripts/cpc-loc-summary.py` reports the size of each piece of Logos (the
specification, the checker, the parser and the correctness proof) in lines of
code.
