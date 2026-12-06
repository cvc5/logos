#!/usr/bin/env bash
#
# Print the axioms of the fully built soundness theorems, and fail on any
# beyond Lean's three standard ones.
#
# Run this after the whole proof is built (scripts/build-all-cpc-rules.sh
# --with-checker); CI runs it at the end of the `final` job of cpc-proofs.yml.
# Unlike scripts/check-checker-soundness.sh, nothing is stubbed: the theorems are
# imported from the built Cpc.ApiCorrect, so `sorryAx` is not allowed either, and
# the report covers every rule proof the theorems rest on.

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "${script_dir}/.." && pwd)"
cd "${repo_root}"

THEOREMS="correct___eo_is_refutation correct___logos_verdict correct___logos_check_proof"
ALLOWED_AXIOMS="propext Classical.choice Quot.sound"

work="$(mktemp -d "${TMPDIR:-/tmp}/logos-axioms.XXXXXX")"
trap 'rm -rf "${work}"' EXIT
scratch="${work}/ProofAxioms.lean"
{
  echo "import Cpc.ApiCorrect"
  echo
  for thm in ${THEOREMS}; do
    echo "#print axioms ${thm}"
  done
} > "${scratch}"

# shellcheck source=lean-toolchain-env.sh
source "${script_dir}/lean-toolchain-env.sh"
logos_configure_lean_toolchain

out="$(lake -d verification lean "${scratch}" 2>&1)" || {
  echo "${out}" >&2
  echo "error: could not elaborate the axiom report. Is the proof fully built?" >&2
  exit 1
}
echo "${out}"

for thm in ${THEOREMS}; do
  grep -q "'${thm}' depends on axioms" <<< "${out}" \
    || { echo "error: no axioms report for ${thm}." >&2; exit 1; }
done

used="$(tr '\n' ' ' <<< "${out}" | grep -o 'depends on axioms: \[[^]]*\]' \
  | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | sort -u)"
bad=""
for ax in ${used}; do
  case " ${ALLOWED_AXIOMS} " in
    *" ${ax} "*) ;;
    *) bad="${bad} ${ax}" ;;
  esac
done
if [ -n "${bad}" ]; then
  echo "error: the soundness theorems depend on disallowed axioms:${bad}" >&2
  echo "sorryAx means an unfinished proof; Lean.ofReduceBool/ofReduceNat come from native_decide, decide +native or bv_decide." >&2
  exit 1
fi
echo "Axioms used by the soundness theorems:" ${used}
