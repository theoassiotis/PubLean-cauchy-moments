# Verification

The mathematical snapshot is 2b89c0ffa46da4a9ada586b3564f7852fffa9db1952f5035fdff46d45ee70e80.

Use Python 3.11 or later and the exact Lean toolchain in lean-toolchain.

    python3 verification/check.py
    lake exe cache get
    bash scripts/verify.sh

The source checker validates file inventory, file and executable-token hashes,
the 18 challenge/solution signatures, isolated challenge placeholders, exact
dependency revisions and historical evidence hashes. The full script builds
the ordinary library and Solution, then compiles verification/Check.lean,
which contains exact-type consumers and axiom reports for the 18 result
declarations and all 1,427 public library exports.

Linux users with Docker supporting nested namespaces can run:

    bash scripts/verify-comparator.sh "$(lean --print-prefix)"

The launcher uses the existing pinned Ubuntu image, Lake Comparator's
Bubblewrap sandbox and the bundled Nanoda kernel. The source and toolchain
are mounted read-only, with only the checkout's .lake directory writable.
The Docker settings permit the nested Linux namespaces required by the
supported Bubblewrap sandbox. No sandbox bypass option is used.
The comparator config permits only propext, Quot.sound and Classical.choice.
The designated Challenge theorem bodies contain intentional placeholders.
Solution and the mathematical library contain none.

Historical verdicts and the checks completed for this snapshot are reported
in [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md). The 18 result signatures
are recorded in verification/statements.json. Shared challenge imports contain
67 mathematical project modules and supporting lemmas, but none of the 18
named solution producers. The five local definitions expose the actual
trace integrals, principal angle, tangent/secant statistic and real trace.
