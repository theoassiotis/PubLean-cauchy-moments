# Verification report

This report covers mathematical snapshot 2b89c0ffa46da4a9ada586b3564f7852fffa9db1952f5035fdff46d45ee70e80.
The statement scope and limitations are given in
[CORRESPONDENCE.md](CORRESPONDENCE.md) and [CORRECTIONS.md](CORRECTIONS.md).

## Historical mathematical checks

On 5 December 2026, the sandboxed Lake Comparator accepted all 18 statements,
their permitted axiom closures and the solution proof terms. Both Nanoda and
Lean's default kernel accepted the solution export. The final launcher exited 0. An earlier attempt exited 1 during Solution
compilation because the matrix adapters needed explicit unfolding. The
successful run uses the corrected adapter proofs included here. Preliminary
sandbox tests failed in the direct shell and before the Docker namespace
settings were completed. Those tests are not accepted Comparator runs.
The normal source build passed 3,382 jobs on Lean 4.35.0 with the pinned
public dependency cache. The direct solution axiom reports contain only
propext, Quot.sound and Classical.choice.
[Comparator verdict](verification/evidence/comparator-verdict.txt) ·
[Status](verification/evidence/comparator-status.txt) ·
[Axioms](verification/evidence/axioms.txt) ·
[Build](verification/evidence/production-build.txt)

On 3 December 2026, the project audit replayed all 157 project modules through
the pinned Lean kernel and checked 1,427 exported axiom closures, 389 exact
consumers and 116 explicit/source checks. The retained replay log records
the module coverage. These are distinct from the December 5 Comparator
and Nanoda checks.
[Project replay](verification/evidence/project-kernel-replay.txt) ·
[Full library axiom reports](verification/evidence/library-axioms.txt) ·
[Audit summary](verification/evidence/library-audit-summary.txt) ·
[Full library axiom reports](verification/evidence/library-axioms.txt) ·
[Audit summary](verification/evidence/library-audit-summary.txt)

## Source binding and current checks

All 159 mathematical and comparator Lean inputs have the same executable
tokens and non-comment character layout as the historical source.
Eighteen files have comment-only cleanup. Comparator module and theorem names,
the five exposed definitions, theorem signatures, proof bodies, permitted
axioms and JSON configuration are preserved. The comparator files now live
under comparators/ComparatorChecks. Their Lake targets specify that source
directory. Public dependency lockfile and toolchain bytes are identical.
[Source binding](verification/evidence/source-binding.json) ·
[Lean source ledger](verification/lean-sources.json) ·
[Statements](verification/statements.json)

The historical logs were copied verbatim. Their archived and included
hashes are recorded. The scope is the executable mathematical snapshot and
unchanged comparator configuration. Launcher paths, source inventory checks
and exact-type consumer packaging have been adapted for this directory layout.
[Evidence hashes](verification/evidence/archival-hashes.json)

On 10 December 2026, lightweight checks passed for source-token preservation,
dependency and import completeness, file inventory and SHA-256 hashes,
documentation links, placeholder isolation, statement signature consistency,
shell syntax and public-content review. These checks do not compile Lean.

The historical source-binding record describes the earlier packaging checks.
The fresh compilation results below cover the repaired verification consumer.

## Fresh compilation checks: 10 December 2026

A fresh isolated Linux checkout of commit
`12a736944034477011fd688b25b9f9a6b1284250` passed `bash scripts/verify.sh`
(exit 0). Lean 4.35.0, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and all eight other
locked public dependencies were retained. All nine dependency source trees
were checked at their exact revisions and were clean. There are no local or
companion dependencies. Python was 3.12.14; `LEAN_NUM_THREADS=3`.

The checkout began without a `.lake` directory. Matching public dependency
artifacts were restored with `lake exe cache get` for the 132 directly imported
Mathlib modules listed in [cache roots](verification/evidence/cloud-cache-roots.txt),
covering 3,209 cached modules in total. No owned build artifacts were
restored. The ordinary `lake build` compiled all 157 production files and
passed (3,382 jobs). `lake build ComparatorChecks.Solution` passed (3,383 jobs).
`lake env lean verification/Check.lean` then compiled all 18 exact-type
consumers and emitted the 1,445 requested axiom closures. The final
`python3 verification/check.py --axiom-log .lake/release-verification/statements-and-axioms.log`
passed: 1,427 library exports and 18 solution declarations, with only
`propext`, `Classical.choice` and `Quot.sound`. No warnings or errors were
reported in this successful run. Challenge placeholders remain isolated;
production and accepted solution sources contain none.

The initial upload, `2af442e0fa402da39b5e1a324746f2cd2a32c66d`, passed both
builds and compiled the 18 main consumers, but the overall script exited 1:
the library-wide axiom commands could not resolve declarations that Solution
did not re-export. The repair adds `import CauchyMoments` directly to
verification/Check.lean and updates its hash ledgers. The subsequent successful
run used another fresh clone of the repair commit above. All 159 mathematical
and Comparator Lean files are byte-identical to the initial upload; no
mathematical definitions, theorem statements, proofs, APIs or dependency pins
changed. These are compilation and axiom checks. Comparator, Nanoda,
standalone kernel/export replay and Lean4Lean were not rerun. The historical
verdicts retain their original scope. No GitHub Actions run was performed.

[Successful build and script output](verification/evidence/cloud-build.txt) ·
[Compiled axiom reports](verification/evidence/cloud-statements-and-axioms.txt) ·
[Machine-readable compilation record](verification/evidence/cloud-compilation.json) ·
[Initial build output](verification/evidence/cloud-initial-build.txt) ·
[Initial consumer failure](verification/evidence/cloud-initial-check-failure.txt)
