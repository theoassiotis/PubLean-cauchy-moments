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

A fresh clean build of this packaged directory has not been run. Comparator,
standalone export replay and independent kernel checks were not rerun during
packaging. The historical verdicts are linked through the source comparison
above. The newly supplied verification/Check.lean and adapted launchers await
their first compiled execution in this layout.
