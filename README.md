# Cauchy matrix moments and continuous-Hahn polynomials

Lean formalisation of *Moments of Generalized Cauchy Random Matrices and
continuous-Hahn Polynomials*, arXiv:2009.04752v2 (6 May 2021).

The main identity expresses consecutive absolute-power trace moments of
Hermitian Cauchy matrices through a continuous-Hahn polynomial. The library
proves the entire Gamma-normalised continuation, reflection and vertical
zero line, circular moments, the finite density equation, and the
large-dimension density and moment limits.

Install Lean 4.35.0 with Elan, then run:

    lake exe cache get
    lake build
    bash scripts/verify.sh

For the sandboxed Comparator and Nanoda check on Linux with Docker:

    bash scripts/verify-comparator.sh "$(lean --print-prefix)"

The lightweight source check is:

    python3 verification/check.py

The full verification scripts perform builds and proof checks.

[Correspondence](CORRESPONDENCE.md) · [Corrections](CORRECTIONS.md) ·
[Verification commands](VERIFICATION.md) · [Verification report](VERIFICATION_REPORT.md) ·
[Dependencies](DEPENDENCIES.md)

The owned source is licensed under Apache License 2.0. Dependency licences
and notices are retained under vendor/dependency-licenses.
