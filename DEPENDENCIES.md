# Dependencies

Lean is leanprover/lean4:v4.35.0, compiler
eb6cafb7290e8bd5f2937522d8d804f58f02bafc.

| Package | Revision | Repository |
| --- | --- | --- |
| mathlib | 56a005855ea17e0b0958f73ec801ae140b0a1679 | https://github.com/leanprover-community/mathlib4.git |
| plausible | dfa4f38190d07c37e315953e08b90fe2d95b3c24 | https://github.com/leanprover-community/plausible |
| LeanSearchClient | d6b4c7be5be75ec4917c873ac50c756dc1436372 | https://github.com/leanprover-community/LeanSearchClient |
| importGraph | a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93 | https://github.com/leanprover-community/import-graph |
| proofwidgets | df72b022e558978a1c50264cfc4d7fec86fa8e04 | https://github.com/leanprover-community/ProofWidgets4 |
| aesop | 4a174c490d8707121c4a9290800489f105d85e07 | https://github.com/leanprover-community/aesop |
| Qq | dce0ad79c486cb1fb504af04f953c3466b0c6db8 | https://github.com/leanprover-community/quote4 |
| batteries | 66e469188fe07963e5cf666c7d4433f45b8131c5 | https://github.com/leanprover-community/batteries |
| Cli | c24fe6078c630e89b489bffe59b3e20ac30d12c8 | https://github.com/leanprover/lean4-cli |

There are no local/path dependencies or required companion-paper sources.
All needed owned mathematical modules are in CauchyMoments/.
The lockfile retains every exact transitive revision. Sources are available
from the public URLs above. Matching upstream Mathlib artifacts may be
restored with lake exe cache get. No dependency update is required.

The optional Docker launcher uses the Ubuntu base-image digest pinned in
comparators/Dockerfile. Historical package versions are recorded in
verification/evidence/container-versions.txt.
