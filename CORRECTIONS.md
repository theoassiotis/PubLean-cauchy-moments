# Corrections, alternative proofs and scope

## C1 — Theorem 6.1, pp. 15–16

Replace the printed P/Q Wronskian prefactor \(1/(2\pi)\) by \(1/\pi\).
The inverted Bessel coefficient becomes \(1/2\). At \(s=1,y=2\), the
original Gamma combination in Proposition 6.4 is \(1/6\), while (48)
is \(1/3\). The corrected density is consistent with the actual finite
density limit, (48) and Theorem 6.2.
See CauchyMoments/BesselLimitDensity.lean, BesselMomentConstants.lean,
Theorem61.lean, Proposition64.lean and Theorem62.lean.

## C2 — Equation (4), p. 3

The printed determinant of \((I+U)^{2s}\) can be complex. At \(N=1,s=1,U=i\)
it is \(2i\). The law uses \(|\det(I+U)|^{2s}/G(s,N)\).
The exact Cayley identity \((I+U)(I+U^*)=4(I+H^2)^{-1}\) gives the factor
and normaliser. A replacement by \(I+U^2\) is zero at the same point.
CauchyMoments/CayleyWeight.lean and CircularJacobiMeasure.lean prove
the positive Haar-relative law used in Corollary 4.4.

## C3 — Equations (9), (37), (40), pp. 4, 13–14

The printed Gamma quotient has simultaneous poles at positive half-integer s.
Use its removable value
\(i^{N-1}s(2s+N)/(2\sqrt{\pi}\Gamma(s+N+1/2))\).
CauchyMoments/GammaPrefactor.lean proves equality off the poles. The
regular actual moment formula holds for all positive s on the full strip.

## C4 — Lemma 4.2, p. 12

The inner interval needs positive length or infinitely many points.
At \(s=1,N=3,I^*=\{0\}\), (35) becomes \(20f(1)=68f(0)\).
Both \(5+12x^2\) and \(x(x-1)\) satisfy it and have degree two, but are
not proportional on the singleton. IntervalRecurrence.lean uses an
infinite set and IntervalUniqueness.lean uses positive-length open
intervals. The source application with s>3 satisfies this condition.
The separate Hahn construction supplies existence.

## C5 — Equation (17), pp. 5–6

Ordinary labelled angle volume gives
\(Y=N!(2\pi)^N G=(2\pi)^N\prod_j R_j\), with R_j the displayed Gamma ratios.
The printed (17) has an additional N!. At N=2,s=1 the labelled integral
is \(6(2\pi)^2\), whereas (17) gives \(12(2\pi)^2\). Ordinary chamber
volume divides the labelled normaliser by N!. The quotient reference
measure must be specified. The joint angle law and (17) are outside
the implementation. CircularNormalizer.lean proves the group normaliser (5).

## A1 — Alternative proofs

The general Ledoux Proposition 3.1 is absent. Concrete polynomial
differential identities and convergent Mellin integration prove the real
recurrence. Rational coefficient identities extend the Hahn formula to
all positive real s. The specialised Hahn root theorem follows directly
from the difference equation and reflection.
See PseudoJacobiProductODE.lean, MomentRecurrence.lean,
AllParameterHahn.lean and HahnZeros.lean.

## S1 — Supporting scope

The full complex-parameter ensemble, joint angle law, general Hahn
orthogonality, and Remarks 3.3, 3.4 and 4.3 are absent.
Remark 3.3's printed floor can include the divergent endpoint k=s−1/2.
Remark 3.4 needs real-part bounds and admissible shifted indices.
Generic Mellin differentiation (42) needs endpoint/derivative hypotheses.
The general complex Weber–Schafheitlin formula is replaced by real
specialisations sufficient for (48). The exported norm Gamma formula
assumes m+1<A in addition to the L² bound m<A−1/2.
See CORRESPONDENCE.md for exact declarations and actual ranges.
