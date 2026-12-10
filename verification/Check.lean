module
import CauchyMoments
import ComparatorChecks.Solution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open CauchyMoments CauchyComparator Matrix MeasureTheory Polynomial Set Filter Topology
open scoped Matrix Polynomial

example (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (fun H : HermitianMatrix N => Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k))
        (hermitianCauchyMeasure s N hs) := by
  exact CauchyComparator.theorem1_1_integrable s N hs k hk hsk

example
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    (∫ H : HermitianMatrix N, Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)
        ∂hermitianCauchyMeasure s N hs) =
      Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1)) := by
  exact CauchyComparator.theorem1_1 s N hs hN k hk hsk

example (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X],q.natDegree=N-1 ∧
      AnalyticOnNhd ℂ (fun k : ℂ => q.eval k) Set.univ ∧
      (∀ k : ℂ,q.eval (-k-2)=(-1:ℂ)^(N-1)*q.eval k) ∧
      (∀ k : ℂ,q.eval k=0 → k.re=-1) ∧
      ∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
        matrixMoment s N hs k hk hsk /
          (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact CauchyComparator.theorem1_1_entire s N hs hN

example (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    matrixMoment s N hs k hk hsk=cauchyEigenvalueMoment s N hs k hk hsk := by
  exact CauchyComparator.matrix_eigenvalue_moment s N hs k hk hsk

example (s : ℝ) (N : ℕ)
    (hs : 0<s) (hs3 : 3<s) (k : ℝ) (hk : 1/2<k) (hsk : k<s-5/2) :
    (2*(k:ℂ)+4)*(4*(s:ℂ)^2-(2*(k:ℂ)+3)^2)*
        matrixMoment s N hs ((k+1:ℝ):ℂ)
          (by simp only [Complex.ofReal_re]; linarith)
          (by simp only [Complex.ofReal_re]; linarith) -
      2*(2*(k:ℂ)+1)*(2*(N:ℂ)*((N:ℂ)+2*(s:ℂ))+(2*(k:ℂ)+2)^2)*
        matrixMoment s N hs (k:ℂ)
          (by simp only [Complex.ofReal_re]; linarith)
          (by simp only [Complex.ofReal_re]; linarith) -
      (2*(k:ℂ)+1)*(2*(k:ℂ))*(2*(k:ℂ)-1)*
        matrixMoment s N hs ((k-1:ℝ):ℂ)
          (by simp only [Complex.ofReal_re]; linarith)
          (by simp only [Complex.ofReal_re]; linarith)=0 := by
  exact CauchyComparator.proposition3_2 s N hs hs3 k hk hsk

example (s : ℝ) (N : ℕ) (hs : 0<s) (hhalf : 1/2<s) :
    matrixMoment s N hs 0 (by norm_num) (by norm_num; linarith) =
      Complex.ofReal (2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1))) := by
  exact CauchyComparator.proposition3_2_initial_zero s N hs hhalf

example (s : ℝ) (N : ℕ)
    (hs : 0<s) (hthreehalves : 3/2<s) (hN : 0<N) :
    matrixMoment s N hs 1 (by norm_num) (by norm_num; linarith) =
      Complex.ofReal ((2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1)))*
        (2*(N:ℝ)*s+(N:ℝ)^2+2)/((2*s+3)*(2*s-3))) := by
  exact CauchyComparator.proposition3_2_initial_one s N hs hthreehalves hN

example
    (s : ℝ) (N : ℕ) (hs : 0<s) (hs3 : 3<s) (hN : 0<N) (k : ℝ)
    (hk : 1/2<k) (hsk : k<s-5/2) :
    ((2*k+4)*(2*s+2*k+3):ℝ) *
      (matrixMoment s N hs ((k+1:ℝ):ℂ)
        (by norm_num; linarith) (by norm_num; linarith) /
        (Complex.Gamma (((k+1:ℝ):ℂ)+1/2)*
          Complex.Gamma ((s:ℂ)-((k+1:ℝ):ℂ)-1/2))) +
      (2*k*(2*k+1-2*s):ℝ) *
      (matrixMoment s N hs ((k-1:ℝ):ℂ)
        (by norm_num; linarith) (by norm_num; linarith) /
        (Complex.Gamma (((k-1:ℝ):ℂ)+1/2)*
          Complex.Gamma ((s:ℂ)-((k-1:ℝ):ℂ)-1/2))) =
      (2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2):ℝ) *
      (matrixMoment s N hs (k:ℂ)
        (by norm_num; linarith) (by norm_num; linarith) /
        (Complex.Gamma ((k:ℂ)+1/2)*Complex.Gamma ((s:ℂ)-(k:ℂ)-1/2))) := by
  exact CauchyComparator.corollary3_5 s N hs hs3 hN k hk hsk

example
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X], q.natDegree=N-1 ∧ ∀ k : ℂ,
      ∀ (hk : -1/2<k.re) (hsk : k.re<s-1/2),
      matrixMoment s N hs k hk hsk /
        (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact CauchyComparator.lemma4_1 s N hs hN

example
    (s : ℝ) (N : ℕ) (p q : ℝ[X]) (f g : ℝ → ℝ)
    (hs : 0 < s) (hN : 0 < N) (hq0 : q ≠ 0)
    {r₁ r₂ a b : ℝ} (hab : a < b)
    (hinner : Set.Ioo a b ⊆ Set.Ioo (r₁ + 1) (r₂ - 1))
    (hfpoly : Set.EqOn f p.eval (Set.Ioo r₁ r₂))
    (hgpoly : Set.EqOn g q.eval (Set.Ioo r₁ r₂))
    (hfrec : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * f (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * f (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * f x)
    (hgrec : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * g (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * g (x - 1) =
      2 * (2 * (N : ℝ) * ((N : ℝ) + 2 * s) + (2 * x + 2) ^ 2) * g x) :
    ∃ c : ℝ, Set.EqOn f (fun x => c * g x) (Set.Ioo r₁ r₂) := by
  exact CauchyComparator.lemma4_2 s N p q f g hs hN hq0 hab hinner hfpoly hgpoly hfrec hgrec

example (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
      Integrable (tangentSecantMoment k) (circularJacobiChartMeasure s N hs) ∧
      circularMoment s N hs k hk hsk=
        Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ))/
          (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
            Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
              (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1))) ∧
    ∃ q : ℂ[X],q.natDegree=N-1 ∧
      AnalyticOnNhd ℂ (fun k : ℂ => q.eval k) Set.univ ∧
      (∀ k : ℂ,q.eval (-k-2)=(-1:ℂ)^(N-1)*q.eval k) ∧
      (∀ k : ℂ,q.eval k=0 → k.re=-1) ∧
      ∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
        circularMoment s N hs k hk hsk /
          (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact CauchyComparator.corollary4_4 s N hs hN

example (s : ℝ) (N : ℕ) (hs : -1/2<s) (x : ℝ) :
    (1+x^2)^3*iteratedDeriv 3 (generalizedCauchyOnePointDensity s N hs) x+
      8*x*(1+x^2)^2*iteratedDeriv 2 (generalizedCauchyOnePointDensity s N hs) x+
      2*(1+x^2)*(3+2*(N:ℝ)*((N:ℝ)+2*s)+(7-2*s^2)*x^2)*
        iteratedDeriv 1 (generalizedCauchyOnePointDensity s N hs) x+
      4*x*(1+s^2+2*(N:ℝ)*((N:ℝ)+2*s)+(1-s^2)*x^2)*
        generalizedCauchyOnePointDensity s N hs x=0 := by
  exact CauchyComparator.proposition5_1 s N hs x

example (s : ℝ) (hs : 1/2<s) (K : Set ℝ) (hK : IsCompact K) (hKpos : K⊆Ioi 0) :
    TendstoUniformlyOn
      (fun N : ℕ => fun x : ℝ => (N:ℝ)*generalizedCauchyOnePointDensity s N (by linarith) ((N:ℝ)*x))
      (limitingCauchyBesselDensity s) atTop K := by
  exact CauchyComparator.theorem6_1 s hs K hK hKpos

example (s k : ℝ) (hs : 1/2<s) (hk : 0≤k) (hks : k<s-1/2) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,absolutePowerTrace (2*k+2) H+
        absolutePowerTrace (2*k) H ∂hermitianCauchyMeasure s N (by linarith))/(N:ℝ)^(2*k+2))
      atTop (𝓝 (s*Real.Gamma (k+1/2)*Real.Gamma (s-k-1/2)/
        (2*Real.sqrt Real.pi*Real.Gamma (k+2)*Real.Gamma (s+k+3/2)))) := by
  exact CauchyComparator.theorem6_2 s k hs hk hks

example (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,absolutePowerTrace y H
        ∂hermitianCauchyMeasure s N (by linarith))/(2*(N:ℝ)^y)) atTop
      (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)) := by
  exact CauchyComparator.proposition6_3_46 s y hs hy hys

example (s y : ℝ) (hs : 1/2<s) (hy : 0<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,absolutePowerTrace y H
        ∂hermitianCauchyMeasure s N (by linarith))/(N:ℝ)^(y+2)) atTop (𝓝 0) := by
  exact CauchyComparator.proposition6_3_47 s y hs hy hys

example (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ => ∫x : ℝ in Ioi 0,
      x^y*((N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)))
      atTop (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)) := by
  exact CauchyComparator.proposition6_3_scaled_integral s y hs hy hys

example (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      s*Real.Gamma ((y-1)/2)*Real.Gamma (s+(1-y)/2)/
        (4*Real.sqrt Real.pi*Real.Gamma (y/2+1)*Real.Gamma (s+(1+y)/2)) := by
  exact CauchyComparator.proposition6_4 s y hs hy hys

#print axioms CauchyComparator.theorem1_1_integrable
#print axioms CauchyComparator.theorem1_1
#print axioms CauchyComparator.theorem1_1_entire
#print axioms CauchyComparator.matrix_eigenvalue_moment
#print axioms CauchyComparator.proposition3_2
#print axioms CauchyComparator.proposition3_2_initial_zero
#print axioms CauchyComparator.proposition3_2_initial_one
#print axioms CauchyComparator.corollary3_5
#print axioms CauchyComparator.lemma4_1
#print axioms CauchyComparator.lemma4_2
#print axioms CauchyComparator.corollary4_4
#print axioms CauchyComparator.proposition5_1
#print axioms CauchyComparator.theorem6_1
#print axioms CauchyComparator.theorem6_2
#print axioms CauchyComparator.proposition6_3_46
#print axioms CauchyComparator.proposition6_3_47
#print axioms CauchyComparator.proposition6_3_scaled_integral
#print axioms CauchyComparator.proposition6_4
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_one_relation_of_pos
#print axioms CauchyMoments.pseudoJacobiRealKernelMomentIntegral_one_of_gt_three_halves
#print axioms CauchyMoments.cauchyEigenvalueMoment_one_of_gt_three_halves
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_reflection_of_pos
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_eval_reflection_of_pos
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_eq_realHahn_of_three_lt
#print axioms CauchyMoments.rationalPolynomialOnPositive_scaledMomentPolynomial
#print axioms CauchyMoments.rationalOnPositive_scaledHahnCoefficient
#print axioms CauchyMoments.rationalPolynomialOnPositive_scaledRealHahnPolynomial
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_eq_realHahn_of_pos
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_eq_continuousHahn_of_pos
#print axioms CauchyMoments.normalized_cauchyEigenvalueMoment_eq_continuousHahn_of_pos
#print axioms CauchyMoments.cauchyEigenvalueMoment_eq_continuousHahn_of_pos
#print axioms CauchyMoments.cauchyEigenvalueMoment_eq_continuousHahn_all_s
#print axioms CauchyMoments.differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero_of_pos
#print axioms CauchyMoments.natDegree_pseudoJacobiRealMomentPolynomial_of_pos
#print axioms CauchyMoments.natDegree_pseudoJacobiWholeLineMomentPolynomial_of_pos
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_reflection_of_pos
#print axioms CauchyMoments.cauchyEigenvalueMoment_eq_printedEq37_off_poles
#print axioms CauchyMoments.exists_polynomial_normalized_cauchyEigenvalueMoment_exact_degree
#print axioms CauchyMoments.exists_realBesselJ_bound
#print axioms CauchyMoments.regularized0F1_coeff_derivative
#print axioms CauchyMoments.hasDerivAt_regularized0F1
#print axioms CauchyMoments.hasDerivAt_besselJ
#print axioms CauchyMoments.integral_gaussianBesselMonomial
#print axioms CauchyMoments.gaussianBessel_integrated_coefficient
#print axioms CauchyMoments.integrableOn_gaussianBesselSeriesTerm
#print axioms CauchyMoments.integral_gaussianBesselSeriesTerm
#print axioms CauchyMoments.integral_norm_gaussianBesselSeriesTerm
#print axioms CauchyMoments.summable_integral_norm_gaussianBesselSeriesTerm
#print axioms CauchyMoments.integrableOn_gaussianBessel
#print axioms CauchyMoments.integral_gaussianBessel
#print axioms CauchyMoments.realBesselJ_eq_series
#print axioms CauchyMoments.gaussianBesselSeriesTerm
#print axioms CauchyMoments.gaussianBessel_integrand_eq_tsum
#print axioms CauchyMoments.adjacentBesselEnergy
#print axioms CauchyMoments.hasDerivAt_adjacentBesselEnergy
#print axioms CauchyMoments.adjacentBesselEnergy_lower
#print axioms CauchyMoments.adjacentBesselWeightedEnergy
#print axioms CauchyMoments.hasDerivAt_adjacentBesselWeightedEnergy
#print axioms CauchyMoments.adjacentBesselWeightedEnergy_antitoneOn
#print axioms CauchyMoments.exists_realBesselJ_sq_bound_infty
#print axioms CauchyMoments.besselLimitP
#print axioms CauchyMoments.besselLimitQ
#print axioms CauchyMoments.limitingCauchyBesselDensity
#print axioms CauchyMoments.besselDensityWronskian
#print axioms CauchyMoments.limitingCauchyBesselDensity_eq_wronskian
#print axioms CauchyMoments.limitingBesselMoment_inversion_integrand
#print axioms CauchyMoments.integral_limitingBesselMoment_inversion
#print axioms CauchyMoments.integrableOn_limitingBesselMoment_inversion_iff
#print axioms CauchyMoments.exists_realBesselJ_bound_infty
#print axioms CauchyMoments.integrableOn_besselMellin
#print axioms CauchyMoments.integral_besselMellinGaussian_kernel_left
#print axioms CauchyMoments.besselMellinGaussian_outer_integrand
#print axioms CauchyMoments.integral_besselMellinGaussian_outer
#print axioms CauchyMoments.integral_besselMellin
#print axioms CauchyMoments.integral_besselMellin_one
#print axioms CauchyMoments.besselMellinGaussianKernel
#print axioms CauchyMoments.besselMellinGaussian_power
#print axioms CauchyMoments.integral_besselMellinGaussian_kernel_right
#print axioms CauchyMoments.integral_norm_besselMellinGaussian_kernel_right
#print axioms CauchyMoments.integrable_besselMellinGaussianKernel
#print axioms CauchyMoments.mellin_dilation_power
#print axioms CauchyMoments.integral_mellin_dilation
#print axioms CauchyMoments.integrableOn_scaled_besselMellin
#print axioms CauchyMoments.integral_norm_scaled_besselMellin
#print axioms CauchyMoments.limitingBesselMomentValue
#print axioms CauchyMoments.printedBesselDensityCoefficient
#print axioms CauchyMoments.printed_proposition64_gamma_combination_at_one_two
#print axioms CauchyMoments.printed_proposition64_rhs_at_one_two
#print axioms CauchyMoments.printedBesselDensityCoefficient_eq_quarter
#print axioms CauchyMoments.limitingBesselMomentValue_pos
#print axioms CauchyMoments.correctedBesselDensityCoefficient
#print axioms CauchyMoments.correctedBesselDensityCoefficient_eq_half
#print axioms CauchyMoments.printed_proposition64_gamma_simplification_fails
#print axioms CauchyMoments.besselDensityWronskian_eq_three_products
#print axioms CauchyMoments.weighted_besselDensityWronskian_eq_three_products
#print axioms CauchyMoments.integrableOn_besselDensityWronskianMoment
#print axioms CauchyMoments.integrableOn_limitingCauchyBesselDensity_moment
#print axioms CauchyMoments.integral_limitingBesselMoment_eq_three_products
#print axioms CauchyMoments.integral_limitingBesselMoment_eq_square
#print axioms CauchyMoments.integral_limitingBesselMoment_eq_shifted_square
#print axioms CauchyMoments.tendsto_weighted_besselProduct_zero
#print axioms CauchyMoments.tendsto_weighted_besselProduct_atTop
#print axioms CauchyMoments.continuousOn_realBesselJ
#print axioms CauchyMoments.integrableOn_besselProduct
#print axioms CauchyMoments.integral_besselProduct_square_difference
#print axioms CauchyMoments.integral_besselProduct_weighted_energy
#print axioms CauchyMoments.integral_besselProduct_adjacent_eq_square
#print axioms CauchyMoments.integral_besselProduct_adjacent_eq_shifted_square
#print axioms CauchyMoments.integral_besselProduct_gap_two
#print axioms CauchyMoments.regularized0F1_eq_tsum
#print axioms CauchyMoments.summable_regularized0F1
#print axioms CauchyMoments.regularized0F1_coeff_contiguous
#print axioms CauchyMoments.regularized0F1_contiguous
#print axioms CauchyMoments.besselJ_recurrence
#print axioms CauchyMoments.realBesselJ_recurrence
#print axioms CauchyMoments.hasDerivAt_realBesselJ_succ
#print axioms CauchyMoments.integrableOn_besselSonine
#print axioms CauchyMoments.realBesselJ_sq_eq_sonine_integral
#print axioms CauchyMoments.besselSonineMellinKernel
#print axioms CauchyMoments.sonineMellin_scale_power
#print axioms CauchyMoments.integrableOn_besselSonineMellin_fiber
#print axioms CauchyMoments.integral_norm_besselSonineMellin_fiber
#print axioms CauchyMoments.integrable_besselSonineMellinKernel
#print axioms CauchyMoments.sonineBesselSeriesTerm
#print axioms CauchyMoments.sonineBessel_series_monomial
#print axioms CauchyMoments.sonineBessel_integrand_eq_tsum
#print axioms CauchyMoments.integrableOn_sonineBesselSeriesTerm
#print axioms CauchyMoments.integral_sonineBesselSeriesTerm
#print axioms CauchyMoments.scaled_integral_sonineBesselSeriesTerm
#print axioms CauchyMoments.summable_integral_norm_sonineBesselSeriesTerm
#print axioms CauchyMoments.real_choose_eq_gamma
#print axioms CauchyMoments.besselSquare_coefficient_convolution
#print axioms CauchyMoments.besselSquare_coefficient_duplication
#print axioms CauchyMoments.summable_real_regularized0F1
#print axioms CauchyMoments.summable_norm_real_regularized0F1
#print axioms CauchyMoments.realBesselJ_sq_eq_convolution_series
#print axioms CauchyMoments.realBesselJ_sq_eq_sonine_series
#print axioms CauchyMoments.integral_besselSquare_shift
#print axioms CauchyMoments.integral_besselSonineMellin_fiber
#print axioms CauchyMoments.integral_besselSonineMellin_other_fiber
#print axioms CauchyMoments.integral_besselSquare_weber
#print axioms CauchyMoments.hasDerivAt_weighted_adjacentBesselProduct
#print axioms CauchyMoments.hasDerivAt_weighted_besselSquare
#print axioms CauchyMoments.hasDerivAt_weighted_adjacentBesselEnergy
#print axioms CauchyMoments.weighted_adjacentBesselEnergy_eq_products
#print axioms CauchyMoments.tendsto_weighted_adjacentBesselEnergy_zero
#print axioms CauchyMoments.tendsto_weighted_adjacentBesselEnergy_atTop
#print axioms CauchyMoments.continuous_regularized0F1
#print axioms CauchyMoments.exists_realBesselJ_bound_zero
#print axioms CauchyMoments.integrableOn_betaPrime
#print axioms CauchyMoments.integral_betaPrime
#print axioms CauchyMoments.continuous_abs_rpow
#print axioms CauchyMoments.rpow_le_one_add_rpow
#print axioms CauchyMoments.integrable_absMoment_gt_one
#print axioms CauchyMoments.integrable_absMoment
#print axioms CauchyMoments.integrable_absPower_pair
#print axioms CauchyMoments.cauchyBesselProfileWronskian
#print axioms CauchyMoments.differentiable_jacobiBesselLimit
#print axioms CauchyMoments.continuousOn_jacobiBesselProfile
#print axioms CauchyMoments.continuousOn_deriv_jacobiBesselProfile
#print axioms CauchyMoments.besselLimitP_eq_profile
#print axioms CauchyMoments.besselLimitQ_eq_profile
#print axioms CauchyMoments.limitingCauchyBesselDensity_eq_profileWronskian
#print axioms CauchyMoments.le_integral_abs_deriv_of_integrable
#print axioms CauchyMoments.cauchyDensityBoundConstant
#print axioms CauchyMoments.cauchyDensityBoundConstant_pos
#print axioms CauchyMoments.weighted_cauchyDensity_le
#print axioms CauchyMoments.scaled_cauchyDensity_le_inv_sq
#print axioms CauchyMoments.hasDerivAt_cauchyPolynomial
#print axioms CauchyMoments.cauchyWeightedDerivativePolynomial
#print axioms CauchyMoments.iteratedDeriv_cauchyPolynomial
#print axioms CauchyMoments.cauchyWeight_add_nat
#print axioms CauchyMoments.iteratedDeriv_cauchyPolynomial_scaled
#print axioms CauchyMoments.contDiff_cauchyPolynomial
#print axioms CauchyMoments.cauchyDensityDifferentialOperator
#print axioms CauchyMoments.cauchyDensityPolynomial_conjugation
#print axioms CauchyMoments.cauchyDensityDifferentialOperator_conjugation
#print axioms CauchyMoments.cauchyDensityScaleConstant
#print axioms CauchyMoments.cauchyDensityScaleLimit
#print axioms CauchyMoments.cauchyDensityScaleConstant_eq_gamma
#print axioms CauchyMoments.tendsto_cauchyDensityScaleConstant
#print axioms CauchyMoments.abs_cauchyScaledWronskian_le
#print axioms CauchyMoments.exists_scaled_cauchyDensity_tail_bound
#print axioms CauchyMoments.eigenvalueVandermonde
#print axioms CauchyMoments.cauchyEigenvalueNormalizer
#print axioms CauchyMoments.cauchyEigenvalueDensity
#print axioms CauchyMoments.cauchyEigenvalueNormalizer_pos
#print axioms CauchyMoments.evaluationDeterminant_pseudoJacobi_eq_vandermonde
#print axioms CauchyMoments.cauchyEigenvalueDensity_eq_det
#print axioms CauchyMoments.cauchyEigenvalueDensity_nonneg
#print axioms CauchyMoments.integrable_pseudoJacobiFinite_pair
#print axioms CauchyMoments.integral_pseudoJacobiFinite_pair
#print axioms CauchyMoments.integrable_cauchyEigenvalueDensity
#print axioms CauchyMoments.integral_cauchyEigenvalueDensity
#print axioms CauchyMoments.integrable_statistic_cauchyEigenvalueDensity
#print axioms CauchyMoments.integral_statistic_cauchyEigenvalueDensity
#print axioms CauchyMoments.integral_statistic_cauchyEigenvalueDensity_of_bounded
#print axioms CauchyMoments.integrable_complex_pseudoJacobi_pair_of_kernel
#print axioms CauchyMoments.integral_complex_statistic_cauchyEigenvalueDensity
#print axioms CauchyMoments.cauchyMomentTest
#print axioms CauchyMoments.measurable_cauchyMomentTest
#print axioms CauchyMoments.integrable_momentTest_kernel
#print axioms CauchyMoments.cauchyMomentTest_eq_sum_of_ne_zero
#print axioms CauchyMoments.cauchyEigenvalueMoment
#print axioms CauchyMoments.integrable_cauchyEigenvalueMoment
#print axioms CauchyMoments.cauchyEigenvalueMoment_eq_kernel
#print axioms CauchyMoments.normalized_cauchyEigenvalueMoment
#print axioms CauchyMoments.exists_polynomial_normalized_cauchyEigenvalueMoment
#print axioms CauchyMoments.printedCauchyEigenvalueNormalizer
#print axioms CauchyMoments.printedCauchyMatrixNormalizer
#print axioms CauchyMoments.cauchyWeylAngularConstant
#print axioms CauchyMoments.prod_pseudoJacobiFiniteNorm_eq_printed
#print axioms CauchyMoments.cauchyEigenvalueNormalizer_eq_factorial_mul_printed
#print axioms CauchyMoments.printedCauchyMatrixNormalizer_eq_angular_factorial_mul_printed
#print axioms CauchyMoments.printedCauchyMatrixNormalizer_eq_angular_mul_actual
#print axioms CauchyMoments.printedCauchyEigenvalueNormalizer_pos
#print axioms CauchyMoments.cauchyWeylAngularConstant_pos
#print axioms CauchyMoments.printedCauchyMatrixNormalizer_pos
#print axioms CauchyMoments.cauchyWeight
#print axioms CauchyMoments.cauchyPolynomialIntegral
#print axioms CauchyMoments.cauchyWeight_neg
#print axioms CauchyMoments.cauchyWeight_pos
#print axioms CauchyMoments.integrable_cauchyMonomial
#print axioms CauchyMoments.integral_cauchyMonomial
#print axioms CauchyMoments.integrable_cauchyWeight
#print axioms CauchyMoments.integrable_cauchyPolynomial
#print axioms CauchyMoments.cauchyPolynomialIntegral_eq_sum
#print axioms CauchyMoments.cauchyPolynomialIntegral_zero
#print axioms CauchyMoments.cauchyPolynomialIntegral_add
#print axioms CauchyMoments.cauchyPolynomialIntegral_sub
#print axioms CauchyMoments.cauchyPolynomialIntegral_C_mul
#print axioms CauchyMoments.integral_cauchyMonomial_odd
#print axioms CauchyMoments.integral_cauchyMonomial_even
#print axioms CauchyMoments.integrable_cauchyStein
#print axioms CauchyMoments.cauchyPolynomialIntegral_stein
#print axioms CauchyMoments.cauchyMomentEnvelope
#print axioms CauchyMoments.integrableOn_cauchyMomentEnvelope
#print axioms CauchyMoments.continuous_pseudoJacobiKernelDensity
#print axioms CauchyMoments.continuousOn_scaledCauchyMoment
#print axioms CauchyMoments.exists_cauchyMomentEnvelope
#print axioms CauchyMoments.tendsto_scaledCauchyMoment_succ
#print axioms CauchyMoments.tendsto_scaledCauchyMoment
#print axioms CauchyMoments.scaledCauchyMoment
#print axioms CauchyMoments.scaledCauchyMoment_nonneg
#print axioms CauchyMoments.integrableOn_scaledCauchyMoment
#print axioms CauchyMoments.integral_scaledCauchyDensity
#print axioms CauchyMoments.integrableOn_scaledCauchyDensity
#print axioms CauchyMoments.scaledCauchyMoment_le_mass_add
#print axioms CauchyMoments.tendsto_scaledCauchyMoment_div_sq
#print axioms CauchyMoments.one_sub_rpow_neg_bound
#print axioms CauchyMoments.cauchyScalingWeight
#print axioms CauchyMoments.tendstoUniformlyOn_cauchyScalingWeight_Ici
#print axioms CauchyMoments.tendstoUniformlyOn_cauchyScalingWeight
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_cauchyScalingWeight
#print axioms CauchyMoments.cauchy_topNorm_ratio
#print axioms CauchyMoments.cos_two_arctan
#print axioms CauchyMoments.sin_two_arctan
#print axioms CauchyMoments.scalarCayley_eq_exp_arctan
#print axioms CauchyMoments.cayleyAngle_mem_Ioo
#print axioms CauchyMoments.cayleyAngle_sec_sq
#print axioms CauchyMoments.abs_cpow_moment_factor
#print axioms CauchyMoments.cayleyAngle_source_observable
#print axioms CauchyMoments.arctan_tan_half_principal
#print axioms CauchyMoments.scalarCayley_tan_half_principal
#print axioms CauchyMoments.principalAngle_source_observable
#print axioms CauchyMoments.hermitianCayleyMatrix_conjugate
#print axioms CauchyMoments.hermitianCayley_conjugate
#print axioms CauchyMoments.cayleyBaseMeasure
#print axioms CauchyMoments.cayleyBaseMeasure_isProbabilityMeasure
#print axioms CauchyMoments.continuous_unitaryConjugation
#print axioms CauchyMoments.map_cayleyBaseMeasure_conjugate
#print axioms CauchyMoments.unitaryGroup_secondCountableTopology
#print axioms CauchyMoments.unitaryGroup_locallyCompactSpace
#print axioms CauchyMoments.unitaryGroup_pseudoMetrizableSpace
#print axioms CauchyMoments.cayleyBaseMeasure_isHaarMeasure
#print axioms CauchyMoments.cayleyBaseMeasure_eq_haarProbability
#print axioms CauchyMoments.measurePreserving_hermitianCayley_haar
#print axioms CauchyMoments.isOpen_cayleyUnitaryChart
#print axioms CauchyMoments.ae_cayleyBaseMeasure_chart
#print axioms CauchyMoments.ae_haarProbability_cayleyChart
#print axioms CauchyMoments.lintegral_haarProbability_cayley
#print axioms CauchyMoments.unitaryMeasureStabilizer
#print axioms CauchyMoments.cayleyBaseStabilizer_conjugate
#print axioms CauchyMoments.coordinateUnitary_zero_mem_cayleyBaseStabilizer
#print axioms CauchyMoments.coordinateUnitary_mem_cayleyBaseStabilizer
#print axioms CauchyMoments.map_cayleyBaseMeasure_mul_left
#print axioms CauchyMoments.cayleyBaseMeasure_isMulLeftInvariant
#print axioms CauchyMoments.hermitianCayleyMatrix
#print axioms CauchyMoments.cayleyDenominator_eq_cfc
#print axioms CauchyMoments.cayleyNumerator_eq_cfc
#print axioms CauchyMoments.isUnit_cayleyDenominator
#print axioms CauchyMoments.hermitianCayleyMatrix_eq_cfc
#print axioms CauchyMoments.hermitianCayleyMatrix_mem_unitary
#print axioms CauchyMoments.hermitianCayley
#print axioms CauchyMoments.one_add_hermitianCayley_eq_cfc
#print axioms CauchyMoments.isUnit_one_add_hermitianCayley
#print axioms CauchyMoments.unitaryInverseCayleyMatrix
#print axioms CauchyMoments.unitaryInverseCayleyMatrix_hermitianCayley
#print axioms CauchyMoments.hermitianCayley_injective
#print axioms CauchyMoments.unitaryInverseCayleyMatrix_mul_one_add
#print axioms CauchyMoments.unitaryInverseCayleyMatrix_isHermitian
#print axioms CauchyMoments.CayleyUnitaryChart
#print axioms CauchyMoments.unitaryInverseCayley
#print axioms CauchyMoments.hermitianCayleyChart
#print axioms CauchyMoments.unitaryInverseCayley_hermitianCayleyChart
#print axioms CauchyMoments.hermitianCayleyChart_unitaryInverseCayley
#print axioms CauchyMoments.cayleyEquiv
#print axioms CauchyMoments.phaseScalar
#print axioms CauchyMoments.phaseScalar_normSq
#print axioms CauchyMoments.phaseScalar_star_mul
#print axioms CauchyMoments.phaseScalar_mul_star
#print axioms CauchyMoments.phaseScalar_plus_factor
#print axioms CauchyMoments.phaseScalar_minus_factor
#print axioms CauchyMoments.phaseScalar_plus_row
#print axioms CauchyMoments.phaseScalar_minus_row
#print axioms CauchyMoments.hermitianRankOne
#print axioms CauchyMoments.phaseHermitianBorder
#print axioms CauchyMoments.phaseDenominatorMatrix
#print axioms CauchyMoments.phaseDiagonalMatrix
#print axioms CauchyMoments.phaseHermitianBorder_plus_factor
#print axioms CauchyMoments.phaseHermitianBorder_minus_factor
#print axioms CauchyMoments.det_phaseDenominatorMatrix
#print axioms CauchyMoments.phaseDiagonalMatrix_mem_unitary
#print axioms CauchyMoments.phaseUnitary
#print axioms CauchyMoments.hermitianCayleyMatrix_mul_denominator
#print axioms CauchyMoments.hermitianCayleyMatrix_phaseHermitianBorder
#print axioms CauchyMoments.hermitianCayley_phaseHermitianBorder
#print axioms CauchyMoments.normSq_det_cayleyDenominator
#print axioms CauchyMoments.det_one_add_sq_phaseHermitianBorder_mul
#print axioms CauchyMoments.phaseBorderJacobian_mul_baseDensity_real
#print axioms CauchyMoments.phaseBorderJacobian_mul_baseDensity
#print axioms CauchyMoments.lintegral_cayleyBaseMeasure
#print axioms CauchyMoments.lintegral_cayleyBaseMeasure_phase
#print axioms CauchyMoments.map_cayleyBaseMeasure_phase
#print axioms CauchyMoments.phaseBorderJacobian
#print axioms CauchyMoments.measurable_phaseBorderJacobian
#print axioms CauchyMoments.normSq_phaseBorderScale
#print axioms CauchyMoments.lintegral_hermitian_border_reverse
#print axioms CauchyMoments.lintegral_hermitianEntryMeasure_border_reverse
#print axioms CauchyMoments.lintegral_phaseHermitianBorder_translation
#print axioms CauchyMoments.lintegral_phaseHermitianBorder_fiber
#print axioms CauchyMoments.lintegral_phaseHermitianBorder
#print axioms CauchyMoments.continuous_hermitianRankOne
#print axioms CauchyMoments.measurable_phaseHermitianBorder
#print axioms CauchyMoments.scalarCayley
#print axioms CauchyMoments.scalarCayley_denominator_ne_zero
#print axioms CauchyMoments.scalarCayley_normSq
#print axioms CauchyMoments.scalarCayley_norm
#print axioms CauchyMoments.one_add_scalarCayley
#print axioms CauchyMoments.one_add_scalarCayley_ne_zero
#print axioms CauchyMoments.scalarCayley_inverse_identity
#print axioms CauchyMoments.normSq_one_add_scalarCayley
#print axioms CauchyMoments.scalarCayley_injective
#print axioms CauchyMoments.continuous_hermitianCayleyMatrix
#print axioms CauchyMoments.continuous_hermitianCayley
#print axioms CauchyMoments.continuous_hermitianCayleyChart
#print axioms CauchyMoments.continuous_unitaryInverseCayley
#print axioms CauchyMoments.cayleyHomeomorph
#print axioms CauchyMoments.cayleyMeasurableEquiv
#print axioms CauchyMoments.one_add_hermitian_sq_eq_cfc
#print axioms CauchyMoments.cayley_positive_operator_identity
#print axioms CauchyMoments.cayley_det_norm_sq
#print axioms CauchyMoments.norm_det_one_add_rpow
#print axioms CauchyMoments.cayley_modulus_weight
#print axioms CauchyMoments.measurable_circularMomentObservable
#print axioms CauchyMoments.integrable_circularMomentObservable
#print axioms CauchyMoments.circularCauchyMoment
#print axioms CauchyMoments.circularCauchyMoment_eq_hermitianCauchyMoment
#print axioms CauchyMoments.circularCauchyMoment_eq_continuousHahn
#print axioms CauchyMoments.normalized_circularCauchyMoment
#print axioms CauchyMoments.exists_entire_normalized_circularCauchyMoment
#print axioms CauchyMoments.circularCauchyMoment_ne_zero
#print axioms CauchyMoments.hermitianCayleyMatrix_diagonal
#print axioms CauchyMoments.circularEigenangles
#print axioms CauchyMoments.circularEigenangles_mem_Ioo
#print axioms CauchyMoments.circularEigenangles_spectral
#print axioms CauchyMoments.circularMomentObservable
#print axioms CauchyMoments.circularMomentObservable_eq_trace_inverse
#print axioms CauchyMoments.circularMomentObservable_cayley
#print axioms CauchyMoments.circularMomentObservable_eq_of_diagonalization
#print axioms CauchyMoments.circularJacobiChartMeasure
#print axioms CauchyMoments.map_circularJacobiChartMeasure_subtype
#print axioms CauchyMoments.map_hermitianCauchyMeasure_cayleyChart
#print axioms CauchyMoments.circularJacobiChartMeasure_isProbabilityMeasure
#print axioms CauchyMoments.lintegral_circularJacobiChartMeasure
#print axioms CauchyMoments.integral_circularJacobiChartMeasure
#print axioms CauchyMoments.integrable_circularJacobiChartMeasure_iff
#print axioms CauchyMoments.circularJacobiChartMeasure_eq_haar_comap
#print axioms CauchyMoments.measurePreserving_circularJacobiChart_subtype
#print axioms CauchyMoments.circularJacobiDensity
#print axioms CauchyMoments.circularJacobiDensity_nonneg
#print axioms CauchyMoments.continuous_circularJacobiDensity
#print axioms CauchyMoments.circularJacobiDensity_cayley
#print axioms CauchyMoments.hermitianCauchyBaseDensity_mul_circular
#print axioms CauchyMoments.circularJacobiMeasure
#print axioms CauchyMoments.map_withDensity_comp
#print axioms CauchyMoments.hermitianCauchyMeasure_eq_base_tilt
#print axioms CauchyMoments.map_hermitianCauchyMeasure_cayley_haar
#print axioms CauchyMoments.map_hermitianCauchyMeasure_cayley
#print axioms CauchyMoments.circularJacobiMeasure_isProbabilityMeasure
#print axioms CauchyMoments.measurePreserving_hermitianCayley_circular
#print axioms CauchyMoments.lintegral_circularJacobiDensity_haar
#print axioms CauchyMoments.integrable_circularJacobiDensity_haar
#print axioms CauchyMoments.integral_circularJacobiDensity_haar
#print axioms CauchyMoments.integral_circularJacobiWeight_haar
#print axioms CauchyMoments.circularJacobiMeasure_eq_withDensity_haar
#print axioms CauchyMoments.lintegral_circularJacobiMeasure
#print axioms CauchyMoments.lintegral_circularJacobi_haar
#print axioms CauchyMoments.integrable_circularJacobiMeasure_iff
#print axioms CauchyMoments.integral_circularJacobiMeasure
#print axioms CauchyMoments.integrable_circularJacobi_haar_iff
#print axioms CauchyMoments.integral_circularJacobi_haar
#print axioms CauchyMoments.circularJacobiDensity_pos_on_chart
#print axioms CauchyMoments.ae_haarProbability_circularJacobiDensity_pos
#print axioms CauchyMoments.ae_circularJacobiMeasure_chart
#print axioms CauchyMoments.integrable_circularJacobiWeight_haar
#print axioms CauchyMoments.integral_weighted_circularJacobi_haar
#print axioms CauchyMoments.integrable_weighted_circularJacobi_haar_iff
#print axioms CauchyMoments.printedCircularNormalizer
#print axioms CauchyMoments.printedCircularNormalizer_eq_prod
#print axioms CauchyMoments.printedCircularNormalizer_pos
#print axioms CauchyMoments.circular_two_power
#print axioms CauchyMoments.printedCircularNormalizer_eq_matrix_ratio
#print axioms CauchyMoments.printedCircularNormalizer_zero
#print axioms CauchyMoments.complexUnitaryRealEquiv
#print axioms CauchyMoments.complexUnitaryRealEquiv_apply
#print axioms CauchyMoments.complexUnitaryRealEquiv_det
#print axioms CauchyMoments.complexUnitary_mulVec_measurePreserving
#print axioms CauchyMoments.lintegral_complexUnitary_mulVec
#print axioms CauchyMoments.integral_complexUnitary_mulVec
#print axioms CauchyMoments.complexBorderUnitary_measurePreserving
#print axioms CauchyMoments.map_complex_normSq_volume
#print axioms CauchyMoments.complexSquaredRadii
#print axioms CauchyMoments.measurable_complexSquaredRadii
#print axioms CauchyMoments.map_complexSquaredRadii_volume
#print axioms CauchyMoments.lintegral_complexSquaredRadii
#print axioms CauchyMoments.lintegral_real_complexSquaredRadii
#print axioms CauchyMoments.map_real_complexSquaredRadii_volume
#print axioms CauchyMoments.lintegral_complexBorderSquaredRadii
#print axioms CauchyMoments.complexScalarRealLinearMap
#print axioms CauchyMoments.complexScalarRealLinearMap_det
#print axioms CauchyMoments.map_complex_smul_volume
#print axioms CauchyMoments.lintegral_complex_smul
#print axioms CauchyMoments.circularCauchyMoment_eq_source_haar_integral
#print axioms CauchyMoments.normalized_circularCauchyMoment_eq_printedEq40
#print axioms CauchyMoments.circularCauchyMoment_eq_printedEq40
#print axioms CauchyMoments.circularCauchyMoment_eq_continuousHahn_source_variable
#print axioms CauchyMoments.integral_circularMoment_extension
#print axioms CauchyMoments.integrable_circularMoment_extension
#print axioms CauchyMoments.corollary4_4
#print axioms CauchyMoments.differenceOperator
#print axioms CauchyMoments.differenceOperator_zero
#print axioms CauchyMoments.differenceOperator_add
#print axioms CauchyMoments.differenceOperator_sub
#print axioms CauchyMoments.differenceOperator_C_mul
#print axioms CauchyMoments.differenceOperator_expanded
#print axioms CauchyMoments.differenceOperator_eval
#print axioms CauchyMoments.coeff_shift_neg
#print axioms CauchyMoments.coeff_operator_X_pow
#print axioms CauchyMoments.cauchyEigenvalueMoment_ofReal
#print axioms CauchyMoments.cauchyEigenvalueMoment_ofReal_normalized
#print axioms CauchyMoments.cauchyEigenvalueMoment_zero
#print axioms CauchyMoments.Gamma_negative_shift_mul_ascPochhammer
#print axioms CauchyMoments.Gamma_source_negative_ne_zero
#print axioms CauchyMoments.printedEq37_gamma_denominator_ne_zero
#print axioms CauchyMoments.Gamma_source_negative_shift_ratio
#print axioms CauchyMoments.I_neg_nat_mul_neg_one_pow
#print axioms CauchyMoments.printedEq37_prefactor_eq_regular_complex
#print axioms CauchyMoments.printedEq37_prefactor_eq_regular
#print axioms CauchyMoments.realGamma_add_nat_eq_prod
#print axioms CauchyMoments.realGammaSeq_eq_ratio
#print axioms CauchyMoments.tendsto_realGamma_ratio
#print axioms CauchyMoments.generalizedCauchyFinite_L2
#print axioms CauchyMoments.generalizedCauchyFinite_admissible
#print axioms CauchyMoments.generalizedCauchyFinitePolynomial
#print axioms CauchyMoments.generalizedCauchyFiniteNorm
#print axioms CauchyMoments.generalizedCauchyKernelPolynomial
#print axioms CauchyMoments.generalizedCauchyOnePointDensity
#print axioms CauchyMoments.generalizedCauchyFiniteNorm_pos
#print axioms CauchyMoments.generalizedCauchyKernelPolynomial_eq_positive
#print axioms CauchyMoments.generalizedCauchyOnePointDensity_eq_positive
#print axioms CauchyMoments.natDegree_generalizedCauchyFinitePolynomial
#print axioms CauchyMoments.monic_generalizedCauchyFinitePolynomial
#print axioms CauchyMoments.natDegree_generalizedCauchyKernelPolynomial_le
#print axioms CauchyMoments.generalizedCauchyKernelPolynomial_eval_nonneg
#print axioms CauchyMoments.generalizedCauchyKernelPolynomial_eval_pos
#print axioms CauchyMoments.generalizedCauchyOnePointDensity_nonneg
#print axioms CauchyMoments.generalizedCauchyOnePointDensity_pos
#print axioms CauchyMoments.integrable_generalizedCauchyOnePointDensity
#print axioms CauchyMoments.integral_generalizedCauchyOnePointDensity
#print axioms CauchyMoments.generalizedCauchyEigenvalueNormalizer
#print axioms CauchyMoments.generalizedCauchyEigenvalueDensity
#print axioms CauchyMoments.generalizedCauchyEigenvalueNormalizer_pos
#print axioms CauchyMoments.evaluationDeterminant_generalizedCauchy_eq_vandermonde
#print axioms CauchyMoments.generalizedCauchyEigenvalueDensity_eq_det
#print axioms CauchyMoments.generalizedCauchyEigenvalueDensity_nonneg
#print axioms CauchyMoments.integrable_generalizedCauchyFinite_pair
#print axioms CauchyMoments.integral_generalizedCauchyFinite_pair
#print axioms CauchyMoments.integrable_generalizedCauchyEigenvalueDensity
#print axioms CauchyMoments.integral_generalizedCauchyEigenvalueDensity
#print axioms CauchyMoments.integrable_statistic_generalizedCauchyEigenvalueDensity
#print axioms CauchyMoments.integral_statistic_generalizedCauchyEigenvalueDensity
#print axioms CauchyMoments.integral_statistic_generalizedCauchyEigenvalueDensity_of_bounded
#print axioms CauchyMoments.generalizedCauchyEigenvalueMeasure
#print axioms CauchyMoments.generalizedCauchyEigenvalueMeasure_isProbabilityMeasure
#print axioms CauchyMoments.generalizedCauchyEigenvalueDensity_eq_positive
#print axioms CauchyMoments.RationalPolynomialOnPositive.derivative
#print axioms CauchyMoments.rationalPolynomialOnPositive_generalizedCauchyScaledKernel_ode
#print axioms CauchyMoments.generalizedCauchyKernelPolynomial_ode
#print axioms CauchyMoments.cauchyMonomial_integral_recurrence
#print axioms CauchyMoments.generalizedCauchyReferenceNorm
#print axioms CauchyMoments.generalizedCauchyReferenceNorm_pos
#print axioms CauchyMoments.integral_cauchyWeight_eq_referenceNorm
#print axioms CauchyMoments.rationalOnPositive_generalizedCauchyMonomialRatio
#print axioms CauchyMoments.rationalPolynomialOnPositive_generalizedCauchyFinitePolynomial
#print axioms CauchyMoments.rationalOnPositive_generalizedCauchyNormRatio_inv
#print axioms CauchyMoments.rationalOnPositive_generalizedCauchyNormRatio
#print axioms CauchyMoments.generalizedCauchyScaledKernel
#print axioms CauchyMoments.generalizedCauchyScaledKernel_eq_sum
#print axioms CauchyMoments.rationalPolynomialOnPositive_generalizedCauchyScaledKernel
#print axioms CauchyMoments.continuousHahn
#print axioms CauchyMoments.ofReal_ascPochhammer_eval
#print axioms CauchyMoments.hahnCoefficient_complex_formula
#print axioms CauchyMoments.hahnScale_complex_formula
#print axioms CauchyMoments.continuousHahn_finite_formula
#print axioms CauchyMoments.hahnCoefficient_eq_zero_of_lt
#print axioms CauchyMoments.risingBasis_map_comp
#print axioms CauchyMoments.continuousHahn_eq_realHahn_comp
#print axioms CauchyMoments.continuousHahn_moment_variable
#print axioms CauchyMoments.continuousHahn_eval_I
#print axioms CauchyMoments.continuousHahn_ne_zero
#print axioms CauchyMoments.natDegree_continuousHahn
#print axioms CauchyMoments.continuousHahn_parity
#print axioms CauchyMoments.risingBasis
#print axioms CauchyMoments.hahnCoefficient
#print axioms CauchyMoments.hahnSeries
#print axioms CauchyMoments.hahnScale
#print axioms CauchyMoments.realHahnPolynomial
#print axioms CauchyMoments.hahnCoefficient_denominator_pos
#print axioms CauchyMoments.hahnCoefficient_denominator_ne_zero
#print axioms CauchyMoments.hahnScale_pos
#print axioms CauchyMoments.monic_risingBasis
#print axioms CauchyMoments.natDegree_risingBasis
#print axioms CauchyMoments.hahnCoefficient_zero
#print axioms CauchyMoments.risingBasis_eval_neg_two
#print axioms CauchyMoments.hahnSeries_eval_neg_two
#print axioms CauchyMoments.hahnSeries_ne_zero
#print axioms CauchyMoments.ascPochhammer_eval_neg_nat_self
#print axioms CauchyMoments.hahnCoefficient_self_ne_zero
#print axioms CauchyMoments.natDegree_hahnSeries_le
#print axioms CauchyMoments.coeff_hahnSeries_top
#print axioms CauchyMoments.natDegree_hahnSeries
#print axioms CauchyMoments.leadingCoeff_hahnSeries
#print axioms CauchyMoments.realHahnPolynomial_eval_neg_two
#print axioms CauchyMoments.realHahnPolynomial_ne_zero
#print axioms CauchyMoments.natDegree_realHahnPolynomial
#print axioms CauchyMoments.leadingCoeff_realHahnPolynomial
#print axioms CauchyMoments.eq_C_eval_neg_two_mul_hahnSeries
#print axioms CauchyMoments.eq_C_eval_neg_two_div_scale_mul_realHahnPolynomial
#print axioms CauchyMoments.eq_realHahnPolynomial_of_recurrence_of_eval_neg_two
#print axioms CauchyMoments.existsUnique_hahnSeries_normalized_at_neg_two
#print axioms CauchyMoments.existsUnique_realHahnPolynomial_normalized_at_neg_two
#print axioms CauchyMoments.eq_C_eval_zero_mul_hahnSeries
#print axioms CauchyMoments.eq_C_eval_zero_div_mul_realHahnPolynomial
#print axioms CauchyMoments.eq_realHahnPolynomial_of_recurrence_of_eval_zero
#print axioms CauchyMoments.existsUnique_realHahnPolynomial_normalized_at_zero
#print axioms CauchyMoments.eq_C_eval_zero_div_mul_realHahnPolynomial_of_recurrence_on_Ioo
#print axioms CauchyMoments.differenceOperator_risingBasis_succ
#print axioms CauchyMoments.hahnCoefficient_step
#print axioms CauchyMoments.differenceOperator_hahnSeries
#print axioms CauchyMoments.differenceOperator_realHahnPolynomial
#print axioms CauchyMoments.realHahnPolynomial_recurrence
#print axioms CauchyMoments.differenceOperator_reflection
#print axioms CauchyMoments.hahnSeries_reflection
#print axioms CauchyMoments.hahnSeries_eval_zero
#print axioms CauchyMoments.realHahnPolynomial_reflection
#print axioms CauchyMoments.realHahnPolynomial_eval_zero
#print axioms CauchyMoments.realHahnPolynomial_eval_zero_ne_zero
#print axioms CauchyMoments.realHahnPolynomial_eval_reflection
#print axioms CauchyMoments.realHahnPolynomial_complex_root_balance
#print axioms CauchyMoments.realHahnPolynomial_complex_root_re
#print axioms CauchyMoments.continuousHahn_root_im_eq_zero
#print axioms CauchyMoments.continuousHahn_mem_roots_isReal
#print axioms CauchyMoments.hermitianAbsolutePowerTrace
#print axioms CauchyMoments.hermitianAbsolutePowerTrace_eq_complex
#print axioms CauchyMoments.continuous_hermitianAbsolutePowerTrace
#print axioms CauchyMoments.hermitianAbsolutePowerTrace_diagonal
#print axioms CauchyMoments.hermitianClassFunction_absolutePowerTrace
#print axioms CauchyMoments.integrable_hermitianAbsolutePowerTrace
#print axioms CauchyMoments.hermitianAbsoluteMoment
#print axioms CauchyMoments.hermitianAbsoluteMoment_eq_density
#print axioms CauchyMoments.hermitianAbsoluteMoment_eq_twice
#print axioms CauchyMoments.scaledCauchyMoment_eq_matrixMoment
#print axioms CauchyMoments.hermitianBorderMatrix
#print axioms CauchyMoments.hermitianBorderMatrix_isHermitian
#print axioms CauchyMoments.hermitianBorder
#print axioms CauchyMoments.hermitianBorder_zero_zero
#print axioms CauchyMoments.hermitianBorder_zero_succ
#print axioms CauchyMoments.hermitianBorder_succ_zero
#print axioms CauchyMoments.hermitianBorder_succ_succ
#print axioms CauchyMoments.hermitianTail
#print axioms CauchyMoments.hermitianBorderCoordinates
#print axioms CauchyMoments.hermitianBorder_coordinates_inverse
#print axioms CauchyMoments.hermitianBorderCoordinates_inverse
#print axioms CauchyMoments.hermitianBorderEquiv
#print axioms CauchyMoments.hermitianBorderMeasurableEquiv
#print axioms CauchyMoments.hermitianBorderMeasurableEquiv_apply
#print axioms CauchyMoments.hermitianBorderMeasurableEquiv_symm_apply
#print axioms CauchyMoments.hermitianUpperBorderEquiv
#print axioms CauchyMoments.hermitianUpperCoordinateBorderEquiv
#print axioms CauchyMoments.hermitianUpperCoordinateBorderEquiv_measurePreserving
#print axioms CauchyMoments.complexConjugatePairEquiv
#print axioms CauchyMoments.complexConjugatePairEquiv_apply
#print axioms CauchyMoments.complexConjugatePairEquiv_measurePreserving
#print axioms CauchyMoments.complexConjugatePairPiEquiv
#print axioms CauchyMoments.complexConjugatePairPiEquiv_measurePreserving
#print axioms CauchyMoments.hermitianUpperComplexBorderEquiv
#print axioms CauchyMoments.hermitianUpperComplexBorderEquiv_measurePreserving
#print axioms CauchyMoments.hermitianBorderEntryCoordinateMap
#print axioms CauchyMoments.hermitianBorderEntryCoordinateMap_measurePreserving
#print axioms CauchyMoments.hermitianBorderEntryCoordinateMap_toCoordinates
#print axioms CauchyMoments.hermitianBorderMeasurableEquiv_measurePreserving
#print axioms CauchyMoments.map_hermitianEntryMeasure_border
#print axioms CauchyMoments.hermitianEntryMeasure_eq_map_border
#print axioms CauchyMoments.lintegral_hermitianEntryMeasure_border
#print axioms CauchyMoments.lintegral_hermitianEntryMeasure_border_fubini
#print axioms CauchyMoments.integrable_hermitianEntryMeasure_border_iff
#print axioms CauchyMoments.integral_hermitianEntryMeasure_border
#print axioms CauchyMoments.integral_hermitianEntryMeasure_border_fubini
#print axioms CauchyMoments.complexBorderPhase
#print axioms CauchyMoments.complexBorderPhase_norm
#print axioms CauchyMoments.complexBorderPhase_star_mul
#print axioms CauchyMoments.complexBorderPhase_mul_norm
#print axioms CauchyMoments.complexBorderPhaseUnitary
#print axioms CauchyMoments.complexBorderPhaseUnitary_mulVec
#print axioms CauchyMoments.complexBorderPhaseUnitary_conjugate_diagonal
#print axioms CauchyMoments.HermitianClassFunction.border_eq_norm
#print axioms CauchyMoments.hermitianRadialBorder
#print axioms CauchyMoments.continuous_hermitianRadialBorder
#print axioms CauchyMoments.measurable_hermitianRadialBorder
#print axioms CauchyMoments.HermitianClassFunction.border_eq_squaredRadii
#print axioms CauchyMoments.hermitianBorderIntegral_diagonal_eq_radial
#print axioms CauchyMoments.HermitianClassFunction.radialBorder_secularForward_eq_diagonal
#print axioms CauchyMoments.hermitianBorderIntegral_diagonal_eq_spectral
#print axioms CauchyMoments.weighted_hermitianBorderIntegral_diagonal_eq_spectral
#print axioms CauchyMoments.unitary_similarity_of_isHermitian_charpoly_eq
#print axioms CauchyMoments.unitary_similarity_diagonal_of_isHermitian_charpoly
#print axioms CauchyMoments.hermitianArrowPolynomial
#print axioms CauchyMoments.charpoly_hermitianBorder_diagonal_complex
#print axioms CauchyMoments.charpoly_hermitianBorder_diagonal
#print axioms CauchyMoments.unitary_similarity_hermitianBorder_diagonal
#print axioms CauchyMoments.continuous_hermitianDeterminantWeight
#print axioms CauchyMoments.one_le_det_one_add_sq_re
#print axioms CauchyMoments.lintegral_hermitianDeterminantWeight
#print axioms CauchyMoments.continuousAt_printedCauchyMatrixNormalizer_zero
#print axioms CauchyMoments.printedCauchyMatrixNormalizer_zero_pos
#print axioms CauchyMoments.lintegral_hermitianDeterminantWeight_zero
#print axioms CauchyMoments.hermitianCauchyBaseDensity
#print axioms CauchyMoments.hermitianCauchyBaseDensity_pos
#print axioms CauchyMoments.continuous_hermitianCauchyBaseDensity
#print axioms CauchyMoments.lintegral_hermitianCauchyBaseDensity
#print axioms CauchyMoments.hermitianCauchyBaseMeasure
#print axioms CauchyMoments.hermitianCauchyBaseMeasure_isProbabilityMeasure
#print axioms CauchyMoments.hermitianCauchyDensity
#print axioms CauchyMoments.hermitianCauchyDensity_eq_matrixPower
#print axioms CauchyMoments.hermitianCauchyDensity_pos
#print axioms CauchyMoments.hermitianCauchyDensity_spectral
#print axioms CauchyMoments.continuous_hermitianCauchyDensity
#print axioms CauchyMoments.hermitianCauchyMeasure
#print axioms CauchyMoments.integral_hermitianCauchyMeasure
#print axioms CauchyMoments.cauchyEigenvalueMeasure
#print axioms CauchyMoments.cauchyEigenvalueMeasure_isProbabilityMeasure
#print axioms CauchyMoments.cauchyWeylAngularConstant_one
#print axioms CauchyMoments.hermitianCauchyDensity_diagonal_one
#print axioms CauchyMoments.continuous_cauchyEigenvalueDensity
#print axioms CauchyMoments.integral_cauchyEigenvalueMeasure
#print axioms CauchyMoments.integrable_cauchyEigenvalueMeasure_iff
#print axioms CauchyMoments.hermitianOneEigenvalueEquiv
#print axioms CauchyMoments.hermitianOneEigenvalueEquiv_apply
#print axioms CauchyMoments.map_hermitianEntryMeasure_one_eigenvalues
#print axioms CauchyMoments.map_hermitianCauchyMeasure_one_eigenvalues
#print axioms CauchyMoments.map_hermitianCauchyMeasure_one_spectrum
#print axioms CauchyMoments.hermitianCauchyMeasure_one_isProbabilityMeasure
#print axioms CauchyMoments.integral_hermitianCauchyMeasure_one
#print axioms CauchyMoments.integrable_hermitianCauchyMeasure_one_iff
#print axioms CauchyMoments.integral_hermitianMomentObservable_one_eq_eigenvalueMoment
#print axioms CauchyMoments.integrable_hermitianMomentObservable_one
#print axioms CauchyMoments.det_unitary_conjugation
#print axioms CauchyMoments.hermitianCauchyDensity_conjugate
#print axioms CauchyMoments.hermitianClassFunction_cauchyDensity
#print axioms CauchyMoments.hermitianDiagonal_eigenvalues_multiset
#print axioms CauchyMoments.trace_hermitianComplexCFC_diagonal
#print axioms CauchyMoments.trace_hermitianMomentObservable_diagonal
#print axioms CauchyMoments.hermitianCauchyDensity_diagonal
#print axioms CauchyMoments.HermitianClassFunction.eq_of_charpoly_eq
#print axioms CauchyMoments.HermitianClassFunction.diagonal_permutation
#print axioms CauchyMoments.continuous_hermitianDiagonal
#print axioms CauchyMoments.measurable_hermitianDiagonal
#print axioms CauchyMoments.hermitianComplexCFC_mul
#print axioms CauchyMoments.hermitianComplexCFC_add
#print axioms CauchyMoments.hermitianComplexCFC_sub
#print axioms CauchyMoments.hermitianComplexCFC_const
#print axioms CauchyMoments.hermitianComplexCFC_smul
#print axioms CauchyMoments.hermitianComplexCFC_id
#print axioms CauchyMoments.hermitianComplexCFC_star
#print axioms CauchyMoments.hermitianComplexCFC_inv
#print axioms CauchyMoments.hermitianComplexCFC_unitary
#print axioms CauchyMoments.det_hermitianComplexCFC
#print axioms CauchyMoments.isUnit_hermitianComplexCFC
#print axioms CauchyMoments.hermitianConjugate
#print axioms CauchyMoments.hermitianConjugate_coe
#print axioms CauchyMoments.continuous_hermitianConjugate
#print axioms CauchyMoments.measurable_hermitianConjugate
#print axioms CauchyMoments.charpoly_hermitianConjugate
#print axioms CauchyMoments.HermitianClassFunction
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix_zero_zero
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix_zero_succ
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix_succ_zero
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix_succ_succ
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix_mul
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix_star
#print axioms CauchyMoments.hermitianBorderUnitaryMatrix_one
#print axioms CauchyMoments.hermitianBorderUnitary
#print axioms CauchyMoments.hermitianBorderUnitary_coe
#print axioms CauchyMoments.hermitianBorder_conjugate
#print axioms CauchyMoments.hermitianBorderIntegral
#print axioms CauchyMoments.hermitianBorderIntegral_conjugate
#print axioms CauchyMoments.HermitianClassFunction.hermitianBorderIntegral
#print axioms CauchyMoments.measurable_hermitianBorderIntegral
#print axioms CauchyMoments.HermitianMatrix
#print axioms CauchyMoments.HermitianUpperIndex
#print axioms CauchyMoments.HermitianCoordinates
#print axioms CauchyMoments.HermitianMatrix.isHermitian
#print axioms CauchyMoments.HermitianMatrix.diagonal_real
#print axioms CauchyMoments.hermitianToCoordinates
#print axioms CauchyMoments.hermitianCoordinateMatrix
#print axioms CauchyMoments.hermitianCoordinateMatrix_isHermitian
#print axioms CauchyMoments.hermitianFromCoordinates
#print axioms CauchyMoments.hermitianFromCoordinates_diagonal
#print axioms CauchyMoments.hermitianFromCoordinates_upper
#print axioms CauchyMoments.hermitianFromCoordinates_lower
#print axioms CauchyMoments.hermitianFromCoordinates_toCoordinates
#print axioms CauchyMoments.hermitianToCoordinates_fromCoordinates
#print axioms CauchyMoments.hermitianCoordinateEquiv
#print axioms CauchyMoments.hermitianMatrix_continuousSMul
#print axioms CauchyMoments.hermitianMatrix_finiteDimensional
#print axioms CauchyMoments.hermitianCoordinateContinuousEquiv
#print axioms CauchyMoments.hermitianCoordinateMeasurableEquiv
#print axioms CauchyMoments.hermitianCoordinateMeasurableEquiv_apply
#print axioms CauchyMoments.hermitianCoordinateMeasurableEquiv_symm_apply
#print axioms CauchyMoments.hermitianEntryMeasure
#print axioms CauchyMoments.hermitianEntryMeasure_sigmaFinite
#print axioms CauchyMoments.integrable_hermitianEntryMeasure_iff
#print axioms CauchyMoments.map_hermitianEntryMeasure_coordinates
#print axioms CauchyMoments.integral_hermitianEntryMeasure
#print axioms CauchyMoments.hermitianDiagonal
#print axioms CauchyMoments.hermitianUpperIndex_one_isEmpty
#print axioms CauchyMoments.hermitianOneRealEquiv
#print axioms CauchyMoments.hermitianOneRealMeasurableEquiv
#print axioms CauchyMoments.hermitianOneRealMeasurableEquiv_apply
#print axioms CauchyMoments.hermitianOneRealMeasurableEquiv_symm_apply
#print axioms CauchyMoments.map_hermitianEntryMeasure_one_real
#print axioms CauchyMoments.hermitianEntryMeasure_one_eq_map_real
#print axioms CauchyMoments.integral_hermitianEntryMeasure_one
#print axioms CauchyMoments.integrable_hermitianEntryMeasure_one_iff
#print axioms CauchyMoments.hermitianClassFunction_trace_hermitianMomentObservable
#print axioms CauchyMoments.integrable_hermitianMomentObservable
#print axioms CauchyMoments.hermitianCauchyMoment
#print axioms CauchyMoments.hermitianCauchyMoment_eq_eigenvalueMoment
#print axioms CauchyMoments.hermitianCauchyMoment_eq_continuousHahn_all_s
#print axioms CauchyMoments.integral_hermitianMomentObservable_eq_continuousHahn_all_s
#print axioms CauchyMoments.hermitianConjugationLinearEquiv
#print axioms CauchyMoments.hermitianConjugationContinuousEquiv
#print axioms CauchyMoments.hermitianMatrix_locallyCompactSpace
#print axioms CauchyMoments.hermitianMatrix_secondCountableTopology
#print axioms CauchyMoments.hermitianCoordinates_isAddHaarMeasure
#print axioms CauchyMoments.hermitianEntryMeasure_isAddHaarMeasure
#print axioms CauchyMoments.map_hermitianEntryMeasure_conjugate
#print axioms CauchyMoments.measurePreserving_hermitianConjugate
#print axioms CauchyMoments.map_hermitianEntryMeasure_withDensity_conjugate
#print axioms CauchyMoments.det_one_add_sq_hermitianConjugate
#print axioms CauchyMoments.hermitianCauchyBaseDensity_conjugate
#print axioms CauchyMoments.map_hermitianCauchyBaseMeasure_conjugate
#print axioms CauchyMoments.map_hermitianCauchyMeasure_conjugate
#print axioms CauchyMoments.continuous_trace_hermitianComplexCFC
#print axioms CauchyMoments.measurable_trace_hermitianComplexCFC_of_tendsto
#print axioms CauchyMoments.hermitianAbsolutePowerApprox
#print axioms CauchyMoments.continuous_hermitianAbsolutePowerApprox
#print axioms CauchyMoments.tendsto_hermitianAbsolutePowerApprox
#print axioms CauchyMoments.measurable_trace_hermitianMomentObservable
#print axioms CauchyMoments.trace_hermitianComplexCFC_eq_of_charpoly_eq
#print axioms CauchyMoments.trace_hermitianMomentObservable_eq_of_charpoly_eq
#print axioms CauchyMoments.hermitianAbsolutePowerTrace_eq_spectral
#print axioms CauchyMoments.hermitianAbsolutePowerTrace_zero
#print axioms CauchyMoments.hermitianAbsoluteMoment_zero
#print axioms CauchyMoments.integrable_hermitianAbsolutePowerTrace_nonneg
#print axioms CauchyMoments.trace_hermitianMomentObservable_ofReal
#print axioms CauchyMoments.hermitianCauchyMoment_ofReal_eq_absoluteMoments
#print axioms CauchyMoments.hermitianSpectralCoefficients
#print axioms CauchyMoments.eigenvalueSpectralCoefficients
#print axioms CauchyMoments.continuous_matrix_charpoly_coeff
#print axioms CauchyMoments.continuous_hermitianSpectralCoefficients
#print axioms CauchyMoments.measurable_hermitianSpectralCoefficients
#print axioms CauchyMoments.hermitianSpectralCoefficients_classFunction
#print axioms CauchyMoments.hermitianSpectralCoefficients_eq_iff_charpoly_eq
#print axioms CauchyMoments.hermitianSpectralCoefficients_eq_iff_unitary_conjugate
#print axioms CauchyMoments.hermitianSpectralCoefficients_diagonal
#print axioms CauchyMoments.measurable_eigenvalueSpectralCoefficients
#print axioms CauchyMoments.map_hermitianCauchyMeasure_spectralCoefficients
#print axioms CauchyMoments.det_real_cfc_of_isHermitian
#print axioms CauchyMoments.det_one_add_sq_of_isHermitian
#print axioms CauchyMoments.det_one_add_sq_re_pos
#print axioms CauchyMoments.det_one_add_sq_im_eq_zero
#print axioms CauchyMoments.hermitianDeterminantWeight
#print axioms CauchyMoments.hermitianDeterminantWeight_eq_prod
#print axioms CauchyMoments.hermitianDeterminantWeight_pos
#print axioms CauchyMoments.hermitianCauchyPower_eq_cfc
#print axioms CauchyMoments.det_cauchy_matrixPower_of_isHermitian
#print axioms CauchyMoments.trace_real_cfc_of_isHermitian
#print axioms CauchyMoments.hermitianComplexCFC
#print axioms CauchyMoments.trace_hermitianComplexCFC
#print axioms CauchyMoments.hermitianComplexCFC_spectral
#print axioms CauchyMoments.hermitianComplexCFC_ofReal
#print axioms CauchyMoments.hermitianMomentObservable
#print axioms CauchyMoments.trace_hermitianMomentObservable
#print axioms CauchyMoments.trace_hermitianMomentObservable_eq_weighted_sum
#print axioms CauchyMoments.cauchyWeylAngular_mul_diagonal_density
#print axioms CauchyMoments.lintegral_hermitianCauchyMeasure_eq_eigenvalue
#print axioms CauchyMoments.map_hermitianCauchyMeasure_classStatistic
#print axioms CauchyMoments.hermitianCauchyMeasure_mass
#print axioms CauchyMoments.hermitianCauchyMeasure_isProbabilityMeasure
#print axioms CauchyMoments.integrable_hermitianCauchyMeasure_class_iff
#print axioms CauchyMoments.integral_hermitianCauchyMeasure_class
#print axioms CauchyMoments.det_adjacent_power_differences
#print axioms CauchyMoments.integral_determinant_independent_rows
#print axioms CauchyMoments.integrable_determinant_independent_rows
#print axioms CauchyMoments.interlacingBox
#print axioms CauchyMoments.mem_interlacingBox
#print axioms CauchyMoments.measurableSet_interlacingBox
#print axioms CauchyMoments.det_integrated_adjacent_powers
#print axioms CauchyMoments.integrableOn_interlacingBox_vandermonde
#print axioms CauchyMoments.integral_interlacingBox_vandermonde
#print axioms CauchyMoments.strictMono_of_mem_interlacingBox
#print axioms CauchyMoments.eigenvalueVandermonde_pos_of_strictMono
#print axioms CauchyMoments.integral_interlacingBox_abs_vandermonde
#print axioms CauchyMoments.differenceOperator_eq_zero_of_recurrence_on_infinite_set
#print axioms CauchyMoments.differenceOperator_eq_zero_of_recurrence_on_Ioo
#print axioms CauchyMoments.differenceOperator_eq_zero_of_recurrence_eqOn_Ioo
#print axioms CauchyMoments.exists_eq_smul_of_recurrence_on_Ioo
#print axioms CauchyMoments.exists_eqOn_smul_of_recurrence_eqOn_Ioo
#print axioms CauchyMoments.integrableOn_laplaceGamma
#print axioms CauchyMoments.integral_laplaceGamma
#print axioms CauchyMoments.inverseGamma_substitution_integrand
#print axioms CauchyMoments.integrableOn_inverseGamma
#print axioms CauchyMoments.integral_inverseGamma
#print axioms CauchyMoments.scaledPseudoJacobiRatio
#print axioms CauchyMoments.jacobiBesselProfile
#print axioms CauchyMoments.scaledPseudoJacobiRatio_eq_reverse
#print axioms CauchyMoments.jacobiBesselProfile_eq_limit
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_scaledPseudoJacobiRatio
#print axioms CauchyMoments.deriv_scaledPseudoJacobiRatio
#print axioms CauchyMoments.deriv_jacobiBesselProfile
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_deriv_scaledPseudoJacobiRatio
#print axioms CauchyMoments.tendstoUniformlyOn_scaledPseudoJacobiRatio
#print axioms CauchyMoments.tendstoUniformlyOn_deriv_scaledPseudoJacobiRatio
#print axioms CauchyMoments.jacobiBesselSeriesError
#print axioms CauchyMoments.jacobiFallingRatio_sub_one_abs_le
#print axioms CauchyMoments.summable_jacobiBesselSeriesError
#print axioms CauchyMoments.tendsto_jacobiBesselSeriesError
#print axioms CauchyMoments.scaledJacobiReverse_error_le
#print axioms CauchyMoments.jacobiBesselCoefficient
#print axioms CauchyMoments.jacobiBesselLimit
#print axioms CauchyMoments.jacobiBesselCoefficient_eq_gamma
#print axioms CauchyMoments.summable_jacobiBesselCoefficient
#print axioms CauchyMoments.jacobiBesselLimit_eq_tsum
#print axioms CauchyMoments.jacobiBesselLimit_ofReal
#print axioms CauchyMoments.tendstoUniformlyOn_scaledJacobiReverse_disk
#print axioms CauchyMoments.tendstoUniformlyOn_scaledJacobiReverse
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_scaledJacobiReverse
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_deriv_scaledJacobiReverse
#print axioms CauchyMoments.tendstoUniformlyOn_deriv_scaledJacobiReverse
#print axioms CauchyMoments.jacobiFallingRatio
#print axioms CauchyMoments.jacobiFallingRatio_nonneg
#print axioms CauchyMoments.jacobiFallingRatio_le_one
#print axioms CauchyMoments.tendsto_jacobiFallingRatio
#print axioms CauchyMoments.jacobiFallingRatio_eq_zero
#print axioms CauchyMoments.jacobiReverseBound
#print axioms CauchyMoments.jacobiReverseBound_nonneg
#print axioms CauchyMoments.norm_scaledJacobiReverse_le
#print axioms CauchyMoments.norm_deriv_scaledJacobiReverse_le
#print axioms CauchyMoments.abs_scaledPseudoJacobiRatio_le
#print axioms CauchyMoments.abs_mul_deriv_scaledPseudoJacobiRatio_le
#print axioms CauchyMoments.scaledJacobiReverse
#print axioms CauchyMoments.scaledJacobiReverse_eval
#print axioms CauchyMoments.scaledJacobiReverse_eval_eq_tsum
#print axioms CauchyMoments.pseudoJacobiCoefficient_eq_reverse
#print axioms CauchyMoments.scaledJacobiReverse_eq_pseudoJacobi
#print axioms CauchyMoments.gammaMomentBasis
#print axioms CauchyMoments.betaMomentPolynomial
#print axioms CauchyMoments.betaMomentPolynomial_denominator_ne_zero
#print axioms CauchyMoments.betaMomentPolynomial_zero
#print axioms CauchyMoments.gammaMomentBasis_zero_zero
#print axioms CauchyMoments.betaMomentPolynomial_zero_size
#print axioms CauchyMoments.gammaMomentBasis_eval
#print axioms CauchyMoments.natDegree_gammaMomentBasis_le
#print axioms CauchyMoments.natDegree_betaMomentPolynomial_le
#print axioms CauchyMoments.Gamma_add_nat_of_re_pos
#print axioms CauchyMoments.gammaMomentBasis_eval_eq_gamma_ratio
#print axioms CauchyMoments.hahnScale_eq_nat_mul_ascPochhammer
#print axioms CauchyMoments.Real_Gamma_add_nat_of_pos
#print axioms CauchyMoments.moment_hahn_prefactor_eq
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_eval_zero_div_hahnScale
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_eq_continuousHahn
#print axioms CauchyMoments.normalized_cauchyEigenvalueMoment_eq_continuousHahn
#print axioms CauchyMoments.cauchyEigenvalueMoment_eq_continuousHahn
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_one_relation
#print axioms CauchyMoments.pseudoJacobiRealKernelMomentIntegral_one
#print axioms CauchyMoments.cauchyEigenvalueMoment_one
#print axioms CauchyMoments.cauchyPolynomialIntegral_pseudoJacobiMomentPolynomial_zero
#print axioms CauchyMoments.integral_one_add_sq_pseudoJacobiKernelDensity
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_eval_zero
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_eval_zero_ne_zero
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_ne_zero
#print axioms CauchyMoments.pseudoJacobiProductMellin_recurrence
#print axioms CauchyMoments.pseudoJacobiRealKernelMomentIntegral_recurrence
#print axioms CauchyMoments.cauchyEigenvalueMoment_recurrence
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_root_re
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial_ne_zero_of_pos
#print axioms CauchyMoments.normalized_hermitianCauchyMoment
#print axioms CauchyMoments.exists_entire_normalized_hermitianCauchyMoment
#print axioms CauchyMoments.hermitianCauchyMoment_ne_zero
#print axioms CauchyMoments.realMomentGammaFactor_shift_up
#print axioms CauchyMoments.realMomentGammaFactor_shift_down
#print axioms CauchyMoments.normalizedMoment_recurrence_of_rawMoment_recurrence
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_ne_zero
#print axioms CauchyMoments.pseudoJacobiRealKernelMomentIntegral_normalized_recurrence
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_recurrence
#print axioms CauchyMoments.differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero
#print axioms CauchyMoments.natDegree_pseudoJacobiRealMomentPolynomial
#print axioms CauchyMoments.natDegree_pseudoJacobiWholeLineMomentPolynomial
#print axioms CauchyMoments.cauchyEigenvalueMoment_eq33
#print axioms CauchyMoments.evaluationDeterminant
#print axioms CauchyMoments.integrable_det_square_weight
#print axioms CauchyMoments.integral_det_square_weight
#print axioms CauchyMoments.integrable_statistic_det_square_weight
#print axioms CauchyMoments.integral_statistic_det_square_weight
#print axioms CauchyMoments.phaseMobius
#print axioms CauchyMoments.phaseMobius_inverse_denominator
#print axioms CauchyMoments.phaseMobius_left_inv
#print axioms CauchyMoments.hasDerivAt_phaseMobius
#print axioms CauchyMoments.phaseMobius_injOn
#print axioms CauchyMoments.phaseMobius_image_domain
#print axioms CauchyMoments.ae_phaseMobius_denominator_ne_zero
#print axioms CauchyMoments.lintegral_phaseMobius
#print axioms CauchyMoments.norm_sub_real_le_norm_add_real
#print axioms CauchyMoments.norm_sub_real_lt_norm_add_real
#print axioms CauchyMoments.norm_eval_sub_one_le_norm_eval_add_one
#print axioms CauchyMoments.root_re_le_neg_one_of_shift_balance
#print axioms CauchyMoments.natDegree_differenceOperator_X_pow_le
#print axioms CauchyMoments.coeff_differenceOperator_X_pow_self
#print axioms CauchyMoments.differenceOperator_sum
#print axioms CauchyMoments.differenceOperator_as_sum
#print axioms CauchyMoments.natDegree_differenceOperator_le
#print axioms CauchyMoments.coeff_differenceOperator_natDegree
#print axioms CauchyMoments.natDegree_eq_of_differenceOperator_eq_zero
#print axioms CauchyMoments.eq_of_differenceOperator_eq_zero_of_leadingCoeff_eq
#print axioms CauchyMoments.differenceOperator_smul
#print axioms CauchyMoments.exists_eq_smul_of_differenceOperator_eq_zero
#print axioms CauchyMoments.PositiveParameter
#print axioms CauchyMoments.RationalOnPositive
#print axioms CauchyMoments.RationalOnPositive.const
#print axioms CauchyMoments.RationalOnPositive.parameter
#print axioms CauchyMoments.RationalOnPositive.add
#print axioms CauchyMoments.RationalOnPositive.neg
#print axioms CauchyMoments.RationalOnPositive.sub
#print axioms CauchyMoments.RationalOnPositive.mul
#print axioms CauchyMoments.RationalOnPositive.inv
#print axioms CauchyMoments.RationalOnPositive.div
#print axioms CauchyMoments.RationalOnPositive.pow
#print axioms CauchyMoments.RationalOnPositive.const_mul
#print axioms CauchyMoments.RationalOnPositive.mul_const
#print axioms CauchyMoments.RationalOnPositive.finset_sum
#print axioms CauchyMoments.RationalOnPositive.finset_prod
#print axioms CauchyMoments.RationalOnPositive.polynomial_eval
#print axioms CauchyMoments.RationalOnPositive.polynomial_eval_affine
#print axioms CauchyMoments.RationalOnPositive.eq_of_eq_on_gt_three
#print axioms CauchyMoments.RationalOnPositive.eq_of_eq_above_three
#print axioms CauchyMoments.RationalOnPositive.eq_zero_of_eq_zero_on_gt_three
#print axioms CauchyMoments.RationalPolynomialOnPositive
#print axioms CauchyMoments.RationalPolynomialOnPositive.const
#print axioms CauchyMoments.RationalPolynomialOnPositive.C
#print axioms CauchyMoments.RationalPolynomialOnPositive.X
#print axioms CauchyMoments.RationalPolynomialOnPositive.add
#print axioms CauchyMoments.RationalPolynomialOnPositive.neg
#print axioms CauchyMoments.RationalPolynomialOnPositive.sub
#print axioms CauchyMoments.RationalPolynomialOnPositive.mul
#print axioms CauchyMoments.RationalPolynomialOnPositive.pow
#print axioms CauchyMoments.RationalPolynomialOnPositive.C_mul
#print axioms CauchyMoments.RationalPolynomialOnPositive.mul_C
#print axioms CauchyMoments.RationalPolynomialOnPositive.smul
#print axioms CauchyMoments.RationalPolynomialOnPositive.finset_sum
#print axioms CauchyMoments.RationalPolynomialOnPositive.finset_prod
#print axioms CauchyMoments.RationalPolynomialOnPositive.contract
#print axioms CauchyMoments.RationalPolynomialOnPositive.comp_left
#print axioms CauchyMoments.RationalPolynomialOnPositive.eq_of_eq_on_gt_three
#print axioms CauchyMoments.RationalPolynomialOnPositive.eq_of_eq_above_three
#print axioms CauchyMoments.contDiff_generalizedCauchyOnePointDensity
#print axioms CauchyMoments.generalizedCauchyOnePointDensity_ode
#print axioms CauchyMoments.proposition5_1
#print axioms CauchyMoments.pseudoJacobiKernelDensity_ode
#print axioms CauchyMoments.proposition6_3_46
#print axioms CauchyMoments.proposition6_3_47
#print axioms CauchyMoments.proposition6_3
#print axioms CauchyMoments.integral_limitingBesselMoment_eq_gamma
#print axioms CauchyMoments.integral_limitingBesselMoment_eq_value
#print axioms CauchyMoments.pseudoJacobiFinite_admissible
#print axioms CauchyMoments.pseudoJacobiFinite_L2
#print axioms CauchyMoments.pseudoJacobiFinitePolynomial
#print axioms CauchyMoments.pseudoJacobiFiniteNorm
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial
#print axioms CauchyMoments.pseudoJacobiKernelDensity
#print axioms CauchyMoments.pseudoJacobiFiniteNorm_pos
#print axioms CauchyMoments.natDegree_pseudoJacobiFinitePolynomial
#print axioms CauchyMoments.monic_pseudoJacobiFinitePolynomial
#print axioms CauchyMoments.natDegree_pseudoJacobiKernelPolynomial_le
#print axioms CauchyMoments.coeff_pseudoJacobiKernelPolynomial_top
#print axioms CauchyMoments.natDegree_pseudoJacobiKernelPolynomial
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_parity
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_eval_nonneg
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_eval_pos
#print axioms CauchyMoments.pseudoJacobiKernelDensity_nonneg
#print axioms CauchyMoments.pseudoJacobiKernelDensity_pos
#print axioms CauchyMoments.integrable_pseudoJacobiKernelDensity
#print axioms CauchyMoments.integral_pseudoJacobiKernelDensity
#print axioms CauchyMoments.pseudoJacobiMomentPolynomial
#print axioms CauchyMoments.pseudoJacobiMomentPolynomial_parity
#print axioms CauchyMoments.natDegree_pseudoJacobiMomentPolynomial
#print axioms CauchyMoments.pseudoJacobiMomentPolynomial_eval_pos
#print axioms CauchyMoments.pseudoJacobiQuadraticMomentPolynomial
#print axioms CauchyMoments.pseudoJacobiQuadraticMomentPolynomial_comp
#print axioms CauchyMoments.natDegree_pseudoJacobiQuadraticMomentPolynomial
#print axioms CauchyMoments.pseudoJacobiQuadraticMomentPolynomial_eval_square_pos
#print axioms CauchyMoments.hasDerivAt_cauchyWeightedPolynomial
#print axioms CauchyMoments.diagonalWronskian_stein
#print axioms CauchyMoments.pseudoJacobiWronskian_stein
#print axioms CauchyMoments.hasDerivAt_pseudoJacobiWronskian
#print axioms CauchyMoments.hasDerivAt_pseudoJacobiKernelDensity
#print axioms CauchyMoments.diagonalWronskian
#print axioms CauchyMoments.diagonalWronskian_recurrence
#print axioms CauchyMoments.christoffelDarboux_diagonal_of_recurrence
#print axioms CauchyMoments.pseudoJacobiDiagonalKernel
#print axioms CauchyMoments.pseudoJacobiDiagonalKernel_succ
#print axioms CauchyMoments.pseudoJacobi_christoffelDarboux_diagonal
#print axioms CauchyMoments.pseudoJacobi_christoffelDarboux_diagonal_of_pos
#print axioms CauchyMoments.pseudoJacobiDiagonalKernel_eval
#print axioms CauchyMoments.pseudoJacobi_christoffelDarboux_diagonal_eval
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_eq_diagonalKernel
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_christoffelDarboux
#print axioms CauchyMoments.cauchyMellinIntegral
#print axioms CauchyMoments.integrableOn_cauchyRpow
#print axioms CauchyMoments.integral_cauchyRpow
#print axioms CauchyMoments.integrableOn_cauchyMellinPolynomial
#print axioms CauchyMoments.cauchyMellinIntegral_eq_sum
#print axioms CauchyMoments.cauchyMellinIntegral_C_mul
#print axioms CauchyMoments.cauchyMellinIntegral_add
#print axioms CauchyMoments.cauchyMellinIntegral_X_mul
#print axioms CauchyMoments.cauchyMellinSteinPolynomial
#print axioms CauchyMoments.integrableOn_cauchyMellinStein
#print axioms CauchyMoments.cauchyMellinIntegral_stein
#print axioms CauchyMoments.cauchyMellinIntegral_sub
#print axioms CauchyMoments.cauchyMellinIntegral_X_pow_mul
#print axioms CauchyMoments.cauchyMellinIntegral_sigma_derivative
#print axioms CauchyMoments.integrableOn_cauchyMellin_sigma_derivative
#print axioms CauchyMoments.cauchyMellinIntegral_pseudoJacobiShift
#print axioms CauchyMoments.cauchyMellinIntegral_weighted_derivative
#print axioms CauchyMoments.cauchyMellinIntegral_of_stein_eq
#print axioms CauchyMoments.pseudoJacobiWronskianMellin_identity
#print axioms CauchyMoments.pseudoJacobiWronskianMellin_eq
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_stein
#print axioms CauchyMoments.integrableOn_pseudoJacobiProductMellin
#print axioms CauchyMoments.halfLine_pseudoJacobiKernelMoment_eq_product
#print axioms CauchyMoments.integrable_real_pseudoJacobiKernelMoment
#print axioms CauchyMoments.real_pseudoJacobiKernelMoment_eq_twice
#print axioms CauchyMoments.pseudoJacobiKernelMoment_eq24
#print axioms CauchyMoments.natDegree_pseudoJacobiQuadraticMomentPolynomial_le
#print axioms CauchyMoments.pseudoJacobiQuadraticKernelPolynomial
#print axioms CauchyMoments.pseudoJacobiQuadraticKernelPolynomial_comp
#print axioms CauchyMoments.natDegree_pseudoJacobiQuadraticKernelPolynomial_le
#print axioms CauchyMoments.pseudoJacobiHalfLineMomentPolynomial
#print axioms CauchyMoments.natDegree_pseudoJacobiHalfLineMomentPolynomial_le
#print axioms CauchyMoments.integrableOn_pseudoJacobiKernelMoment
#print axioms CauchyMoments.normalized_halfLine_pseudoJacobiKernelMoment
#print axioms CauchyMoments.exists_polynomial_normalized_halfLine_pseudoJacobiKernelMoment
#print axioms CauchyMoments.pseudoJacobiKernelDensity_neg
#print axioms CauchyMoments.pseudoJacobiKernelMomentIntegrand
#print axioms CauchyMoments.pseudoJacobiKernelMomentIntegrand_neg
#print axioms CauchyMoments.integrable_pseudoJacobiKernelMoment
#print axioms CauchyMoments.integral_pseudoJacobiKernelMoment_eq_twice
#print axioms CauchyMoments.pseudoJacobiWholeLineMomentPolynomial
#print axioms CauchyMoments.natDegree_pseudoJacobiWholeLineMomentPolynomial_le
#print axioms CauchyMoments.normalized_pseudoJacobiKernelMoment
#print axioms CauchyMoments.exists_polynomial_normalized_pseudoJacobiKernelMoment
#print axioms CauchyMoments.pseudoJacobiNorm
#print axioms CauchyMoments.integrable_pseudoJacobiSquare
#print axioms CauchyMoments.pseudoJacobiNorm_pos
#print axioms CauchyMoments.pseudoJacobiNorm_ne_zero
#print axioms CauchyMoments.pseudoJacobiNorm_zero
#print axioms CauchyMoments.pseudoJacobiNorm_recurrence
#print axioms CauchyMoments.pseudoJacobiGammaNorm
#print axioms CauchyMoments.pseudoJacobiNorm_eq_gamma
#print axioms CauchyMoments.pseudoJacobiNorm_eq_gamma_expression
#print axioms CauchyMoments.pseudoJacobi_green_identity
#print axioms CauchyMoments.natDegree_polynomial_wronskian_le
#print axioms CauchyMoments.pseudoJacobi_eigenvalue_sub_ne_zero
#print axioms CauchyMoments.wronskian_degree_admissible
#print axioms CauchyMoments.pseudoJacobi_eigenvalue_sub_ne_zero_of_sum_lt
#print axioms CauchyMoments.wronskian_degree_admissible_of_sum_lt
#print axioms CauchyMoments.cauchyPolynomialIntegral_pseudoJacobi_mul_of_sum_lt
#print axioms CauchyMoments.integrable_pseudoJacobi_mul_of_sum_lt
#print axioms CauchyMoments.integrable_pseudoJacobi_mul
#print axioms CauchyMoments.cauchyPolynomialIntegral_pseudoJacobi_mul
#print axioms CauchyMoments.integral_pseudoJacobi_mul
#print axioms CauchyMoments.integrable_polynomial_mul_of_degree_le
#print axioms CauchyMoments.cauchyPolynomialIntegral_pseudoJacobi_mul_lower_natDegree
#print axioms CauchyMoments.cauchyPolynomialIntegral_pseudoJacobi_mul_lower
#print axioms CauchyMoments.integral_pseudoJacobi_mul_lower
#print axioms CauchyMoments.pseudoJacobiCoefficient
#print axioms CauchyMoments.pseudoJacobiPolynomial
#print axioms CauchyMoments.pseudoJacobiOperator
#print axioms CauchyMoments.pseudoJacobiCoefficient_denominator_pos
#print axioms CauchyMoments.pseudoJacobiCoefficient_zero
#print axioms CauchyMoments.pseudoJacobiCoefficient_step
#print axioms CauchyMoments.pseudoJacobiOperator_add
#print axioms CauchyMoments.pseudoJacobiOperator_C_mul
#print axioms CauchyMoments.pseudoJacobiOperator_X_pow
#print axioms CauchyMoments.natDegree_pseudoJacobiPolynomial_le
#print axioms CauchyMoments.coeff_pseudoJacobiPolynomial_top
#print axioms CauchyMoments.natDegree_pseudoJacobiPolynomial
#print axioms CauchyMoments.monic_pseudoJacobiPolynomial
#print axioms CauchyMoments.pseudoJacobiPolynomial_ne_zero
#print axioms CauchyMoments.pseudoJacobiPolynomial_parity
#print axioms CauchyMoments.pseudoJacobiPartial_eigen_residual
#print axioms CauchyMoments.pseudoJacobiPolynomial_eigen
#print axioms CauchyMoments.pseudoJacobiOperator_sub
#print axioms CauchyMoments.pseudoJacobiOperator_sum
#print axioms CauchyMoments.pseudoJacobiOperator_as_sum
#print axioms CauchyMoments.natDegree_pseudoJacobiOperator_X_pow_le
#print axioms CauchyMoments.natDegree_pseudoJacobiOperator_le
#print axioms CauchyMoments.coeff_pseudoJacobiOperator_X_pow_self
#print axioms CauchyMoments.coeff_pseudoJacobiOperator_natDegree
#print axioms CauchyMoments.natDegree_eq_of_pseudoJacobiOperator_eigen
#print axioms CauchyMoments.eq_of_pseudoJacobiOperator_eigen_of_leadingCoeff_eq
#print axioms CauchyMoments.eq_C_mul_pseudoJacobiPolynomial_of_eigen
#print axioms CauchyMoments.coeff_pseudoJacobiPolynomial_even
#print axioms CauchyMoments.pseudoJacobiPolynomial_zero
#print axioms CauchyMoments.pseudoJacobiPolynomial_one
#print axioms CauchyMoments.pseudoJacobiPolynomial_raise_all
#print axioms CauchyMoments.pseudoJacobiShift_lower_raise
#print axioms CauchyMoments.pseudoJacobiProduct_quadratic
#print axioms CauchyMoments.pseudoJacobiProductOperator
#print axioms CauchyMoments.pseudoJacobiProductOperator_C_mul
#print axioms CauchyMoments.pseudoJacobiProduct_second_order
#print axioms CauchyMoments.pseudoJacobiWronskian_product_operator
#print axioms CauchyMoments.pseudoJacobiKernelDifferentialOperator
#print axioms CauchyMoments.pseudoJacobiKernelDifferentialOperator_factorization
#print axioms CauchyMoments.pseudoJacobiKernelDifferentialOperator_C_mul
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_ode
#print axioms CauchyMoments.pseudoJacobiMomentDifferentialOperator
#print axioms CauchyMoments.pseudoJacobiMomentDifferentialOperator_mul_sigma
#print axioms CauchyMoments.pseudoJacobiMomentPolynomial_ode
#print axioms CauchyMoments.pseudoJacobiProduct_delta_squared
#print axioms CauchyMoments.pseudoJacobiKernelPolynomial_ode_of_pos
#print axioms CauchyMoments.pseudoJacobiMomentPolynomial_ode_of_pos
#print axioms CauchyMoments.pseudoJacobiShift
#print axioms CauchyMoments.pseudoJacobiShift_C_mul
#print axioms CauchyMoments.pseudoJacobiOperator_shift
#print axioms CauchyMoments.pseudoJacobiShift_eigen
#print axioms CauchyMoments.coeff_pseudoJacobiShift_succ
#print axioms CauchyMoments.natDegree_pseudoJacobiShift_le
#print axioms CauchyMoments.pseudoJacobiShift_as_coeff_mul
#print axioms CauchyMoments.pseudoJacobiPolynomial_raise
#print axioms CauchyMoments.pseudoJacobiPolynomial_lower
#print axioms CauchyMoments.pseudoJacobiBeta
#print axioms CauchyMoments.pseudoJacobiPolynomial_recurrence
#print axioms CauchyMoments.pseudoJacobiBeta_zero
#print axioms CauchyMoments.pseudoJacobiPolynomial_recurrence_all
#print axioms CauchyMoments.pseudoJacobiSourceCoefficient
#print axioms CauchyMoments.pseudoJacobiSourcePolynomial
#print axioms CauchyMoments.complexPseudoJacobiOperator
#print axioms CauchyMoments.complexPseudoJacobiResidual
#print axioms CauchyMoments.pseudoJacobiSourceCoefficient_zero
#print axioms CauchyMoments.pseudoJacobiSource_denominator_ne_zero
#print axioms CauchyMoments.pseudoJacobiSourceCoefficient_step
#print axioms CauchyMoments.natDegree_pseudoJacobiSourcePolynomial_le
#print axioms CauchyMoments.coeff_pseudoJacobiSourcePolynomial_self
#print axioms CauchyMoments.natDegree_pseudoJacobiSourcePolynomial
#print axioms CauchyMoments.monic_pseudoJacobiSourcePolynomial
#print axioms CauchyMoments.complexPseudoJacobiOperator_sourcePolynomial
#print axioms CauchyMoments.complexPseudoJacobiOperator_add
#print axioms CauchyMoments.complexPseudoJacobiOperator_C_mul
#print axioms CauchyMoments.complexPseudoJacobiOperator_X_pow
#print axioms CauchyMoments.complexPseudoJacobiOperator_sub
#print axioms CauchyMoments.complexPseudoJacobiOperator_sum
#print axioms CauchyMoments.complexPseudoJacobiOperator_as_sum
#print axioms CauchyMoments.natDegree_complexPseudoJacobiOperator_X_pow_le
#print axioms CauchyMoments.natDegree_complexPseudoJacobiOperator_le
#print axioms CauchyMoments.coeff_complexPseudoJacobiOperator_X_pow_self
#print axioms CauchyMoments.coeff_complexPseudoJacobiOperator_natDegree
#print axioms CauchyMoments.natDegree_eq_of_complexPseudoJacobiOperator_eigen
#print axioms CauchyMoments.eq_of_complexPseudoJacobiOperator_eigen_of_leadingCoeff_eq
#print axioms CauchyMoments.complexPseudoJacobiOperator_map
#print axioms CauchyMoments.pseudoJacobiSourcePolynomial_eq_map
#print axioms CauchyMoments.pseudoJacobiSourceFiniteHypergeometric
#print axioms CauchyMoments.pseudoJacobiSourceCoefficient_eq_zero_of_lt
#print axioms CauchyMoments.pseudoJacobiSource_hypergeometric_term_eq_zero_of_lt
#print axioms CauchyMoments.pseudoJacobiSource_shift_ne_zero
#print axioms CauchyMoments.pseudoJacobiSource_argument_denominator_ne_zero
#print axioms CauchyMoments.pseudoJacobiSource_argument
#print axioms CauchyMoments.pseudoJacobiSourcePolynomial_eval_eq14
#print axioms CauchyMoments.pseudoJacobiPolynomial_eq_sourceEq14
#print axioms CauchyMoments.quadraticBeta_substitution_integrand
#print axioms CauchyMoments.integral_square_substitution
#print axioms CauchyMoments.integrableOn_square_substitution_iff
#print axioms CauchyMoments.integrableOn_quadraticBeta_iff
#print axioms CauchyMoments.integral_quadraticBeta_eq_half
#print axioms CauchyMoments.integrableOn_quadraticBeta
#print axioms CauchyMoments.integral_quadraticBeta
#print axioms CauchyMoments.integrableOn_source_monomial
#print axioms CauchyMoments.integral_source_monomial
#print axioms CauchyMoments.source_odd_monomial_bounds
#print axioms CauchyMoments.integrableOn_source_odd_monomial
#print axioms CauchyMoments.integral_source_odd_monomial
#print axioms CauchyMoments.pseudoJacobiKernelReferenceNorm
#print axioms CauchyMoments.pseudoJacobiKernelReferenceNorm_pos
#print axioms CauchyMoments.pseudoJacobiKernelReferenceNorm_ne_zero
#print axioms CauchyMoments.pseudoJacobiBeta_finite_pos
#print axioms CauchyMoments.pseudoJacobiFiniteNorm_succ
#print axioms CauchyMoments.pseudoJacobiNormRatio
#print axioms CauchyMoments.pseudoJacobiScaledKernelPolynomial
#print axioms CauchyMoments.pseudoJacobiNormRatio_pos
#print axioms CauchyMoments.pseudoJacobiNormRatio_zero
#print axioms CauchyMoments.pseudoJacobiNormRatio_succ
#print axioms CauchyMoments.rationalOnPositive_pseudoJacobiBeta
#print axioms CauchyMoments.rationalOnPositive_pseudoJacobiNormRatio
#print axioms CauchyMoments.pseudoJacobiScaledKernelPolynomial_eq_sum
#print axioms CauchyMoments.rationalPolynomialOnPositive_pseudoJacobiScaledKernelPolynomial
#print axioms CauchyMoments.pseudoJacobiPositive_admissible
#print axioms CauchyMoments.rationalOnPositive_pseudoJacobiCoefficient
#print axioms CauchyMoments.rationalPolynomialOnPositive_pseudoJacobiPolynomial
#print axioms CauchyMoments.rationalPolynomialOnPositive_realGammaMomentBasis
#print axioms CauchyMoments.rationalOnPositive_hahnCoefficient
#print axioms CauchyMoments.rationalOnPositive_hahnScale
#print axioms CauchyMoments.rationalPolynomialOnPositive_hahnSeries
#print axioms CauchyMoments.rationalPolynomialOnPositive_realHahnPolynomial
#print axioms CauchyMoments.regularized0F1_real
#print axioms CauchyMoments.besselJ_real
#print axioms CauchyMoments.realBesselJ
#print axioms CauchyMoments.realBesselJ_coe
#print axioms CauchyMoments.hasDerivAt_realBesselJ
#print axioms CauchyMoments.realMomentGammaFactor
#print axioms CauchyMoments.realGammaNormalizedMoment
#print axioms CauchyMoments.realMomentGammaFactor_pos
#print axioms CauchyMoments.realGammaMomentBasis
#print axioms CauchyMoments.realGammaMomentBasis_map
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_map
#print axioms CauchyMoments.natDegree_pseudoJacobiRealMomentPolynomial_le
#print axioms CauchyMoments.pseudoJacobiRealMomentPolynomial_eval_map
#print axioms CauchyMoments.pseudoJacobiRealKernelMomentIntegral
#print axioms CauchyMoments.pseudoJacobiKernelMomentIntegrand_ofReal
#print axioms CauchyMoments.integrable_pseudoJacobiRealKernelMomentIntegral_integrand
#print axioms CauchyMoments.normalized_real_pseudoJacobiKernelMoment
#print axioms CauchyMoments.pseudoJacobiRealKernelMomentIntegral_normalized
#print axioms CauchyMoments.pseudoJacobiRealKernelMomentIntegral_eq_twice_mellin
#print axioms CauchyMoments.integrableOn_quadraticPower
#print axioms CauchyMoments.integral_quadraticPower
#print axioms CauchyMoments.cauchyScaledWronskian
#print axioms CauchyMoments.cauchyScalingWeight_factor
#print axioms CauchyMoments.scaledCauchyDensity_eq_factors
#print axioms CauchyMoments.pseudoJacobiMomentScale
#print axioms CauchyMoments.pseudoJacobiMomentScale_pos
#print axioms CauchyMoments.pseudoJacobiMomentScale_ne_zero
#print axioms CauchyMoments.pseudoJacobiMomentScale_eq_gamma
#print axioms CauchyMoments.groundNorm_mul_pseudoJacobiKernel_eq_sum
#print axioms CauchyMoments.scaled_pseudoJacobiRealMomentPolynomial_eq_sum
#print axioms CauchyMoments.pseudoJacobiMomentScale_regularHahn_coefficient
#print axioms CauchyMoments.deriv_normalizedPolynomial
#print axioms CauchyMoments.polynomialWronskian_eq_scaled
#print axioms CauchyMoments.isOpen_strictSecularInterlacing
#print axioms CauchyMoments.measurableSet_strictSecularInterlacing
#print axioms CauchyMoments.secularForwardCoordinates_injOn_interlacing
#print axioms CauchyMoments.lintegral_image_secularForwardCoordinates
#print axioms CauchyMoments.lintegral_image_secularForward
#print axioms CauchyMoments.lintegral_positive_residues_fubini
#print axioms CauchyMoments.lintegral_positive_secularForward
#print axioms CauchyMoments.lintegral_secular_change_of_variables
#print axioms CauchyMoments.strictSecularInterlacing
#print axioms CauchyMoments.strictMono_of_strictSecularInterlacing
#print axioms CauchyMoments.secularPolynomial
#print axioms CauchyMoments.secularPolynomial_isMonicOfDegree
#print axioms CauchyMoments.coeff_secularPolynomial_degree_pred
#print axioms CauchyMoments.secularPolynomial_eval_node
#print axioms CauchyMoments.secularDenominator_alternating_pos
#print axioms CauchyMoments.nodes_product_alternating_pos
#print axioms CauchyMoments.secularForward_residue_pos
#print axioms CauchyMoments.secularPolynomial_forward_eq_nodes_product
#print axioms CauchyMoments.secularForward_injOn_interlacing
#print axioms CauchyMoments.secularForward_mapsTo_positive
#print axioms CauchyMoments.secularPolynomial_eval_node_alternating_pos
#print axioms CauchyMoments.exists_secularPolynomial_root_between
#print axioms CauchyMoments.exists_secularPolynomial_root_right
#print axioms CauchyMoments.exists_secularPolynomial_root_left
#print axioms CauchyMoments.secularPolynomial_eq_nodes_product_of_roots
#print axioms CauchyMoments.secularForward_of_polynomial_factorization
#print axioms CauchyMoments.secularRootRegion
#print axioms CauchyMoments.exists_secularPolynomial_root_region
#print axioms CauchyMoments.exists_interlacing_secular_preimage
#print axioms CauchyMoments.secularForward_surjOn_positive
#print axioms CauchyMoments.secularForward_image_interlacing
#print axioms CauchyMoments.secularForward_bijOn_interlacing
#print axioms CauchyMoments.secularDenominator
#print axioms CauchyMoments.secularDenominator_ne_zero
#print axioms CauchyMoments.secularForward
#print axioms CauchyMoments.secularForwardCoordinates
#print axioms CauchyMoments.secularForwardCoordinates_zero
#print axioms CauchyMoments.secularForwardCoordinates_succ
#print axioms CauchyMoments.secularDerivativeCLM
#print axioms CauchyMoments.secularDerivativeMatrix
#print axioms CauchyMoments.hasFDerivAt_secularForwardCoordinates
#print axioms CauchyMoments.secularDerivativeCLM_toMatrix
#print axioms CauchyMoments.secularCoordinateEquiv
#print axioms CauchyMoments.secularForwardCoordinates_eq_equiv
#print axioms CauchyMoments.secularPairDerivativeCLM
#print axioms CauchyMoments.hasFDerivAt_secularForward
#print axioms CauchyMoments.volumePreserving_secularCoordinateEquiv
#print axioms CauchyMoments.contDiff_secularForwardCoordinates
#print axioms CauchyMoments.abs_prod_secularDenominator
#print axioms CauchyMoments.secularDeletedPolynomial
#print axioms CauchyMoments.secularCoefficientMatrix
#print axioms CauchyMoments.natDegree_secularDeletedPolynomial
#print axioms CauchyMoments.secularCoefficientMatrix_eval
#print axioms CauchyMoments.vandermonde_mul_secularCoefficientMatrix
#print axioms CauchyMoments.abs_det_secularCoefficientMatrix
#print axioms CauchyMoments.secularAugmentedEvaluationMatrix
#print axioms CauchyMoments.det_secularAugmentedEvaluationMatrix
#print axioms CauchyMoments.abs_det_secularAugmentedEvaluationMatrix
#print axioms CauchyMoments.secularUnscaledDerivativeMatrix
#print axioms CauchyMoments.secularAugmentedEvaluationMatrix_mul_coefficients
#print axioms CauchyMoments.secularDenominatorScalingMatrix
#print axioms CauchyMoments.secularDerivativeMatrix_factorization
#print axioms CauchyMoments.abs_det_secularDenominatorScalingMatrix
#print axioms CauchyMoments.abs_det_secularDerivativeMatrix
#print axioms CauchyMoments.abs_det_secularDerivativeCLM
#print axioms CauchyMoments.abs_det_fderiv_secularForwardCoordinates
#print axioms CauchyMoments.ascendingChamber
#print axioms CauchyMoments.measurableSet_ascendingChamber
#print axioms CauchyMoments.tuplePermutation
#print axioms CauchyMoments.tuplePermutation_apply
#print axioms CauchyMoments.measurePreserving_tuplePermutation
#print axioms CauchyMoments.permutedAscendingChamber
#print axioms CauchyMoments.measurableSet_permutedAscendingChamber
#print axioms CauchyMoments.mem_iUnion_permutedAscendingChamber_iff
#print axioms CauchyMoments.pairwiseDisjoint_permutedAscendingChamber
#print axioms CauchyMoments.eigenvalueVandermonde_eq_zero_of_not_injective
#print axioms CauchyMoments.eigenvalueVandermonde_sq_comp_perm
#print axioms CauchyMoments.lintegral_symmetric_eq_factorial_mul_ascendingChamber
#print axioms CauchyMoments.lintegral_vandermonde_sq_symmetric_eq_factorial_mul_ascendingChamber
#print axioms CauchyMoments.continuousOn_cauchyBesselProfileWronskian
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_cauchyScaledWronskian
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_scaledCauchyDensity_succ
#print axioms CauchyMoments.tendstoUniformlyOn_scaledCauchyDensity
#print axioms CauchyMoments.tendstoLocallyUniformlyOn_scaledCauchyDensity
#print axioms CauchyMoments.tendsto_scaledCauchyDensity
#print axioms CauchyMoments.theorem6_1
#print axioms CauchyMoments.tendsto_hermitianAbsoluteMoment_zero_div_sq
#print axioms CauchyMoments.tendsto_hermitianLowerMoment
#print axioms CauchyMoments.tendsto_hermitianUpperMoment
#print axioms CauchyMoments.theorem6_2
#print axioms CauchyMoments.theorem6_2_integral
#print axioms CauchyMoments.theorem6_2_complex
#print axioms CauchyMoments.scalarUnitaryOfNormSq
#print axioms CauchyMoments.diagonalUnitaryHom
#print axioms CauchyMoments.coordinateUnitary
#print axioms CauchyMoments.exists_phaseScalar_sq
#print axioms CauchyMoments.coordinateUnitary_zero_eq_phase
#print axioms CauchyMoments.permutationUnitary
#print axioms CauchyMoments.permutationUnitary_conj_matrix
#print axioms CauchyMoments.permutationUnitary_conj_coordinate
#print axioms CauchyMoments.diagonalUnitaryHom_mem_of_coordinate
#print axioms CauchyMoments.exists_scalar_rotation_isUnit_one_add
#print axioms CauchyMoments.diagonalUnitaryHom_const_mul
#print axioms CauchyMoments.exists_unitary_diagonalization
#print axioms CauchyMoments.integrableOn_weightedPolynomialMoment
#print axioms CauchyMoments.integral_weightedPolynomialMoment
#print axioms CauchyMoments.normalized_weightedPolynomialMoment
#print axioms CauchyMoments.exists_polynomial_normalized_weightedPolynomialMoment
#print axioms CauchyMoments.cauchyOrderedAngularConstant
#print axioms CauchyMoments.cauchyOrderedAngularConstant_zero
#print axioms CauchyMoments.cauchyOrderedAngularConstant_pos
#print axioms CauchyMoments.cauchyOrderedAngularConstant_succ
#print axioms CauchyMoments.cauchyOrderedAngularConstant_eq_factorial_mul_labeled
#print axioms CauchyMoments.hermitianEntryMeasure_zero_univ
#print axioms CauchyMoments.lintegral_hermitianEntryMeasure_zero
#print axioms CauchyMoments.lintegral_hermitianEntryMeasure_eq_ordered_spectral
#print axioms CauchyMoments.lintegral_hermitianEntryMeasure_eq_spectral
#print axioms CauchyMoments.continuous_eigenvalueVandermonde
#print axioms CauchyMoments.strictMono_endpoints_of_mem_interlacingBox
#print axioms CauchyMoments.interlacingBox_subset_ascendingChamber
#print axioms CauchyMoments.interlacingBox_eq_empty_of_not_strictMono
#print axioms CauchyMoments.lintegral_interlacingBox_ofReal_vandermonde
#print axioms CauchyMoments.measurableSet_interlacingRelation
#print axioms CauchyMoments.measurableSet_interlacingEndpoints
#print axioms CauchyMoments.lintegral_interlacing_vandermonde_kernel
#print axioms CauchyMoments.lintegral_ascending_interlacing_vandermonde_kernel
#print axioms CauchyMoments.weylStrictUpperMatrix
#print axioms CauchyMoments.weylSkewMatrix
#print axioms CauchyMoments.conjTranspose_weylSkewMatrix
#print axioms CauchyMoments.weylSkewMatrix_diag
#print axioms CauchyMoments.weylSkewMatrix_upper
#print axioms CauchyMoments.weylRadialTangentMatrix
#print axioms CauchyMoments.weylRadialTangentMatrix_diag
#print axioms CauchyMoments.weylRadialTangentMatrix_upper
#print axioms CauchyMoments.isHermitian_weylRadialTangentMatrix
#print axioms CauchyMoments.weylRadialTangent
#print axioms CauchyMoments.weylRadialTangentCoordinates
#print axioms CauchyMoments.weylRadialTangentCoordinates_apply
#print axioms CauchyMoments.coordinates_weylRadialTangent
#print axioms CauchyMoments.weylRadialTangentCoordinates_matrix
#print axioms CauchyMoments.prod_weylUpper_gaps
#print axioms CauchyMoments.det_weylRadialTangentCoordinates
#print axioms CauchyMoments.weylStrictUpperLinearMap
#print axioms CauchyMoments.weylSkewLinearMap
#print axioms CauchyMoments.weylDiagonalLinearMap
#print axioms CauchyMoments.weylCommutatorCLM
#print axioms CauchyMoments.hasFDerivAt_exp_conjugate_zero
#print axioms CauchyMoments.weylExpConjugationDerivative
#print axioms CauchyMoments.hasFDerivAt_exp_conjugation_with_diagonal_zero
#print axioms CauchyMoments.weylSpectralEmbedding
#print axioms CauchyMoments.weylSpectralEmbedding_apply
#print axioms CauchyMoments.weylSpectralExponentialMap
#print axioms CauchyMoments.weylRadialTangentCLM
#print axioms CauchyMoments.weylRadialTangentCLM_apply
#print axioms CauchyMoments.hasFDerivAt_weylSpectralExponentialMap_zero
#print axioms CauchyMoments.isHermitian_weylSpectralExponentialMap
