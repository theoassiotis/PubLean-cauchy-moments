module
public import CauchyMoments.HermitianCauchyMeasure
public import CauchyMoments.HahnComplex
public import CauchyMoments.CircularJacobiChart
public import CauchyMoments.GeneralizedCauchyDensity
public import CauchyMoments.BesselLimitDensity
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import CauchyMoments

/-! Checked consumers of the existing formalisation. -/

/- The paper-facing measure, polynomial, density and CFC definitions come
from the reviewed modules above. These local definitions expose only
the trace integrals and the literal power and angle observables. -/
public section
noncomputable section
open CauchyMoments Matrix MeasureTheory Polynomial Set Filter Topology
open scoped Matrix Polynomial
namespace CauchyComparator

@[expose] def matrixMoment (s : ℝ) (N : ℕ) (hs : 0 < s) (k : ℂ)
    (_hk : -1/2 < k.re) (_hsk : k.re < s-1/2) : ℂ :=
  ∫ H : HermitianMatrix N, Matrix.trace
    (hermitianMomentObservable (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)
      ∂hermitianCauchyMeasure s N hs

@[expose] def principalAngle {N : ℕ} (U : CayleyUnitaryChart N) (i : Fin N) : ℝ :=
  2 * Real.arctan ((unitaryInverseCayley U).isHermitian.eigenvalues i)

@[expose] def tangentSecantMoment {N : ℕ} (k : ℂ) (U : CayleyUnitaryChart N) : ℂ :=
  ∑ i : Fin N, ((|Real.tan (principalAngle U i/2)|:ℝ):ℂ)^(2*k) *
    (((Real.cos (principalAngle U i/2)^2)⁻¹:ℝ):ℂ)

@[expose] def circularMoment (s : ℝ) (N : ℕ) (hs : 0 < s) (k : ℂ)
    (_hk : -1/2 < k.re) (_hsk : k.re < s-1/2) : ℂ :=
  ∫ U : CayleyUnitaryChart N, tangentSecantMoment k U
    ∂circularJacobiChartMeasure s N hs

@[expose] def absolutePowerTrace {N : ℕ} (y : ℝ) (H : HermitianMatrix N) : ℝ :=
  (Matrix.trace (cfc (fun t : ℝ => |t|^y) (H : Matrix (Fin N) (Fin N) ℂ))).re

theorem theorem1_1_integrable (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (fun H : HermitianMatrix N => Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k))
        (hermitianCauchyMeasure s N hs) := by
  exact CauchyMoments.integrable_hermitianMomentObservable s N hs k hk hsk

theorem theorem1_1
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    (∫ H : HermitianMatrix N, Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)
        ∂hermitianCauchyMeasure s N hs) =
      Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1)) := by
  exact CauchyMoments.integral_hermitianMomentObservable_eq_continuousHahn_all_s s N hs hN k hk hsk

theorem theorem1_1_entire (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X],q.natDegree=N-1 ∧
      AnalyticOnNhd ℂ (fun k : ℂ => q.eval k) Set.univ ∧
      (∀ k : ℂ,q.eval (-k-2)=(-1:ℂ)^(N-1)*q.eval k) ∧
      (∀ k : ℂ,q.eval k=0 → k.re=-1) ∧
      ∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
        matrixMoment s N hs k hk hsk /
          (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact CauchyMoments.exists_entire_normalized_hermitianCauchyMoment s N hs hN

theorem matrix_eigenvalue_moment (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    matrixMoment s N hs k hk hsk=cauchyEigenvalueMoment s N hs k hk hsk := by
  exact CauchyMoments.hermitianCauchyMoment_eq_eigenvalueMoment s N hs k hk hsk

theorem proposition3_2 (s : ℝ) (N : ℕ)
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
  simpa only [matrixMoment, ← hermitianCauchyMoment_eq_eigenvalueMoment,
    hermitianCauchyMoment] using
    CauchyMoments.cauchyEigenvalueMoment_recurrence s N hs hs3 k hk hsk

theorem proposition3_2_initial_zero (s : ℝ) (N : ℕ) (hs : 0<s) (hhalf : 1/2<s) :
    matrixMoment s N hs 0 (by norm_num) (by norm_num; linarith) =
      Complex.ofReal (2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1))) := by
  simpa only [matrixMoment, ← hermitianCauchyMoment_eq_eigenvalueMoment,
    hermitianCauchyMoment] using
    CauchyMoments.cauchyEigenvalueMoment_zero s N hs hhalf

theorem proposition3_2_initial_one (s : ℝ) (N : ℕ)
    (hs : 0<s) (hthreehalves : 3/2<s) (hN : 0<N) :
    matrixMoment s N hs 1 (by norm_num) (by norm_num; linarith) =
      Complex.ofReal ((2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1)))*
        (2*(N:ℝ)*s+(N:ℝ)^2+2)/((2*s+3)*(2*s-3))) := by
  simpa only [matrixMoment, ← hermitianCauchyMoment_eq_eigenvalueMoment,
    hermitianCauchyMoment] using
    CauchyMoments.cauchyEigenvalueMoment_one_of_gt_three_halves s N hs hthreehalves hN

theorem corollary3_5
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
  simpa only [matrixMoment, ← hermitianCauchyMoment_eq_eigenvalueMoment,
    hermitianCauchyMoment] using
    CauchyMoments.cauchyEigenvalueMoment_eq33 s N hs hs3 hN k hk hsk

theorem lemma4_1
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X], q.natDegree=N-1 ∧ ∀ k : ℂ,
      ∀ (hk : -1/2<k.re) (hsk : k.re<s-1/2),
      matrixMoment s N hs k hk hsk /
        (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  simpa only [matrixMoment, ← hermitianCauchyMoment_eq_eigenvalueMoment,
    hermitianCauchyMoment] using
    CauchyMoments.exists_polynomial_normalized_cauchyEigenvalueMoment_exact_degree s N hs hN

theorem lemma4_2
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
  exact CauchyMoments.exists_eqOn_smul_of_recurrence_eqOn_Ioo s N p q f g hs hN hq0 hab hinner hfpoly hgpoly hfrec hgrec

theorem corollary4_4 (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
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
  exact CauchyMoments.corollary4_4 s N hs hN

theorem proposition5_1 (s : ℝ) (N : ℕ) (hs : -1/2<s) (x : ℝ) :
    (1+x^2)^3*iteratedDeriv 3 (generalizedCauchyOnePointDensity s N hs) x+
      8*x*(1+x^2)^2*iteratedDeriv 2 (generalizedCauchyOnePointDensity s N hs) x+
      2*(1+x^2)*(3+2*(N:ℝ)*((N:ℝ)+2*s)+(7-2*s^2)*x^2)*
        iteratedDeriv 1 (generalizedCauchyOnePointDensity s N hs) x+
      4*x*(1+s^2+2*(N:ℝ)*((N:ℝ)+2*s)+(1-s^2)*x^2)*
        generalizedCauchyOnePointDensity s N hs x=0 := by
  exact CauchyMoments.proposition5_1 s N hs x

theorem theorem6_1 (s : ℝ) (hs : 1/2<s) (K : Set ℝ) (hK : IsCompact K) (hKpos : K⊆Ioi 0) :
    TendstoUniformlyOn
      (fun N : ℕ => fun x : ℝ => (N:ℝ)*generalizedCauchyOnePointDensity s N (by linarith) ((N:ℝ)*x))
      (limitingCauchyBesselDensity s) atTop K := by
  exact CauchyMoments.theorem6_1 s hs K hK hKpos

theorem theorem6_2 (s k : ℝ) (hs : 1/2<s) (hk : 0≤k) (hks : k<s-1/2) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,absolutePowerTrace (2*k+2) H+
        absolutePowerTrace (2*k) H ∂hermitianCauchyMeasure s N (by linarith))/(N:ℝ)^(2*k+2))
      atTop (𝓝 (s*Real.Gamma (k+1/2)*Real.Gamma (s-k-1/2)/
        (2*Real.sqrt Real.pi*Real.Gamma (k+2)*Real.Gamma (s+k+3/2)))) := by
  exact CauchyMoments.theorem6_2_integral s k hs hk hks

theorem proposition6_3_46 (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,absolutePowerTrace y H
        ∂hermitianCauchyMeasure s N (by linarith))/(2*(N:ℝ)^y)) atTop
      (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)) := by
  exact CauchyMoments.proposition6_3_46 s y hs hy hys

theorem proposition6_3_47 (s y : ℝ) (hs : 1/2<s) (hy : 0<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,absolutePowerTrace y H
        ∂hermitianCauchyMeasure s N (by linarith))/(N:ℝ)^(y+2)) atTop (𝓝 0) := by
  exact CauchyMoments.proposition6_3_47 s y hs hy hys

theorem proposition6_3_scaled_integral (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ => ∫x : ℝ in Ioi 0,
      x^y*((N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)))
      atTop (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)) := by
  exact CauchyMoments.tendsto_scaledCauchyMoment s y hs hy hys

theorem proposition6_4 (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      s*Real.Gamma ((y-1)/2)*Real.Gamma (s+(1-y)/2)/
        (4*Real.sqrt Real.pi*Real.Gamma (y/2+1)*Real.Gamma (s+(1+y)/2)) := by
  exact CauchyMoments.integral_limitingBesselMoment_eq_gamma s y hs hy hys

end CauchyComparator
end
end
