module

public import SteklovLean.BoundaryRellichEmbedding
public import SteklovLean.Costa.HaarJacobiResolvent

@[expose] public section

/-! Compact Fourier multiplier for the actual Costa square frequencies.
The diagonal compactness criterion is reused from BoundaryRellichEmbedding. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ENNReal

lemma costaFourierLaplacianEigenvalue_finite_sublevel (M : ℝ) :
    {n : Fin 2 → ℤ | costaFourierLaplacianEigenvalue n ≤ M}.Finite := by
  have hc : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (2 * Real.pi) ^ 2 + 1)
  have hfin : {n : Fin 2 → ℤ | ∀ i, n i ∈ Set.Icc (-(N : ℤ)) (N : ℤ)}.Finite :=
    Set.Finite.pi' (fun _ ↦ Set.finite_Icc _ _)
  apply hfin.subset
  intro n hn i
  have hsq : (n i : ℝ) ^ 2 ≤ M / (2 * Real.pi) ^ 2 := by
    apply (le_div_iff₀ hc).mpr
    change (2 * Real.pi) ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) ≤ M at hn
    have h0 : (n 0 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 ≤ M := by
      nlinarith [mul_nonneg hc.le (sq_nonneg (n 1 : ℝ))]
    have h1 : (n 1 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 ≤ M := by
      nlinarith [mul_nonneg hc.le (sq_nonneg (n 0 : ℝ))]
    fin_cases i
    · exact h0
    · exact h1
  have hb : -(N : ℝ) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ (N : ℝ) := by
    constructor <;> nlinarith [sq_nonneg ((n i : ℝ) - 1),
      sq_nonneg ((n i : ℝ) + 1), Nat.cast_nonneg (α := ℝ) N]
  exact_mod_cast hb

lemma costaFourierResolventWeight_bound (s : ℝ) (hs : 0 < s) (n : Fin 2 → ℤ) :
    |(s + costaFourierLaplacianEigenvalue n)⁻¹| ≤ s⁻¹ := by
  have hn := costaFourierLaplacianEigenvalue_nonneg n
  rw [abs_of_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg hs hn))]
  simpa only [one_div] using one_div_le_one_div_of_le hs (le_add_of_nonneg_right hn)

lemma costaFourierResolventWeight_tendsto_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (fun n : Fin 2 → ℤ ↦ (s + costaFourierLaplacianEigenvalue n)⁻¹)
      cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hfin := costaFourierLaplacianEigenvalue_finite_sublevel ε⁻¹
  have hev : ∀ᶠ n in cofinite, ¬ costaFourierLaplacianEigenvalue n ≤ ε⁻¹ :=
    eventually_cofinite.mpr (by simpa only [not_not] using hfin)
  filter_upwards [hev] with n hn
  have hden : 0 < s + costaFourierLaplacianEigenvalue n :=
    add_pos_of_pos_of_nonneg hs (costaFourierLaplacianEigenvalue_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hden)]
  apply (inv_lt_comm₀ hden hε).mpr
  linarith [lt_of_not_ge hn]

def costaFourierResolventDiagonal (s : ℝ) (hs : 0 < s) :
    lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℝ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  BoundaryCircle.ComplexDiag.cdiagCLM
    (fun n ↦ (s + costaFourierLaplacianEigenvalue n)⁻¹) s⁻¹
    (costaFourierResolventWeight_bound s hs) (inv_nonneg.mpr hs.le)

lemma costaFourierResolventDiagonal_compact (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (costaFourierResolventDiagonal s hs) := by
  classical
  exact BoundaryCircle.ComplexDiag.isCompactOperator_cdiagCLM
    (costaFourierResolventWeight_bound s hs) (inv_nonneg.mpr hs.le)
    (costaFourierResolventWeight_tendsto_zero s hs)

def costaComplexFourierResolventCandidate (s : ℝ) (hs : 0 < s) :
    CostaTorusComplexHaarL2 →L[ℝ] CostaTorusComplexHaarL2 :=
  (costaHaarComplexFourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    ((costaFourierResolventDiagonal s hs).comp
      (costaHaarComplexFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ))

lemma costaComplexFourierResolventCandidate_compact (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (costaComplexFourierResolventCandidate s hs) :=
  ((costaFourierResolventDiagonal_compact s hs).comp_clm
    (costaHaarComplexFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)).clm_comp
      (costaHaarComplexFourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

set_option backward.isDefEq.respectTransparency false in
lemma costaComplexFourierResolventCandidate_smul_basis (s : ℝ) (hs : 0 < s)
    (c : ℂ) (n : Fin 2 → ℤ) :
    costaComplexFourierResolventCandidate s hs (c • costaHaarComplexFourierBasis n) =
      (s + costaFourierLaplacianEigenvalue n)⁻¹ • (c • costaHaarComplexFourierBasis n) := by
  classical
  have hd : costaFourierResolventDiagonal s hs (c • lp.single 2 n (1 : ℂ)) =
      (s + costaFourierLaplacianEigenvalue n)⁻¹ • (c • lp.single 2 n (1 : ℂ)) := by
    apply lp.ext
    funext j
    by_cases hj : j = n
    · subst j
      simp [costaFourierResolventDiagonal, BoundaryCircle.ComplexDiag.cdiagCLM_apply,
        lp.single_apply]
    · simp [costaFourierResolventDiagonal, BoundaryCircle.ComplexDiag.cdiagCLM_apply,
        lp.single_apply, hj]
  change costaHaarComplexFourierBasis.repr.symm
    (costaFourierResolventDiagonal s hs (costaHaarComplexFourierBasis.repr
      (c • costaHaarComplexFourierBasis n))) = _
  rw [map_smul, HilbertBasis.repr_self, hd]
  have hr := (costaHaarComplexFourierBasis.repr.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul
    (s + costaFourierLaplacianEigenvalue n)⁻¹ (c • lp.single 2 n (1 : ℂ))
  calc
    _ = (s + costaFourierLaplacianEigenvalue n)⁻¹ •
        costaHaarComplexFourierBasis.repr.symm (c • lp.single 2 n (1 : ℂ)) := by
      simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv] using! hr
    _ = _ := by rw [map_smul, HilbertBasis.repr_symm_single]

def costaRealFourierResolventCandidate (s : ℝ) (hs : 0 < s) :
    CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  costaComplexHaarL2RealPart.comp
    ((costaComplexFourierResolventCandidate s hs).comp costaHaarL2Complexification)

lemma costaRealFourierResolventCandidate_compact (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (costaRealFourierResolventCandidate s hs) :=
  ((costaComplexFourierResolventCandidate_compact s hs).comp_clm
    costaHaarL2Complexification).clm_comp costaComplexHaarL2RealPart

set_option backward.isDefEq.respectTransparency false in
lemma costaHaarLaplacianResolvent_eq_fourierCandidate (s : ℝ) (hs : 0 < s) :
    costaHaarLaplacianResolvent s hs = costaRealFourierResolventCandidate s hs := by
  apply ContinuousLinearMap.ext
  intro u
  have hR := (costaHaarLaplacianResolvent s hs).hasSum (costaRealFourier_hasSum u)
  have hC := (costaComplexHaarL2RealPart.comp
    (costaComplexFourierResolventCandidate s hs)).hasSum
      (costaHaarComplexFourierBasis_hasSum (costaHaarL2Complexification u))
  have hC' : HasSum (fun n ↦ costaHaarLaplacianResolvent s hs
      ((costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u) n).re • costaHaarFourierCosine n -
       (costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u) n).im • costaHaarFourierSine n))
      (costaRealFourierResolventCandidate s hs u) := by
    apply hC.congr_fun
    intro n
    symm
    change costaComplexHaarL2RealPart (costaComplexFourierResolventCandidate s hs
      (costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u) n •
        costaHaarComplexFourierBasis n)) = _
    rw [costaComplexFourierResolventCandidate_smul_basis, map_smul,
      costaComplexHaarL2RealPart_smul_fourier, map_sub, map_smul, map_smul,
      costaHaarLaplacianResolvent_fourierCosine, costaHaarLaplacianResolvent_fourierSine]
    module
  exact hR.unique hC'

lemma costaHaarLaplacianResolvent_compact (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (costaHaarLaplacianResolvent s hs) := by
  rw [costaHaarLaplacianResolvent_eq_fourierCandidate]
  exact costaRealFourierResolventCandidate_compact s hs

lemma costaHaarJacobiResolvent_factor_flat (s : ℝ)
    (hs : costaCompactifiedPotentialSup < s) :
    costaHaarJacobiResolvent s hs =
      (costaHaarLaplacianResolvent s
        (lt_of_le_of_lt costaCompactifiedPotentialSup_nonneg hs)).comp
        (ContinuousLinearMap.id ℝ CostaTorusHaarL2 +
          costaHaarPotentialMultiplication.comp (costaHaarJacobiResolvent s hs)) := by
  apply ContinuousLinearMap.ext
  intro f
  have hs0 : 0 < s := lt_of_le_of_lt costaCompactifiedPotentialSup_nonneg hs
  obtain ⟨u, hu, huf⟩ := costaHaarJacobiResolvent_solves s hs f
  have hg : ((u : CostaTorusHaarL2), costaHaarJacobiClosedRealization u -
      costaHaarPotentialMultiplication (u : CostaTorusHaarL2)) ∈
        costaHaarLaplacianClosedRealization.graph := by
    apply (costaHaarJacobiClosed_graph_add_potential_iff _ _).mp
    simpa only [sub_add_cancel] using costaHaarJacobiClosedRealization.mem_graph u
  let p : costaHaarLaplacianClosedRealization.graph := ⟨_, hg⟩
  have hR := costaHaarLaplacianResolvent_graphMap s hs0 p
  have he : costaHaarLaplacianShiftGraphMap s p =
      f + costaHaarPotentialMultiplication (u : CostaTorusHaarL2) := by
    change s • (u : CostaTorusHaarL2) - (costaHaarJacobiClosedRealization u -
      costaHaarPotentialMultiplication (u : CostaTorusHaarL2)) = _
    calc
      _ = (s • (u : CostaTorusHaarL2) - costaHaarJacobiClosedRealization u) +
          costaHaarPotentialMultiplication (u : CostaTorusHaarL2) := by module
      _ = _ := by rw [huf]
  rw [he] at hR
  change costaHaarLaplacianResolvent s hs0
    (f + costaHaarPotentialMultiplication (u : CostaTorusHaarL2)) = (u : CostaTorusHaarL2) at hR
  rw [hu] at hR
  exact hR.symm

lemma costaHaarJacobiResolvent_compact (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    IsCompactOperator (costaHaarJacobiResolvent s hs) := by
  rw [costaHaarJacobiResolvent_factor_flat]
  exact (costaHaarLaplacianResolvent_compact s
    (lt_of_le_of_lt costaCompactifiedPotentialSup_nonneg hs)).comp_clm _

end SteklovLean.Costa
