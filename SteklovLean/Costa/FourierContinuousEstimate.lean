module

public import SteklovLean.Costa.FourierContinuousRegularity
public import SteklovLean.Costa.HaarJacobiResolvent

@[expose] public section

/-! Quantitative C0 bounds from the actual closed Laplacian graph. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology ENNReal

def costaFourierEmbeddingWeight : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  ⟨_, memℓp_costaFourier_unitShift_inv⟩

def costaFourierContinuousEmbeddingConstant : ℝ := ‖costaFourierEmbeddingWeight‖

lemma costaFourierContinuousEmbeddingConstant_nonneg :
    0 ≤ costaFourierContinuousEmbeddingConstant := norm_nonneg _

lemma costaFourierEmbeddingWeight_product_norm (n : Fin 2 → ℤ) (z : ℂ) :
    ‖((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) * z‖ *
      ‖costaFourierEmbeddingWeight n‖ = ‖z‖ := by
  have hp : 0 < 1 + costaFourierLaplacianEigenvalue n :=
    add_pos_of_pos_of_nonneg zero_lt_one (costaFourierLaplacianEigenvalue_nonneg n)
  change ‖((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) * z‖ *
    ‖(((1 + costaFourierLaplacianEigenvalue n)⁻¹ : ℝ) : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos hp, abs_of_pos (inv_pos.mpr hp),
    mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]

lemma costaRealHaarFourierCoefficients_unitShift
    (u : costaHaarLaplacianClosedRealization.domain) (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients
      ((u : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization u) n =
      ((1 + costaFourierLaplacianEigenvalue n : ℝ) : ℂ) *
        costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n := by
  rw [map_sub]
  change costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n -
    costaRealHaarFourierCoefficients (costaHaarLaplacianClosedRealization u) n = _
  rw [costaHaarLaplacianClosed_fourierCoefficients]
  simp only [Complex.ofReal_add, Complex.ofReal_one]
  ring

lemma tsum_norm_costaRealHaarFourierCoefficients_bound
    (u : costaHaarLaplacianClosedRealization.domain) :
    (∑' n, ‖costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n‖) ≤
      costaFourierContinuousEmbeddingConstant *
        (‖(u : CostaTorusHaarL2)‖ + ‖costaHaarLaplacianClosedRealization u‖) := by
  have h := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two)
    (costaRealHaarFourierCoefficients ((u : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization u))
    costaFourierEmbeddingWeight
  simp_rw [costaRealHaarFourierCoefficients_unitShift, costaFourierEmbeddingWeight_product_norm] at h
  rw [costaRealHaarFourierCoefficients_norm] at h
  calc
    _ ≤ ‖(u : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization u‖ *
        costaFourierContinuousEmbeddingConstant := h
    _ ≤ _ := by
      have hn := mul_le_mul_of_nonneg_right
        (norm_sub_le (u : CostaTorusHaarL2) (costaHaarLaplacianClosedRealization u))
        costaFourierContinuousEmbeddingConstant_nonneg
      simpa only [mul_comm] using hn

lemma costaClosedDomainComplexRepresentative_norm_le_tsum (f : CostaTorusHaarL2)
    (hf : f ∈ costaHaarLaplacianClosedRealization.domain) :
    ‖costaClosedDomainComplexRepresentative f‖ ≤ ∑' n, ‖costaRealHaarFourierCoefficients f n‖ := by
  have hle (n : Fin 2 → ℤ) :
      ‖costaRealHaarFourierCoefficients f n • costaComplexFourierCharacter n‖ ≤
        ‖costaRealHaarFourierCoefficients f n‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (costaComplexFourierCharacter_norm_le_one n)
  have hs := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg
    (costaRealHaarFourierCoefficients f n • costaComplexFourierCharacter n)) hle
      (summable_norm_costaRealHaarFourierCoefficients f hf)
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum hle hs (summable_norm_costaRealHaarFourierCoefficients f hf))

lemma costaClosedDomainContinuousRepresentative_norm_le_complex (f : CostaTorusHaarL2) :
    ‖costaClosedDomainContinuousRepresentative f‖ ≤ ‖costaClosedDomainComplexRepresentative f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro q
  change ‖(costaClosedDomainComplexRepresentative f q).re‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((costaClosedDomainComplexRepresentative f).norm_coe_le_norm q)

lemma costaClosedDomainContinuousRepresentative_graph_bound
    (u : costaHaarLaplacianClosedRealization.domain) :
    ‖costaClosedDomainContinuousRepresentative (u : CostaTorusHaarL2)‖ ≤
      costaFourierContinuousEmbeddingConstant *
        (‖(u : CostaTorusHaarL2)‖ + ‖costaHaarLaplacianClosedRealization u‖) :=
  (costaClosedDomainContinuousRepresentative_norm_le_complex _).trans
    ((costaClosedDomainComplexRepresentative_norm_le_tsum _ u.property).trans
      (tsum_norm_costaRealHaarFourierCoefficients_bound u))


lemma costaClosedJacobiContinuousRepresentative_graph_bound
    (u : costaHaarJacobiClosedRealization.domain) :
    ‖costaClosedDomainContinuousRepresentative (u : CostaTorusHaarL2)‖ ≤
      costaFourierContinuousEmbeddingConstant *
        ((1 + costaCompactifiedPotentialSup) * ‖(u : CostaTorusHaarL2)‖ +
          ‖costaHaarJacobiClosedRealization u‖) := by
  have hg : ((u : CostaTorusHaarL2), costaHaarJacobiClosedRealization u -
      costaHaarPotentialMultiplication (u : CostaTorusHaarL2)) ∈
        costaHaarLaplacianClosedRealization.graph := by
    apply (costaHaarJacobiClosed_graph_add_potential_iff _ _).mp
    simpa only [sub_add_cancel] using costaHaarJacobiClosedRealization.mem_graph u
  obtain ⟨v, hv⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp hg
  have hF := congrArg Prod.fst hv
  have hD := congrArg Prod.snd hv
  change (v : CostaTorusHaarL2) = (u : CostaTorusHaarL2) at hF
  change costaHaarLaplacianClosedRealization v = costaHaarJacobiClosedRealization u -
    costaHaarPotentialMultiplication (u : CostaTorusHaarL2) at hD
  have h := costaClosedDomainContinuousRepresentative_graph_bound v
  rw [hF, hD] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ costaFourierContinuousEmbeddingConstant_nonneg
  have hV : ‖costaHaarPotentialMultiplication (u : CostaTorusHaarL2)‖ ≤
      costaCompactifiedPotentialSup * ‖(u : CostaTorusHaarL2)‖ :=
    costaHaarPotentialMulLinear_norm_bound _
  nlinarith [norm_sub_le (costaHaarJacobiClosedRealization u)
    (costaHaarPotentialMultiplication (u : CostaTorusHaarL2))]

lemma costaHaarJacobiResolvent_continuous_toLp (s : ℝ) (hs : costaCompactifiedPotentialSup < s)
    (f : CostaTorusHaarL2) :
    costaContinuousToHaarL2 (costaClosedDomainContinuousRepresentative
      (costaHaarJacobiResolvent s hs f)) = costaHaarJacobiResolvent s hs f := by
  obtain ⟨u, hu, _⟩ := costaHaarJacobiResolvent_solves s hs f
  apply costaClosedDomainContinuousRepresentative_toLp
  rw [← costaHaarJacobiClosedRealization_domain_eq_laplacian, ← hu]
  exact u.property

def costaHaarJacobiContinuousResolventLinear (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    CostaTorusHaarL2 →ₗ[ℝ] C(CostaParameterTorus, ℝ) where
  toFun f := costaClosedDomainContinuousRepresentative (costaHaarJacobiResolvent s hs f)
  map_add' f g := by
    apply costaContinuousToHaarL2_injective
    rw [costaHaarJacobiResolvent_continuous_toLp s hs (f + g)]
    rw [costaContinuousToHaarL2.map_add, costaHaarJacobiResolvent_continuous_toLp s hs f,
      costaHaarJacobiResolvent_continuous_toLp s hs g, map_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply costaContinuousToHaarL2_injective
    rw [costaHaarJacobiResolvent_continuous_toLp s hs (c • f)]
    rw [costaContinuousToHaarL2.map_smul, costaHaarJacobiResolvent_continuous_toLp s hs f, map_smul]

def costaHaarJacobiContinuousResolventBound (s : ℝ) : ℝ :=
  costaFourierContinuousEmbeddingConstant *
    ((1 + costaCompactifiedPotentialSup + |s|) * (s - costaCompactifiedPotentialSup)⁻¹ + 1)


lemma costaHaarJacobiContinuousResolventLinear_norm_bound (s : ℝ)
    (hs : costaCompactifiedPotentialSup < s) (f : CostaTorusHaarL2) :
    ‖costaHaarJacobiContinuousResolventLinear s hs f‖ ≤
      costaHaarJacobiContinuousResolventBound s * ‖f‖ := by
  obtain ⟨u, hu, huf⟩ := costaHaarJacobiResolvent_solves s hs f
  have hTu : costaHaarJacobiClosedRealization u = s • (u : CostaTorusHaarL2) - f := by
    rw [← huf]
    module
  have hT : ‖costaHaarJacobiClosedRealization u‖ ≤ |s| * ‖(u : CostaTorusHaarL2)‖ + ‖f‖ := by
    rw [hTu]
    simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le (s • (u : CostaTorusHaarL2)) f
  have hU : ‖(u : CostaTorusHaarL2)‖ ≤ (s - costaCompactifiedPotentialSup)⁻¹ * ‖f‖ := by
    rw [hu]
    exact costaHaarJacobiResolvent_norm_bound s hs f
  have hA : 0 ≤ 1 + costaCompactifiedPotentialSup + |s| := by
    linarith [costaCompactifiedPotentialSup_nonneg, abs_nonneg s]
  change ‖costaClosedDomainContinuousRepresentative (costaHaarJacobiResolvent s hs f)‖ ≤ _
  rw [← hu]
  calc
    _ ≤ costaFourierContinuousEmbeddingConstant *
        ((1 + costaCompactifiedPotentialSup) * ‖(u : CostaTorusHaarL2)‖ +
          ‖costaHaarJacobiClosedRealization u‖) := costaClosedJacobiContinuousRepresentative_graph_bound u
    _ ≤ costaFourierContinuousEmbeddingConstant *
        (((1 + costaCompactifiedPotentialSup + |s|) * (s - costaCompactifiedPotentialSup)⁻¹ + 1) * ‖f‖) := by
      apply mul_le_mul_of_nonneg_left _ costaFourierContinuousEmbeddingConstant_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hU hA]
    _ = _ := by unfold costaHaarJacobiContinuousResolventBound; ring

def costaHaarJacobiContinuousResolvent (s : ℝ) (hs : costaCompactifiedPotentialSup < s) :
    CostaTorusHaarL2 →L[ℝ] C(CostaParameterTorus, ℝ) :=
  (costaHaarJacobiContinuousResolventLinear s hs).mkContinuous
    (costaHaarJacobiContinuousResolventBound s) (costaHaarJacobiContinuousResolventLinear_norm_bound s hs)


lemma costaHaarJacobiContinuousResolvent_toLp (s : ℝ) (hs : costaCompactifiedPotentialSup < s)
    (f : CostaTorusHaarL2) :
    costaContinuousToHaarL2 (costaHaarJacobiContinuousResolvent s hs f) =
      costaHaarJacobiResolvent s hs f := costaHaarJacobiResolvent_continuous_toLp s hs f

end SteklovLean.Costa
