module

public import SteklovLean.Costa.HaarLaplacianRealization

@[expose] public section

/-! Positive shifts of the actual closed flat Laplacian are onto actual
Haar L2, by closed range and actual trigonometric density. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology NNReal RealInnerProductSpace

def linearPMapShiftGraphMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (s : ℝ) : T.graph →L[ℝ] H :=
  (s • ContinuousLinearMap.fst ℝ H H - ContinuousLinearMap.snd ℝ H H).comp T.graph.subtypeL

lemma linearPMapShiftGraphMap_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (s δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ u : T.domain, δ * ‖(u : H)‖ ≤ ‖s • (u : H) - T u‖)
    (p : T.graph) :
    ‖p‖ ≤ max δ⁻¹ (|s| * δ⁻¹ + 1) * ‖linearPMapShiftGraphMap T s p‖ := by
  obtain ⟨u, hu⟩ := (T.mem_graph_iff').mp p.property
  have hM : linearPMapShiftGraphMap T s p = s • (u : H) - T u := by
    change s • p.val.1 - p.val.2 = _
    rw [← hu]
  have hN : ‖p‖ = max ‖(u : H)‖ ‖T u‖ := by
    change ‖p.val‖ = _
    rw [← hu, Prod.norm_def]
  have hU : ‖(u : H)‖ ≤ δ⁻¹ * ‖s • (u : H) - T u‖ := by
    have hh : ‖(u : H)‖ ≤ ‖s • (u : H) - T u‖ / δ :=
      (le_div_iff₀ hδ).mpr (by nlinarith [hbound u])
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hT : ‖T u‖ ≤ (|s| * δ⁻¹ + 1) * ‖s • (u : H) - T u‖ := by
    calc
      _ = ‖s • (u : H) - (s • (u : H) - T u)‖ := by congr 1; module
      _ ≤ ‖s • (u : H)‖ + ‖s • (u : H) - T u‖ := norm_sub_le _ _
      _ = |s| * ‖(u : H)‖ + ‖s • (u : H) - T u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hU (abs_nonneg s)]
  rw [hN, hM, max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact max_le_max hU hT

lemma linearPMapShiftGraphMap_antilipschitz
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (s δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ u : T.domain, δ * ‖(u : H)‖ ≤ ‖s • (u : H) - T u‖) :
    ∃ K : ℝ≥0, AntilipschitzWith K (linearPMapShiftGraphMap T s) := by
  have hK : 0 ≤ max δ⁻¹ (|s| * δ⁻¹ + 1) :=
    le_trans (inv_nonneg.mpr hδ.le) (le_max_left _ _)
  exact ⟨⟨_, hK⟩, (linearPMapShiftGraphMap T s).antilipschitz_of_bound
    (linearPMapShiftGraphMap_bound T s δ hδ hbound)⟩

lemma linearPMapShiftGraphMap_closedRange
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (T : H →ₗ.[ℝ] H) (hT : T.IsClosed) (s δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ u : T.domain, δ * ‖(u : H)‖ ≤ ‖s • (u : H) - T u‖) :
    IsClosed (Set.range (linearPMapShiftGraphMap T s)) := by
  let : CompleteSpace T.graph := hT.completeSpace_coe
  obtain ⟨_, h⟩ := linearPMapShiftGraphMap_antilipschitz T s δ hδ hbound
  exact h.isClosed_range (linearPMapShiftGraphMap T s).uniformContinuous

lemma costaHaarLaplacianClosedRealization_shift_norm_bound (s : ℝ)
    (x : costaHaarLaplacianClosedRealization.domain) :
    s * ‖(x : CostaTorusHaarL2)‖ ≤
      ‖s • (x : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization x‖ := by
  have hq := costaHaarLaplacianClosedRealization_quadratic_nonpos x
  have hi := real_inner_le_norm
    (s • (x : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization x) (x : CostaTorusHaarL2)
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
  have hh : (s * ‖(x : CostaTorusHaarL2)‖) * ‖(x : CostaTorusHaarL2)‖ ≤
      ‖s • (x : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization x‖ * ‖(x : CostaTorusHaarL2)‖ := by
    nlinarith
  by_cases hz : ‖(x : CostaTorusHaarL2)‖ = 0
  · rw [hz, mul_zero]
    exact norm_nonneg _
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hh

abbrev costaHaarLaplacianShiftGraphMap (s : ℝ) :
    costaHaarLaplacianClosedRealization.graph →L[ℝ] CostaTorusHaarL2 :=
  linearPMapShiftGraphMap costaHaarLaplacianClosedRealization s

lemma costaHaarLaplacianShiftGraphMap_closedRange (s : ℝ) (hs : 0 < s) :
    IsClosed (Set.range (costaHaarLaplacianShiftGraphMap s)) :=
  linearPMapShiftGraphMap_closedRange costaHaarLaplacianClosedRealization
    costaHaarLaplacianClosedRealization_isClosed s s hs
    (costaHaarLaplacianClosedRealization_shift_norm_bound s)

lemma costaHaarLaplacianShiftGraphMap_injective (s : ℝ) (hs : 0 < s) :
    Function.Injective (costaHaarLaplacianShiftGraphMap s) := by
  obtain ⟨_, h⟩ := linearPMapShiftGraphMap_antilipschitz costaHaarLaplacianClosedRealization s s hs
    (costaHaarLaplacianClosedRealization_shift_norm_bound s)
  exact h.injective

lemma costaHaarLaplacianShiftGraphMap_surjective (s : ℝ) (hs : 0 < s) :
    Function.Surjective (costaHaarLaplacianShiftGraphMap s) := by
  have hsub : Set.range (costaCompactShiftedLaplacianHaarL2 s) ⊆
      Set.range (costaHaarLaplacianShiftGraphMap s) := by
    rintro f ⟨u, rfl⟩
    exact ⟨⟨(costaCompactC2ToHaarL2 u, costaCompactLaplacianHaarL2Operator u),
      costaHaarLaplacianClosedRealization_graph_contains_C2 u⟩, rfl⟩
  intro f
  have hd := (costaCompactShiftedLaplacianHaarL2_denseRange s hs).mono hsub f
  rw [(costaHaarLaplacianShiftGraphMap_closedRange s hs).closure_eq] at hd
  exact hd


instance costaHaarLaplacianGraphComplete : CompleteSpace costaHaarLaplacianClosedRealization.graph :=
  costaHaarLaplacianClosedRealization_isClosed.completeSpace_coe

def costaHaarLaplacianShiftGraphEquiv (s : ℝ) (hs : 0 < s) :
    costaHaarLaplacianClosedRealization.graph ≃L[ℝ] CostaTorusHaarL2 :=
  ContinuousLinearEquiv.ofBijective (costaHaarLaplacianShiftGraphMap s)
    (LinearMap.ker_eq_bot.mpr (costaHaarLaplacianShiftGraphMap_injective s hs))
    (LinearMap.range_eq_top.mpr (costaHaarLaplacianShiftGraphMap_surjective s hs))

def costaHaarLaplacianResolvent (s : ℝ) (hs : 0 < s) : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  (ContinuousLinearMap.fst ℝ CostaTorusHaarL2 CostaTorusHaarL2).comp
    (costaHaarLaplacianClosedRealization.graph.subtypeL.comp
      (costaHaarLaplacianShiftGraphEquiv s hs).symm.toContinuousLinearMap)

lemma costaHaarLaplacianResolvent_solves (s : ℝ) (hs : 0 < s) (f : CostaTorusHaarL2) :
    ∃ u : costaHaarLaplacianClosedRealization.domain,
      (u : CostaTorusHaarL2) = costaHaarLaplacianResolvent s hs f ∧
        s • (u : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization u = f := by
  let p := (costaHaarLaplacianShiftGraphEquiv s hs).symm f
  obtain ⟨u, hu⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp p.property
  have hp : costaHaarLaplacianShiftGraphMap s p = f :=
    (costaHaarLaplacianShiftGraphEquiv s hs).apply_symm_apply f
  refine ⟨u, ?_, ?_⟩
  · change (u : CostaTorusHaarL2) = p.val.1
    exact congrArg Prod.fst hu
  · change s • p.val.1 - p.val.2 = f at hp
    rw [← hu] at hp
    exact hp

lemma costaHaarLaplacianResolvent_graphMap (s : ℝ) (hs : 0 < s)
    (p : costaHaarLaplacianClosedRealization.graph) :
    costaHaarLaplacianResolvent s hs (costaHaarLaplacianShiftGraphMap s p) = p.val.1 := by
  change ((costaHaarLaplacianShiftGraphEquiv s hs).symm
    (costaHaarLaplacianShiftGraphMap s p)).val.1 = _
  have he : costaHaarLaplacianShiftGraphMap s p = costaHaarLaplacianShiftGraphEquiv s hs p := rfl
  rw [he, ContinuousLinearEquiv.symm_apply_apply]

lemma costaHaarLaplacianResolvent_norm_bound (s : ℝ) (hs : 0 < s) (f : CostaTorusHaarL2) :
    ‖costaHaarLaplacianResolvent s hs f‖ ≤ s⁻¹ * ‖f‖ := by
  obtain ⟨u, hu, hsol⟩ := costaHaarLaplacianResolvent_solves s hs f
  have h := costaHaarLaplacianClosedRealization_shift_norm_bound s u
  rw [hsol, hu] at h
  have hh : ‖costaHaarLaplacianResolvent s hs f‖ ≤ ‖f‖ / s :=
    (le_div_iff₀ hs).mpr (by nlinarith)
  simpa only [div_eq_mul_inv, mul_comm] using hh

lemma costaHaarLaplacianResolvent_opNorm_bound (s : ℝ) (hs : 0 < s) :
    ‖costaHaarLaplacianResolvent s hs‖ ≤ s⁻¹ :=
  (costaHaarLaplacianResolvent s hs).opNorm_le_bound
    (inv_nonneg.mpr hs.le) (costaHaarLaplacianResolvent_norm_bound s hs)

lemma costaHaarLaplacianResolvent_fourierCosine (s : ℝ) (hs : 0 < s) (n : Fin 2 → ℤ) :
    costaHaarLaplacianResolvent s hs (costaHaarFourierCosine n) =
      (s + costaFourierLaplacianEigenvalue n)⁻¹ • costaHaarFourierCosine n := by
  have h := costaHaarLaplacianResolvent_graphMap s hs
    ⟨_, costaHaarLaplacianClosedRealization_fourierCosine_graph n⟩
  have he : costaHaarLaplacianShiftGraphMap s
      ⟨_, costaHaarLaplacianClosedRealization_fourierCosine_graph n⟩ =
      (s + costaFourierLaplacianEigenvalue n) • costaHaarFourierCosine n := by
    change s • costaHaarFourierCosine n -
      (-costaFourierLaplacianEigenvalue n • costaHaarFourierCosine n) = _
    module
  rw [he, map_smul] at h
  have hh := congrArg (fun v ↦ (s + costaFourierLaplacianEigenvalue n)⁻¹ • v) h
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg hs
    (costaFourierLaplacianEigenvalue_nonneg n))), one_smul] using hh

lemma costaHaarLaplacianResolvent_fourierSine (s : ℝ) (hs : 0 < s) (n : Fin 2 → ℤ) :
    costaHaarLaplacianResolvent s hs (costaHaarFourierSine n) =
      (s + costaFourierLaplacianEigenvalue n)⁻¹ • costaHaarFourierSine n := by
  have h := costaHaarLaplacianResolvent_graphMap s hs
    ⟨_, costaHaarLaplacianClosedRealization_fourierSine_graph n⟩
  have he : costaHaarLaplacianShiftGraphMap s
      ⟨_, costaHaarLaplacianClosedRealization_fourierSine_graph n⟩ =
      (s + costaFourierLaplacianEigenvalue n) • costaHaarFourierSine n := by
    change s • costaHaarFourierSine n -
      (-costaFourierLaplacianEigenvalue n • costaHaarFourierSine n) = _
    module
  rw [he, map_smul] at h
  have hh := congrArg (fun v ↦ (s + costaFourierLaplacianEigenvalue n)⁻¹ • v) h
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg hs
    (costaFourierLaplacianEigenvalue_nonneg n))), one_smul] using hh

end SteklovLean.Costa
