module

public import SteklovLean.Costa.CenteredLaplacianResolvent

@[expose] public section

/-! A genuine bounded normalized inverse for the actual closed flat Laplacian. -/
noncomputable section
namespace SteklovLean.Costa

lemma costaCenteredLaplacianResolvent_one_sub_isUnit : IsUnit (1 - costaCenteredLaplacianResolvent) :=
  isUnit_one_sub_of_norm_lt_one costaCenteredLaplacianResolvent_norm_lt_one

def costaPoissonNeumannEquiv : CostaTorusHaarL2 ≃L[ℝ] CostaTorusHaarL2 :=
  ContinuousLinearEquiv.ofBijective (1 - costaCenteredLaplacianResolvent)
    (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp
      costaCenteredLaplacianResolvent_one_sub_isUnit).injective)
    (LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp
      costaCenteredLaplacianResolvent_one_sub_isUnit).surjective)

def costaMeanZeroPoissonInverse : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  costaPoissonNeumannEquiv.symm.toContinuousLinearMap.comp (-costaCenteredLaplacianResolvent)

lemma costaMeanZeroPoissonInverse_equation (f : CostaTorusHaarL2) :
    costaMeanZeroPoissonInverse f - costaCenteredLaplacianResolvent (costaMeanZeroPoissonInverse f) =
      -costaCenteredLaplacianResolvent f := costaPoissonNeumannEquiv.apply_symm_apply _

lemma costaMeanZeroPoissonInverse_mean (f : CostaTorusHaarL2) :
    costaHaarMean (costaMeanZeroPoissonInverse f) = 0 := by
  have h := congrArg costaHaarMean (costaMeanZeroPoissonInverse_equation f)
  rw [map_sub, costaCenteredLaplacianResolvent_mean_zero, map_neg,
    costaCenteredLaplacianResolvent_mean_zero, sub_zero, neg_zero] at h
  exact h


lemma costaMeanZeroPoissonInverse_closed_graph (f : CostaTorusHaarL2) :
    (costaMeanZeroPoissonInverse f, costaHaarMeanZeroProjection f) ∈
      costaHaarLaplacianClosedRealization.graph := by
  let v := costaMeanZeroPoissonInverse f
  have hZv : costaHaarConstantProjection v = 0 := by
    rw [costaHaarConstantProjection_apply, costaMeanZeroPoissonInverse_mean, zero_smul]
  have hEq := costaMeanZeroPoissonInverse_equation f
  change v - (costaLaplacianUnitResolvent v - costaHaarConstantProjection v) =
    -(costaLaplacianUnitResolvent f - costaHaarConstantProjection f) at hEq
  rw [hZv, sub_zero] at hEq
  have he := sub_eq_iff_eq_add.mp hEq
  have hre : costaLaplacianUnitResolvent (v - f) = v - costaHaarConstantProjection f := by
    rw [map_sub]
    calc
      _ = (-(costaLaplacianUnitResolvent f - costaHaarConstantProjection f) +
          costaLaplacianUnitResolvent v) - costaHaarConstantProjection f := by module
      _ = _ := by rw [← he]
  obtain ⟨w, hw, hsol⟩ := costaHaarLaplacianResolvent_solves 1 zero_lt_one (v - f)
  have hwu : (w : CostaTorusHaarL2) = v - costaHaarConstantProjection f := hw.trans hre
  have hx : (w : CostaTorusHaarL2) - costaHaarLaplacianClosedRealization w = v - f := by
    simpa only [one_smul] using hsol
  have hDw : costaHaarLaplacianClosedRealization w = f - costaHaarConstantProjection f := by
    have hd : costaHaarLaplacianClosedRealization w = (w : CostaTorusHaarL2) - (v - f) := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp hx).symm
    rw [hd, hwu]
    module
  have hZ : (costaHaarConstantProjection f, 0) ∈ costaHaarLaplacianClosedRealization.graph :=
    (costaClosedLaplacian_kernel_iff_constant_projection _).mpr (costaHaarConstantProjection_idempotent f).symm
  have hg := costaHaarLaplacianClosedRealization.graph.add_mem
    (costaHaarLaplacianClosedRealization.mem_graph w) hZ
  have hp : ((w : CostaTorusHaarL2) + costaHaarConstantProjection f,
      costaHaarLaplacianClosedRealization w + 0) =
      (costaMeanZeroPoissonInverse f, costaHaarMeanZeroProjection f) := by
    apply Prod.ext
    · rw [hwu]; module
    · rw [hDw, add_zero]; rfl
  exact hp ▸ hg


lemma costaHaarMeanZeroProjection_fixed (f : CostaTorusHaarL2) (hf : costaHaarMean f = 0) :
    costaHaarMeanZeroProjection f = f := by
  change f - costaHaarConstantProjection f = f
  rw [costaHaarConstantProjection_apply, hf, zero_smul, sub_zero]

lemma costaMeanZeroPoissonInverse_solves (f : CostaTorusHaarL2) (hf : costaHaarMean f = 0) :
    (costaMeanZeroPoissonInverse f, f) ∈ costaHaarLaplacianClosedRealization.graph := by
  have hg := costaMeanZeroPoissonInverse_closed_graph f
  exact (congrArg (fun g : CostaTorusHaarL2 ↦
    (costaMeanZeroPoissonInverse f, g) ∈ costaHaarLaplacianClosedRealization.graph)
      (costaHaarMeanZeroProjection_fixed f hf)).mp hg


lemma costaMeanZeroPoissonInverse_fourier (f : CostaTorusHaarL2) (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    -(costaFourierLaplacianEigenvalue n : ℂ) *
      costaRealHaarFourierCoefficients (costaMeanZeroPoissonInverse f) n =
        costaRealHaarFourierCoefficients f n := by
  have h := (costaHaarLaplacianClosed_mem_graph_iff_fourier _ _).mp
    (costaMeanZeroPoissonInverse_closed_graph f) n
  rw [costaHaarMeanZeroProjection_fourier, if_neg hn] at h
  exact h.symm


end SteklovLean.Costa
