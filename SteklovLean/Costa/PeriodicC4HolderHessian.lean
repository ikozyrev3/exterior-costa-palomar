module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.CompactPotentialHolder

@[expose] public section

/-! Full Holder Hessians from genuine C4 periodic covers, and the regular Green remainder. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Manifold
open scoped Topology ContDiff NNReal

section Generic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def costaTorusCoverDerivative (f : C(CostaParameterTorus, F))
    (hf : ContDiff ℝ 1 (f ∘ costaTorusProjection)) : C(CostaParameterTorus, ℂ →L[ℝ] F) :=
  ⟨fun q ↦ fderiv ℝ (f ∘ costaTorusProjection) (Quotient.out q),
    costaPeriodic_continuous_out
      (costaPeriodic_fderiv (fun l z ↦ by simp only [Function.comp_apply, costaTorusProjection_add_period]))
      (hf.continuous_fderiv (by norm_num))⟩

lemma costaTorusCoverDerivative_lift (f : C(CostaParameterTorus, F))
    (hf : ContDiff ℝ 1 (f ∘ costaTorusProjection)) (z : ℂ) :
    costaTorusCoverDerivative f hf (costaTorusProjection z) = fderiv ℝ (f ∘ costaTorusProjection) z :=
  costaPeriodic_out_lift
    (costaPeriodic_fderiv (fun l z ↦ by simp only [Function.comp_apply, costaTorusProjection_add_period])) z

lemma costaTorus_C1_cover_lipschitz (f : C(CostaParameterTorus, F))
    (hf : ContDiff ℝ 1 (f ∘ costaTorusProjection)) :
    LipschitzWith ‖costaTorusCoverDerivative f hf‖₊ f := by
  apply costaTorus_lipschitz_of_cover
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · exact hf.differentiable one_ne_zero
  · intro z
    change ‖fderiv ℝ (f ∘ costaTorusProjection) z‖₊ ≤ _
    rw [← costaTorusCoverDerivative_lift f hf z]
    exact_mod_cast (costaTorusCoverDerivative f hf).norm_coe_le_norm (costaTorusProjection z)

lemma costaTorus_C1_cover_memHolder (f : C(CostaParameterTorus, F))
    (hf : ContDiff ℝ 1 (f ∘ costaTorusProjection)) (α : ℝ≥0) (hα : α ≤ 1) : MemHolder α f := by
  let C : ℝ≥0 := ‖costaTorusCoverDerivative f hf‖₊ + ‖f‖₊
  have hL : LipschitzWith C f := (costaTorus_C1_cover_lipschitz f hf).weaken
    (le_add_of_nonneg_right (by positivity))
  have hb (q : CostaParameterTorus) : ‖f q‖ ≤ (C : ℝ) :=
    (f.norm_coe_le_norm q).trans (by
      change ‖f‖ ≤ ‖costaTorusCoverDerivative f hf‖ + ‖f‖
      exact le_add_of_nonneg_left (norm_nonneg (costaTorusCoverDerivative f hf)))
  exact (compactLipschitz_holderWith f C hL hb α hα).memHolder
end Generic

lemma costaCompactC4_hessian_cover_contDiff (u : costaCompactC2ScalarDomain)
    (hu : ContDiff ℝ 4 (u.val ∘ costaTorusProjection)) :
    ContDiff ℝ 2 ((costaCompactC2Hessian u) ∘ costaTorusProjection) := by
  have h := (hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have he : ((costaCompactC2Hessian u) ∘ costaTorusProjection) =
      fderiv ℝ (fderiv ℝ (u.val ∘ costaTorusProjection)) := funext (costaCompactC2Hessian_lift u)
  rw [he]
  exact h

set_option backward.isDefEq.respectTransparency false in
lemma costaCompactC4_hessian_memHolder (u : costaCompactC2ScalarDomain)
    (hu : ContDiff ℝ 4 (u.val ∘ costaTorusProjection)) (α : ℝ≥0) (hα : α ≤ 1) :
    MemHolder α (costaCompactC2Hessian u) := by
  have hc : ContDiff ℝ 1 ((costaCompactC2Hessian u) ∘ costaTorusProjection) :=
    (costaCompactC4_hessian_cover_contDiff u hu).of_le (by norm_num)
  convert! costaTorus_C1_cover_memHolder (costaCompactC2Hessian u) hc α hα using 1


end SteklovLean.Costa
