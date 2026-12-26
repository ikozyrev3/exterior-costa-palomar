module

public import Mathlib.Analysis.Calculus.Implicit
public import SteklovLean.Costa.PhysicalHoleFrontier

@[expose] public section

/-! Smooth local coordinates for actual noncritical Costa position levels.
The first coordinate is the genuine physical norm, not a model radius. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology ContDiff


lemma complex_scalar_regular_level_kernel_finrank {f : ℂ → ℝ} {z : ℂ}
    (hD : fderiv ℝ f z ≠ 0) : Module.finrank ℝ (fderiv ℝ f z).ker = 1 := by
  have hL : (fderiv ℝ f z).toLinearMap ≠ 0 := by
    intro he
    apply hD
    ext v
    change (fderiv ℝ f z).toLinearMap v = 0
    rw [he]
    rfl
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL
  norm_num at h ⊢
  omega

abbrev CostaPositionLevelChartAt (z : ℂ) :=
  OpenPartialHomeomorph ℂ (ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker)

lemma costaPositionLevelChart_side_germ
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaPhysicalHoleFrontierRadius hHM) (z : ℂ)
    (hz : z ∈ costaRegularParameters) (e : CostaPositionLevelChartAt z)
    (he : ∀ w, (e w).1 = ‖costaEuclideanCover w‖) :
    ∀ᶠ w in 𝓝 z,
      (costaTorusProjection w ∈ frontier (costaPhysicalHoleDomain ε) ↔ (e w).1 = ε) ∧
      (costaTorusProjection w ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (e w).1) := by
  have hreg : ∀ᶠ w in 𝓝 z, w ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds hz
  filter_upwards [hreg] with w hw
  have hr := (mem_costaRegularTorusDomain w).mpr hw
  have hn := costaTorusPositionNorm_coe hw
  constructor
  · rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hερ, he w]
    constructor
    · intro h
      exact hn.symm.trans h.2
    · intro h
      exact ⟨hr, hn.trans h⟩
  · rw [he w]
    have hd := costaPhysicalHoleDomain_regular_iff hHM ε
      (hερ.trans_le (costaPhysicalHoleFrontierRadius_le hHM))
      ⟨costaTorusProjection w, hr⟩
    change costaTorusProjection w ∈ costaPhysicalHoleDomain ε ↔
      ε ≤ ‖costaEuclideanTorusMap ⟨(w : CostaParameterTorus), hr⟩‖ at hd
    rwa [costaEuclideanTorusMap_lift hw] at hd


end SteklovLean.Costa
