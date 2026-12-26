module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.InvariantTorusSaddleScale
public import SteklovLean.Costa.SmoothLogCutoff

@[expose] public section

/-! # A global smooth cutoff for Costa index tests

The article's logarithmic cutoff is radial in a neighborhood of the Costa
saddle. The invariant saddle scale is globally smooth away from the saddle
and agrees with the actual ambient radius near it. Composing that scale with
the smoothed logarithmic profile gives a global smooth multiplier on the
actual Costa carrier, which preserves compact support of the index tests.
-/

noncomputable section

namespace SteklovLean.Costa

open Filter Manifold Set
open scoped ContDiff Topology

/-- A global extension of the smooth Costa index cutoff. It uses the
invariant saddle scale on the whole parameter torus and the article's smooth
logarithmic profile. Near the saddle this is the profile of the true ambient
radius. -/
def costaIndexGlobalSmoothLogCutoff (δ : ℝ) (q : costaRegularTorusOpen) : ℝ :=
  costaIndexSmoothLogCutoffProfile δ (costaInvariantTorusSaddleScale q.val)

/-- The global cutoff is smooth away from the saddle by composition. At the
saddle, its exact inner plateau and continuity of the invariant scale make it
locally constant. -/
theorem costaIndexGlobalSmoothLogCutoff_contMDiff
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (costaIndexGlobalSmoothLogCutoff δ) := by
  intro q
  by_cases hs : q.val = costaTorusProjection omega
  · have hzero : costaInvariantTorusSaddleScale q.val = 0 :=
      (costaInvariantTorusSaddleScale_zero_iff q.val).2 hs
    have hS : Continuous (fun p : costaRegularTorusOpen =>
        costaInvariantTorusSaddleScale p.val) :=
      costaInvariantTorusSaddleScale_continuous.comp continuous_subtype_val
    have hnear : ∀ᶠ p : costaRegularTorusOpen in 𝓝 q,
        costaInvariantTorusSaddleScale p.val < δ ^ 2 := by
      have htarget : Iio (δ ^ 2) ∈ 𝓝 (costaInvariantTorusSaddleScale q.val) := by
        rw [hzero]
        exact Iio_mem_nhds (sq_pos_of_pos hδ)
      exact hS.continuousAt.eventually htarget
    have hlocal : (fun p : costaRegularTorusOpen ↦ costaIndexGlobalSmoothLogCutoff δ p) =ᶠ[𝓝 q]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnear] with p hp
      exact costaIndexSmoothLogCutoffProfile_zero_of_le_inner δ hδ hδone hp.le
    exact (contMDiff_const.contMDiffAt.congr_of_eventuallyEq hlocal).contMDiffWithinAt
  · have hscale : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
        (fun p : costaRegularTorusOpen ↦ costaInvariantTorusSaddleScale p.val) q :=
      (costaInvariantTorusSaddleScale_contMDiffAt q.val hs).comp q
        contMDiff_subtype_val.contMDiffAt
    exact ((costaIndexSmoothLogCutoffProfile_contDiff δ hδ hδone).contMDiff.contMDiffAt.comp
      q hscale).contMDiffWithinAt

/-- The global cutoff has its exact zero plateau in the invariant saddle
scale. -/
theorem costaIndexGlobalSmoothLogCutoff_zero_of_inner
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) (q : costaRegularTorusOpen)
    (hq : costaInvariantTorusSaddleScale q.val ≤ δ ^ 2) :
    costaIndexGlobalSmoothLogCutoff δ q = 0 :=
  costaIndexSmoothLogCutoffProfile_zero_of_le_inner δ hδ hδone hq

/-- The global cutoff has its exact unit plateau outside the invariant saddle
scale radius δ. -/
theorem costaIndexGlobalSmoothLogCutoff_one_of_outer
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) (q : costaRegularTorusOpen)
    (hq : δ ≤ costaInvariantTorusSaddleScale q.val) :
    costaIndexGlobalSmoothLogCutoff δ q = 1 :=
  costaIndexSmoothLogCutoffProfile_one_of_outer_le δ hδ hδone hq

/-- The regular-carrier representative of the Costa saddle point. -/
def costaIndexSaddleRegularPoint : costaRegularTorusOpen :=
  ⟨costaTorusProjection omega,
    (mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters⟩

/-- The torus position norm, restricted to the regular carrier, is exactly
the norm of its true Euclidean Costa immersion. -/
lemma costaTorusPositionNorm_subtype_eq_euclideanMap (q : costaRegularTorusOpen) :
    costaTorusPositionNorm q.val = ‖costaEuclideanTorusMap q‖ := rfl


end SteklovLean.Costa


