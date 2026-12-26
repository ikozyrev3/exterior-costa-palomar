module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import SteklovLean.Costa.HalfSpaceReflection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa.HalfSpaceReflection
open Set Filter Topology
open scoped ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def extend (k : ℕ) (f : P → F) (x : P) := if 0 ≤ x.1 then f x else reflect k f x

theorem extend_upper (k : ℕ) (f : P → F) : EqOn (extend k f) f upper :=
  fun _ hx => ite_eq_left hx.1

theorem extend_lower (k : ℕ) (f : P → F) : EqOn (extend k f) (reflect k f) lower := by
  intro x hx
  unfold extend
  split
  · next h => exact (reflect_eq k f (le_antisymm hx.1 h)).symm
  · rfl

omit [NormedSpace ℝ F] in
theorem bound {f : P → F} {K : Set P} (hK : IsCompact K)
    (hf : ContinuousOn f upper) (hz : ∀ x ∈ upper, x ∉ K → f x = 0) :
    ∃ C, ∀ x ∈ upper, ‖f x‖ ≤ C := by
  have hc : IsClosed upper := isClosed_Ici.prod isClosed_univ
  obtain ⟨C,h⟩ := (hK.inter_right hc).exists_bound_of_continuousOn (hf.mono inter_subset_right)
  refine ⟨max C 0,fun x hx => ?_⟩
  by_cases hy : x ∈ K
  · exact (h x ⟨hy,hx⟩).trans (le_max_left _ _)
  · rw [hz x hx hy,norm_zero]
    exact le_max_right _ _

theorem deriv_zero {f : P → F} {K : Set P} (hK : IsCompact K)
    (hz : ∀ x ∈ upper, x ∉ K → f x = 0) :
    ∀ x ∈ upper, x ∉ K → fderivWithin ℝ f upper x = 0 := by
  intro x hx h
  have he : f =ᶠ[𝓝[upper] x] Function.const P (0:F) := by
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds h)] with y hy hy'
    exact hz y hy hy'
  rw [he.fderivWithin_eq (hz x hx h), fderivWithin_const]
  rfl

variable [CompleteSpace F]

theorem extend_deriv (k : ℕ) {f : P → F} {g : P → P →L[ℝ] F}
    (hd : ∀ x ∈ upper, HasFDerivWithinAt f (g x) upper x)
    (hg : ContinuousOn g upper) {C D : ℝ}
    (hb : ∀ x ∈ upper, ‖f x‖ ≤ C) (hb' : ∀ x ∈ upper, ‖g x‖ ≤ D) (x : P) :
    HasFDerivAt (extend k f)
      ((extend k g x).comp T + (extend (k+1) g x).comp N) x := by
  rw [← hasFDerivWithinAt_univ,show (univ : Set P) = upper ∪ lower by
    ext z
    simp [upper,lower,le_total]]
  apply HasFDerivWithinAt.union
  · by_cases hx : x ∈ upper
    · rw [extend_upper k g hx,extend_upper (k+1) g hx]
      have he : (g x).comp T + (g x).comp N = g x := by
        apply ContinuousLinearMap.ext
        intro w
        rw [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_add]
        simp [T,N]
      rw [he]
      exact (hd x hx).congr (extend_upper k f) (extend_upper k f hx)
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [(show IsClosed upper from isClosed_Ici.prod isClosed_univ).closure_eq]
  · by_cases hx : x ∈ lower
    · rw [extend_lower k g hx,extend_lower (k+1) g hx]
      exact (reflect_deriv k hd hg hb hb' hx).congr (extend_lower k f) (extend_lower k f hx)
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [(show IsClosed lower from isClosed_Iic.prod isClosed_univ).closure_eq]

/-- A smooth function with bounded support on the closed half-plane admits
a single smooth extension, simultaneously for every order. -/
theorem extend_smooth (k : ℕ) {f : P → F} {K : Set P} (hK : IsCompact K)
    (hf : ContDiffOn ℝ ∞ f upper) (hz : ∀ x ∈ upper, x ∉ K → f x = 0) :
    ContDiff ℝ ∞ (extend k f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F k
  all_goals
    have hu : UniqueDiffOn ℝ upper := (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
    let g := fderivWithin ℝ f upper
    have hg : ContDiffOn ℝ ∞ g upper := hf.fderivWithin hu (by simp)
    have hg0 := deriv_zero hK hz
    obtain ⟨C,hb⟩ := bound hK hf.continuousOn hz
    obtain ⟨D,hb'⟩ := bound hK hg.continuousOn hg0
    have hd := extend_deriv k (fun x hx => (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt)
      hg.continuousOn hb hb'
  case zero =>
    rw [Nat.cast_zero]
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
  case succ n ih _ _ _ =>
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
      rw [show fderiv ℝ (extend k f) = fun x =>
        (extend k g x).comp T + (extend (k+1) g x).comp N from funext fun x => (hd x).fderiv]
      exact ((ih k hg hg0).clm_comp contDiff_const).add ((ih (k+1) hg hg0).clm_comp contDiff_const)

open Metric in
/-- Local smooth extension on the closed half-plane, without support or
global derivative bounds on the original function. -/
theorem local_extension {f : P → F} {x : P}
    (hf : ∀ᶠ y in 𝓝[upper] x, ContDiffWithinAt ℝ ∞ f upper y) :
    ∃ g : P → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[upper] x] f := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp hf
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let u := fun y => b y • f y
  have hz (y : P) (hy : y ∉ closedBall x b.rOut) : u y = 0 := by
    have h : b.rOut < dist y x := lt_of_not_ge hy
    simp [u,b.zero_of_le_dist h.le]
  have hu : ContDiffOn ℝ ∞ u upper := by
    intro y hy
    by_cases h : y ∈ closedBall x b.rOut
    · have hball : y ∈ ball x r := mem_ball.mpr ((mem_closedBall.mp h).trans_lt
        (show b.rOut < r by dsimp [b]; linarith))
      exact b.contDiff.contDiffWithinAt.smul (hs ⟨hball,hy⟩)
    · apply (contDiffWithinAt_const (c := (0:F))).congr_of_eventuallyEq_of_mem _ hy
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds h)]
        with z hZ using hz z hZ
  refine ⟨extend 0 u,extend_smooth 0 (isCompact_closedBall x b.rOut) hu (fun y _ => hz y),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x b.rIn_pos)]
    with y hy hball
  rw [extend_upper 0 u hy]
  simp [u,b.one_of_mem_closedBall hball]

end SteklovLean.Costa.HalfSpaceReflection
