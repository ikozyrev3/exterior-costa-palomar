module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.GraphMeanCurvatureJetVariation
public import SteklovLean.Costa.Statement.ChallengeBackground

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set CostaChallenge
open scoped Topology ContDiff

/-- Uniform difference estimate along fibers of a compact family. No
convexity of the parameter set or global differentiability is needed. -/
theorem compactFiber_taylor_difference
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set ℂ) (hs : IsCompact S) (F : ℂ × E → ℝ)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 F (z,0)) :
    ∃ r > 0, ∃ C ≥ 0, ∀ z ∈ S, ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖costaFirstOrderRemainder (fun j => F (z,j)) 0 y -
        costaFirstOrderRemainder (fun j => F (z,j)) 0 x‖ ≤
        C * max ‖x‖ ‖y‖ * ‖y - x‖ := by
  let A := S ×ˢ ({0} : Set E)
  have ha : IsCompact A := hs.prod isCompact_singleton
  let U := {p | ContDiffAt ℝ 2 F p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 2 F p from hp).eventually (by norm_num)
  have hsub : A ⊆ U := by
    rintro ⟨z,j⟩ ⟨hz,hj⟩
    change j = 0 at hj
    subst j
    exact hf z hz
  obtain ⟨r, hr, hru⟩ := ha.exists_cthickening_subset_open ho hsub
  have hl : LocallyLipschitzOn (cthickening r A) (fderiv ℝ F) := by
    intro p hp
    have h : ContDiffAt ℝ 2 F p := hru hp
    obtain ⟨L,T,hT,hL⟩ := (h.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact ha.cthickening
  refine ⟨r,hr,L,L.coe_nonneg,?_⟩
  intro z hz x y hx hy
  let R := max ‖x‖ ‖y‖
  let a : ℂ × E := (z,0)
  have hR : R ≤ r := max_le hx hy
  have h0 : 0 ≤ R := le_trans (norm_nonneg x) (le_max_left _ _)
  have hm (p : ℂ × E) (hp : p ∈ closedBall a R) : p ∈ cthickening r A :=
    mem_cthickening_of_dist_le p a r A ⟨hz,rfl⟩ ((mem_closedBall.mp hp).trans hR)
  have hb := mem_closedBall_self (x := a) h0
  have h := costaFirstOrderRemainder_difference_bound (closedBall a R)
    (convex_closedBall a R) F a (z,x) (z,y) hb
    (by simp [mem_closedBall,a,Prod.dist_eq,R])
    (by simp [mem_closedBall,a,Prod.dist_eq,R])
    L R L.coe_nonneg (fun p hp => by simpa [dist_eq_norm] using mem_closedBall.mp hp)
    (fun p hp => (show ContDiffAt ℝ 2 F p from hru (hm p hp)).differentiableAt (by norm_num))
    (fun p hp => hL.norm_sub_le (hm p hp) (hm a hb))
  have hd := (((hf z hz).differentiableAt (by norm_num)).hasFDerivAt.comp (0 : E)
    ((hasFDerivAt_const (𝕜 := ℝ) z (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) 0))).fderiv
  change fderiv ℝ (fun j => F (z,j)) 0 = _ at hd
  unfold costaFirstOrderRemainder
  rw [hd]
  simpa [costaFirstOrderRemainder,a,Prod.norm_def,R] using h

open InnerProductSpace Laplacian

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

end SteklovLean.Costa
