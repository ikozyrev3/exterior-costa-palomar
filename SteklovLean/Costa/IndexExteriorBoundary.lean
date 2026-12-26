module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.ArticleRobinBoundaryCoverage

@[expose] public section

/-! The boundary level of the canonical exterior and the article circle. -/
noncomputable section
namespace SteklovLean.Costa
open Set
open scoped Topology

/-- The boundary level in the regular parameter carrier. -/
abbrev CostaExteriorBoundaryLevel (ε : ℝ) :=
  {q : costaRegularTorusOpen // ‖costaEuclideanTorusMap q‖ = ε}

/-- The physical frontier and the regular parameter level carry the same
subspace topology. -/
def costaExteriorBoundaryLevelHomeomorph
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaPhysicalHoleFrontierRadius hHM) :
    CostaExteriorBoundaryLevel ε ≃ₜ CostaPhysicalHoleBoundary ε := by
  have hf := costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hερ
  have hn (q : costaRegularTorusOpen) :
      costaTorusPositionNorm q.val = ‖costaEuclideanTorusMap q‖ := rfl
  have hf' (q : CostaParameterTorus) :
      q ∈ frontier (costaPhysicalHoleDomain ε) ↔
        q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q = ε := by
    rw [hf]
    rfl
  let f : CostaExteriorBoundaryLevel ε → CostaPhysicalHoleBoundary ε :=
    fun q => ⟨q.val.val, (hf' _).2 ⟨q.val.property, (hn q.val).trans q.property⟩⟩
  let g : CostaPhysicalHoleBoundary ε → CostaExteriorBoundaryLevel ε :=
    fun q => ⟨⟨q.val, ((hf' _).1 q.property).1⟩, (hn ⟨q.val, ((hf' _).1 q.property).1⟩).symm.trans
      ((hf' _).1 q.property).2⟩
  exact
    { toFun := f
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.subtype_mk (fun q => ((hf' _).1 q.property).1))).subtype_mk _ }

/-- The level is a topological circle for all sufficiently small radii. -/
theorem costaExteriorBoundaryLevel_circle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Nonempty (AddCircle (2 * Real.pi) ≃ₜ CostaExteriorBoundaryLevel ε) := by
  obtain ⟨r, hr, hb⟩ := costaPhysicalHoleBoundary_global_article_circle_homeomorph hHM
  refine ⟨min r (costaPhysicalHoleFrontierRadius hHM),
    lt_min hr (costaPhysicalHoleFrontierRadius_pos hHM), ?_⟩
  intro ε hε hερ
  obtain ⟨_, _, _, _, _, _, e, _⟩ := hb ε hε (hερ.trans_le (min_le_left _ _))
  exact ⟨e.trans (costaExteriorBoundaryLevelHomeomorph hHM ε hε
    (hερ.trans_le (min_le_right _ _))).symm⟩

end SteklovLean.Costa
