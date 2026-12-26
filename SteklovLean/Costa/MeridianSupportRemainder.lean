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
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.UniformBoundaryGradientTrace

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Bundle Topology Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
lemma scalar_eval_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (v : E) : ‖f v‖ ≤ ‖f‖ * ‖v‖ := f.le_opNorm _


/-- Pass from the flat arclength derivative to differences measured in
the torus distance, uniformly on the shrinking physical frontier. -/
theorem costaBoundary_arclength_to_lipschitz (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      let := costaPhysicalBoundaryChartedSpace H ε hε hat
      ∀ (f : CostaPhysicalHoleBoundary ε → ℝ) (M : ℝ), 0 ≤ M →
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f →
        (∀ p, ε * |costaBoundaryArclengthDerivative H ε hε hn f p| ≤ M) →
        ∀ p r, ε * ‖f p - f r‖ ≤ Real.pi ^ 2 * M * dist p r := by
  obtain ⟨δ,hδ,h⟩ := costaFrontier_speed_chord H
  refine ⟨δ,hδ,?_⟩
  intro ε hε he hn hat inst f M hM hf hb p r
  let := costaPhysicalBoundary_isManifold H ε hε hat
  let := costaBoundaryFlatRiemannianBundle H ε hε hat
  obtain ⟨z,hz,hs,hfront,hpair⟩ := h ε hε he
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  have hq (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s :=
    (contMDiffAt_costaPhysicalHoleFrontierCurve H ε hε hat z hz hfront s).mdifferentiableAt
      (by simp)
  have hg (s : ℝ) := (hf (q s)).mdifferentiableAt (by norm_num)
  have hd : Differentiable ℝ (f ∘ q) := fun s =>
    mdifferentiableAt_iff_differentiableAt.mp ((hg s).comp s (hq s))
  have hder (s : ℝ) : ‖deriv (f ∘ q) s‖ ≤ M := by
    have hh : deriv (f ∘ q) s = mvfderiv 𝓘(ℝ, ℝ) f (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) := by
      refine Eq.trans ?_ (mvfderiv_comp_apply (f := q) s (hg s) (hq s) (1 : ℝ))
      rw [mvfderiv,mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := f ∘ q) (x := s)).symm
    rw [hh]
    refine (scalar_eval_bound (E := TangentSpace 𝓘(ℝ, ℝ) (q s)) (mvfderiv 𝓘(ℝ, ℝ) f (q s)) _).trans ?_
    have hv : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1‖ ≤ ε :=
      (costaPhysicalHoleFrontierCurve_speed_eq_lift_deriv_norm H ε hε hat z hz hfront s).le.trans
        (hs s)
    refine (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_
    rw [mul_comm,← abs_costaBoundaryArclengthDerivative H ε hε hn]
    exact hb _
  have hl : LipschitzWith (⟨M,hM⟩ : NNReal) (f ∘ q) :=
    lipschitzWith_of_nnnorm_fderiv_le hd (fun s => by
      apply NNReal.coe_le_coe.mp
      change ‖fderiv ℝ (f ∘ q) s‖ ≤ M
      rw [← norm_deriv_eq_norm_fderiv]
      exact hder s)
  obtain ⟨x,y,rfl,rfl,hxy⟩ := hpair p r
  have hv : ‖f (q x) - f (q y)‖ ≤ M * |x-y| := hl.norm_sub_le x y
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hxy
  exact (mul_le_mul_of_nonneg_left hv hε.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left hxy hM])


end SteklovLean.Costa
