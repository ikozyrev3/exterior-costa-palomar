module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic

@[expose] public section

/-! Real inner-product Laplacian rule with explicit C2 hypotheses. -/
noncomputable section
namespace SteklovLean.Costa
open Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

lemma inner_fderiv_direction
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F G : E → V} {x : E} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) (v : E) :
    fderiv ℝ (fun y ↦ inner ℝ (F y) (G y)) x v =
      inner ℝ (fderiv ℝ F x v) (G x) + inner ℝ (F x) (fderiv ℝ G x v) := by
  have h := hF.hasFDerivAt.inner ℝ hG.hasFDerivAt
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, add_comm] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h.fderiv

lemma c2_second_direction_readout
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E → V} {x : E} (hF : ContDiffAt ℝ 2 F x) (v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ F y v) x v = fderiv ℝ (fderiv ℝ F) x v v := by
  have hD := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hD (differentiableAt_const v)]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma inner_second_fderiv_direction
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F G : E → V} {x : E} (hF : ContDiffAt ℝ 2 F x)
    (hG : ContDiffAt ℝ 2 G x) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ inner ℝ (F y) (G y))) x v v =
      inner ℝ (fderiv ℝ (fderiv ℝ F) x v v) (G x) +
      2 * inner ℝ (fderiv ℝ F x v) (fderiv ℝ G x v) +
      inner ℝ (F x) (fderiv ℝ (fderiv ℝ G) x v v) := by
  have hf := hF.differentiableAt (by norm_num)
  have hg := hG.differentiableAt (by norm_num)
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDG := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hFv := hDF.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hGv := hDG.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hp := (hFv.inner ℝ hg.hasFDerivAt).add (hf.hasFDerivAt.inner ℝ hGv)
  have he : (fun y ↦ fderiv ℝ (fun t ↦ inner ℝ (F t) (G t)) y v) =ᶠ[𝓝 x]
      (fun y ↦ inner ℝ (fderiv ℝ F y v) (G y) + inner ℝ (F y) (fderiv ℝ G y v)) := by
    filter_upwards [hF.eventually (by norm_num), hG.eventually (by norm_num)] with y hyF hyG
    exact inner_fderiv_direction (hyF.differentiableAt (by norm_num))
      (hyG.differentiableAt (by norm_num)) v
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hp.fderiv
  change (fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ F y v) (G y) +
    inner ℝ (F y) (fderiv ℝ G y v)) x) v = _ at hv
  rw [← he.fderiv_eq, c2_second_direction_readout (hF.inner ℝ hG) v] at hv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at hv
  linarith

lemma complex_inner_laplacian_product
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F G : ℂ → V} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z) :
    laplacian (fun y ↦ inner ℝ (F y) (G y)) z =
      inner ℝ (laplacian F z) (G z) +
      2 * (inner ℝ (fderiv ℝ F z 1) (fderiv ℝ G z 1) +
        inner ℝ (fderiv ℝ F z Complex.I) (fderiv ℝ G z Complex.I)) +
      inner ℝ (F z) (laplacian G z) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left, inner_add_right]
  rw [inner_second_fderiv_direction hF hG 1, inner_second_fderiv_direction hF hG Complex.I]
  ring

end SteklovLean.Costa
