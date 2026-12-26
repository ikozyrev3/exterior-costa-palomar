module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

noncomputable section
open Set Function Filter Manifold Bundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.ConformalCovectorEnergy

/-- The squared dual norm transforms by the actual forward conformal factor. -/
theorem norm_comp_sq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (L : V →L[ℝ] W) (hs : Function.Surjective L) {c : ℝ} (hc : 0 < c)
    (hm : ∀ v w, inner ℝ (L v) (L w) = c * inner ℝ v w) (q : W →L[ℝ] ℝ) :
    ‖q.comp L‖ ^ 2 = c * ‖q‖ ^ 2 := by
  let g := (InnerProductSpace.toDual ℝ V).symm (q.comp L)
  let h := (InnerProductSpace.toDual ℝ W).symm q
  have he : L g = c • h := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v, rfl⟩ := hs w
    rw [hm, real_inner_smul_left]
    congr 1
    change inner ℝ ((InnerProductSpace.toDual ℝ V).symm (q.comp L)) v =
      inner ℝ ((InnerProductSpace.toDual ℝ W).symm q) (L v)
    simp only [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  have hn : c * ‖q.comp L‖ ^ 2 = c * (c * ‖q‖ ^ 2) := by
    calc
      c * ‖q.comp L‖ ^ 2 = inner ℝ (L g) (L g) := by
        rw [hm, real_inner_self_eq_norm_sq]
        simp only [g, LinearIsometryEquiv.norm_map]
      _ = c * (c * ‖q‖ ^ 2) := by
        rw [he, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        simp only [h, LinearIsometryEquiv.norm_map]
  exact mul_left_cancel₀ hc.ne' hn

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Exact squared energy density of the original scalar in a genuine
physical conformal chart, including the actual inverse scalar reading. -/
theorem physical_norm_sq (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target)
    {p : M} (hp : p ∈ e.source) {c : ℝ} (hc : 0 < c)
    (hm : ∀ v w : TangentSpace I p,
      inner ℝ (mvfderiv I e p v) (mvfderiv I e p w) = c * inner ℝ v w)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f e.source) :
    ‖mvfderiv I f p‖ ^ 2 = c * ‖fderiv ℝ (f ∘ e.symm) (e p)‖ ^ 2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  let : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ (TangentSpace I p)
  let L := mvfderiv I e p
  have hinj : Function.Injective L := by
    intro v w hvw
    have h := hm (v - w) (v - w)
    change inner ℝ (L (v - w)) (L (v - w)) = _ at h
    rw [map_sub, hvw, sub_self, inner_zero_left] at h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc.ne'))
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E from rfl)).mp hinj
  have hcoord : ContDiffAt ℝ 1 (f ∘ e.symm) (e p) :=
    ((hf.comp hi (fun _ hx ↦ e.map_target hx)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hp))).contDiffAt
  have heq : f =ᶠ[𝓝 p] (f ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    simp only [comp_apply, e.left_inv hq]
  have hd : mvfderiv I f p = (fderiv ℝ (f ∘ e.symm) (e p)).comp L := by
    have h := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
    unfold mvfderiv
    rw [h, mfderiv_comp p (hcoord.differentiableAt one_ne_zero).mdifferentiableAt
      ((he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv]
    rfl
  rw [hd]
  exact norm_comp_sq L hs hc hm _

end SteklovLean.ConformalCovectorEnergy


