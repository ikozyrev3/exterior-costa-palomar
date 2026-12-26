module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]

theorem costaChallenge_inward_ray (X : SurfaceImmersion M) (p : M)
    (v : Plane) (hv : 0 ≤ v 0) :
    ∃ c : ℝ → M, c 0 = p ∧ HasDerivWithinAt (X.toFun ∘ c)
      (mvfderiv SurfaceModel X.toFun p v) (Ici 0) 0 := by
  let e := extChartAt SurfaceModel p
  let r := fun t : ℝ => e p + t • v
  have hr : HasDerivAt r v 0 := by
    simpa [r] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (e p)
  have h0 : r 0 = e p := by simp [r]
  have hm : MapsTo r (Ici 0) (range SurfaceModel) := by
    have hp : e p ∈ range SurfaceModel := ⟨chartAt (EuclideanHalfSpace 2) p p,rfl⟩
    have he : range SurfaceModel = {y : Plane | 0 ≤ y 0} :=
      range_modelWithCornersEuclideanHalfSpace 2
    rw [he] at hp ⊢
    intro t ht
    change 0 ≤ e p 0 + t * v 0
    exact add_nonneg hp (mul_nonneg ht hv)
  refine ⟨e.symm ∘ r,by rw [Function.comp_apply,h0,e.left_inv (mem_extChartAt_source p)],?_⟩
  have hd := (X.contMDiff_two p).mdifferentiableAt (by norm_num)
  have hh := hd.hasMFDerivAt.2
  have h : HasFDerivWithinAt (X.toFun ∘ e.symm)
      (show Plane →L[ℝ] Space from mvfderiv SurfaceModel X.toFun p)
      (range SurfaceModel) (r 0) := by rw [h0]; exact hh
  exact h.comp_hasDerivWithinAt 0 hr.hasDerivWithinAt hm

/-- The radial preimage points into the surface. Otherwise the opposite ray
would decrease the squared radius below its minimum on the exterior. -/
theorem costaChallenge_freeBoundary_of_radial (X : SurfaceImmersion M) (p : M)
    (hp : SurfaceModel.IsBoundaryPoint p) (hx : ‖X.toFun p‖ = 1)
    (hext : ∀ q, 1 ≤ ‖X.toFun q‖)
    (v : Plane) (hv : mvfderiv SurfaceModel X.toFun p v = X.toFun p) :
    Nonempty (ExteriorFreeBoundaryPointData X p) := by
  let A : Plane →L[ℝ] Space := mvfderiv SurfaceModel X.toFun p
  have hmin (c : ℝ → M) (hc : c 0 = p) :
      IsLocalMinOn (fun t => ‖(X.toFun ∘ c) t‖ ^ 2) (Ici 0) 0 := by
    apply Eventually.of_forall
    intro t
    change ‖X.toFun (c 0)‖ ^ 2 ≤ ‖X.toFun (c t)‖ ^ 2
    rw [hc,hx]
    nlinarith [hext (c t)]
  have hin : 0 ≤ v 0 := by
    by_contra! h
    obtain ⟨c,hc,hd⟩ := costaChallenge_inward_ray X p (-v) (neg_nonneg.mpr h.le)
    have hone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
      rw [one_mem_posTangentConeAt_iff_frequently]
      apply Filter.Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with x hx'
      exact (mem_Ioi.mp hx').le
    have hder : HasDerivWithinAt (X.toFun ∘ c) (A (-v)) (Ici 0) 0 := hd
    have hu := (hmin c hc).hasFDerivWithinAt_nonneg hder.norm_sq.hasFDerivWithinAt hone
    change A v = X.toFun p at hv
    norm_num [hc,map_neg,hv,hx] at hu
  obtain ⟨c,hc,hd⟩ := costaChallenge_inward_ray X p v hin
  have hm : A (-v) = -X.toFun p := by rw [map_neg]; exact congrArg Neg.neg hv
  refine ⟨⟨hp,hx,-v,?_,?_,c,hc,?_,hmin c hc⟩⟩
  · change ‖A (-v)‖ = 1
    rw [hm,norm_neg,hx]
  · intro w hw
    change inner ℝ (A (-v)) w = 0
    rw [hm,inner_neg_left,hw,neg_zero]
  · change HasDerivWithinAt _ (-(A (-v))) _ _
    rw [map_neg,neg_neg]
    exact hd


theorem costaChallenge_freeBoundary_iff_radial (X : SurfaceImmersion M) (p : M)
    (hp : SurfaceModel.IsBoundaryPoint p) (hx : ‖X.toFun p‖ = 1)
    (hext : ∀ q, 1 ≤ ‖X.toFun q‖) :
    Nonempty (ExteriorFreeBoundaryPointData X p) ↔
      X.toFun p ∈ Set.range (mvfderiv SurfaceModel X.toFun p) := by
  constructor
  · rintro ⟨G⟩
    have h := G.ambientConormal_mem_radialSpan
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    have hn : a ≠ 0 := by
      intro hz
      have hu := G.conormal_unit
      rw [← ha,hz,zero_smul,norm_zero] at hu
      exact zero_ne_one hu
    refine ⟨a⁻¹ • G.outwardConormal,?_⟩
    rw [map_smul,← ha,inv_smul_smul₀ hn]
  · rintro ⟨v,hv⟩
    exact costaChallenge_freeBoundary_of_radial X p hp hx hext v hv

open scoped NNReal

end SteklovLean.Costa
