module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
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
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Basic.Real.Sign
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
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ParametricCurvatureJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold CostaChallenge
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]

theorem costaTrace_mem_range (f : Plane → Space) (s : Set Plane) (x : Plane) :
    parametricMeanCurvatureTraceNumerator f s x = 0 ↔
      parametricCurvatureJet (minimalityCoordinateBasis 0) (minimalityCoordinateBasis 1)
        (fderivWithin ℝ f s x,fderivWithin ℝ (fderivWithin ℝ f s) s x) ∈
          LinearMap.range (fderivWithin ℝ f s x).toLinearMap := by
  rw [← parametricCurvatureJet_projection_eq_challenge]
  simp only [Submodule.coe_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

theorem costaTrace_closed (f : Plane → Space) (s : Set Plane) (x : Plane)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffOn ℝ 2 f s)
    (hi : Function.Injective (fderivWithin ℝ f s x))
    (hz : ∃ᶠ y in 𝓝[s] x, parametricMeanCurvatureTraceNumerator f s y = 0) :
    parametricMeanCurvatureTraceNumerator f s x = 0 := by
  let A := fderivWithin ℝ f s
  let V := fun y => parametricCurvatureJet (minimalityCoordinateBasis 0)
    (minimalityCoordinateBasis 1) (A y,fderivWithin ℝ A s y)
  let B := fun y => (A y).comp (ContinuousLinearMap.fst ℝ Plane ℝ) +
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (V y)
  have hA : ContDiffOn ℝ 1 A s := hf.fderivWithin hs (by norm_num)
  have ha := hA.continuousOn x hx
  have hv : ContinuousWithinAt V s x :=
    (parametricCurvatureJet_contDiff _ _).continuous.continuousAt.comp_continuousWithinAt
      (ha.prodMk ((hA.fderivWithin hs (m := 0) (by norm_num)).continuousOn x hx))
  have hb : ContinuousWithinAt B s x :=
    (ha.clm_comp continuousWithinAt_const).add
      ((ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.snd ℝ Plane ℝ)).continuous
        |>.continuousAt |>.comp_continuousWithinAt hv)
  rw [costaTrace_mem_range]
  by_contra hn
  have hin : Function.Injective (B x) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,t⟩ h
    change A x v + t • V x = 0 at h
    by_cases ht : t = 0
    · subst t
      simp only [zero_smul,add_zero] at h
      exact Prod.ext (hi (h.trans (map_zero (A x)).symm)) rfl
    apply False.elim
    apply hn
    refine ⟨-(t⁻¹ • v),?_⟩
    change A x _ = V x
    rw [map_neg,map_smul,eq_neg_of_add_eq_zero_left h,smul_neg,neg_neg,inv_smul_smul₀ ht]
  have he : ∀ᶠ y in 𝓝[s] x, Function.Injective (B y) :=
    hb.preimage_mem_nhdsWithin (ContinuousLinearMap.isOpen_injective.mem_nhds hin)
  obtain ⟨y,hy,hy'⟩ := (hz.and_eventually he).exists
  obtain ⟨v,hv'⟩ := (costaTrace_mem_range f s y).mp hy
  have heq : B y (v,0) = B y (0,1) := by
    change A y v + (0:ℝ) • V y = A y 0 + (1:ℝ) • V y
    simpa using (show A y v = V y from hv')
  exact zero_ne_one (congrArg Prod.snd (hy' heq))

theorem costaInterior_frequent (p : M) : ∃ᶠ q in 𝓝 p, SurfaceModel.IsInteriorPoint q := by
  have hh : extChartAt SurfaceModel p p ∈ closure (interior (range SurfaceModel)) := by
    rw [SurfaceModel.convex_range.closure_interior_eq_closure_of_nonempty_interior
      SurfaceModel.nonempty_interior]
    exact subset_closure ⟨_,rfl⟩
  have hh' : ∃ᶠ y in 𝓝[range SurfaceModel] (extChartAt SurfaceModel p p),
      y ∈ interior (range SurfaceModel) := by
    intro hn
    obtain ⟨u,hopen,hp,hs⟩ := mem_nhdsWithin.mp hn
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually
      (hopen.mem_nhds hp)).exists
    exact hs ⟨hy',interior_subset hy⟩ hy
  rw [← map_extChartAt_nhds] at hh'
  change ∃ᶠ q in 𝓝 p, extChartAt SurfaceModel p q ∈ interior (range SurfaceModel) at hh'
  apply (hh'.and_eventually ((chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds
    (mem_chart_source _ p))).mono
  rintro q ⟨hq,hs⟩
  exact (SurfaceModel.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ p) hs).mpr ((chartAt _ p).mem_interior_extend_target ((chartAt _ p).map_source hs) hq)

theorem costaClosed_chart_trace (X : M → Space)
    (hx : ContMDiff SurfaceModel 𝓘(ℝ, Space) 2 X)
    (hin : ∀ p, Function.Injective (mfderiv SurfaceModel 𝓘(ℝ, Space) X p))
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hc : c ∈ IsManifold.maximalAtlas SurfaceModel ∞ M)
    (hz : ∀ p ∈ c.source, SurfaceModel.IsInteriorPoint p →
      parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
        (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0)
    (p : M) (hp : p ∈ c.source) :
    parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
        (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0 := by
  have hs : p ∈ (c.extend SurfaceModel).source := by simpa
  have ht := (c.extend SurfaceModel).map_source hs
  refine costaTrace_closed _ _ _ ?_ ht ?_ ?_ ?_
  · intro y hy
    obtain ⟨q,hq,rfl⟩ : y ∈ (c.extend SurfaceModel) '' (c.extend SurfaceModel).source :=
      ⟨_,(c.extend SurfaceModel).map_target hy,(c.extend SurfaceModel).right_inv hy⟩
    rw [uniqueDiffWithinAt_congr (c.nhdsWithin_extend_target_eq (by simpa using hq))]
    exact SurfaceModel.uniqueDiffOn _ (c.extend_target_subset_range hy)
  · rw [OpenPartialHomeomorph.extend_target']
    exact (hx.comp_contMDiffOn ((contMDiffOn_extend_symm hc).of_le (by norm_num))).contDiffOn
  · have h1 := IsManifold.maximalAtlas_subset_of_le (m := 1) (n := ∞) (by norm_num) hc
    have he := mfderiv_extend_comp_mfderivWithin_extend_symm' h1 hs
    suffices hmf : Function.Injective (mfderivWithin 𝓘(ℝ, Plane) 𝓘(ℝ, Space) (X ∘ (c.extend SurfaceModel).symm)
      (c.extend SurfaceModel).target (c.extend SurfaceModel p)) by
      rw [mfderivWithin_eq_fderivWithin] at hmf
      exact hmf
    rw [mfderivWithin_congr_set (c.extend_target_eventuallyEq hp),
      mfderiv_comp_mfderivWithin _ ((hx _).mdifferentiableAt (by norm_num))
        (mdifferentiableWithinAt_extend_symm h1 ht)
        (SurfaceModel.uniqueMDiffOn _ (c.extend_target_subset_range ht))]
    intro a b hab
    have hi : Function.Injective (mfderiv SurfaceModel 𝓘(ℝ, Space) X
        ((c.extend SurfaceModel).symm (c.extend SurfaceModel p))) := hin _
    have heq := hi hab
    have h := congrArg (mfderiv SurfaceModel 𝓘(ℝ, Plane) (c.extend SurfaceModel) p) heq
    exact (DFunLike.congr_fun he a).symm.trans (h.trans (DFunLike.congr_fun he b))
  · rw [c.nhdsWithin_extend_target_eq hp,← c.map_extend_nhds hp]
    exact ((costaInterior_frequent p).and_eventually (c.open_source.mem_nhds hp)).mono
      (fun q h => hz q h.2 h.1)


end SteklovLean.Costa
