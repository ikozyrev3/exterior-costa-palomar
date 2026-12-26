module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ArticleMassFactorization
public import SteklovLean.Costa.ArticleRobinMixedWeakOperator

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 2000000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0)

def costaBoundaryPhysicalL2 :
    C(CostaPhysicalHoleBoundary s, ℝ) →L[ℝ]
      Lp ℝ 2 (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha) := by
  let : IsFiniteMeasure (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha) :=
    costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  exact ContinuousMap.toLp 2 _ ℝ

theorem costaBoundaryPhysicalL2_inner (f g : C(CostaPhysicalHoleBoundary s, ℝ)) :
    inner ℝ (costaBoundaryPhysicalL2 H s hs ha f) (costaBoundaryPhysicalL2 H s hs ha g) =
      ∫ q, f q * g q ∂costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha := by
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha
  let : IsFiniteMeasure μ := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  exact (ContinuousMap.inner_toLp (μ := μ) f g).trans (by simp only [conj_trivial,μ,mul_comm])

def traceLinear :
    costaArticlePhysicalHoleEnergySource H s hs ha hn α →ₗ[ℝ]
      Lp ℝ 2 (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha) where
  toFun u := costaBoundaryPhysicalL2 H s hs ha (costaWeightedSourceBoundaryValue H s hs α u.toSource)
  map_add' u v := by
    rw [← map_add]
    apply congrArg
    ext q
    let p := costaPhysicalBoundaryToHole s q
    change costaPhysicalHoleWeight H s p * (u.toSource.val.1 p + v.toSource.val.1 p) =
      costaPhysicalHoleWeight H s p * u.toSource.val.1 p +
      costaPhysicalHoleWeight H s p * v.toSource.val.1 p
    exact mul_add _ _ _
  map_smul' c u := by
    simp only [RingHom.id_apply,← map_smul]
    apply congrArg
    ext q
    let p := costaPhysicalBoundaryToHole s q
    change costaPhysicalHoleWeight H s p * (c * u.toSource.val.1 p) =
      c * (costaPhysicalHoleWeight H s p * u.toSource.val.1 p)
    exact mul_left_comm _ _ _

variable (m : ℝ) (hm : 0 < m)
    (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
      (costaPhysicalBoundaryToRegular H s ha q)))

include hm hf in
theorem trace_bound (u : costaArticlePhysicalHoleEnergySource H s hs ha hn α) :
    ‖traceLinear H s hs ha hn α u‖ ≤ Real.sqrt (s/m) * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity),← real_inner_self_eq_norm_sq]
  change inner ℝ (costaBoundaryPhysicalL2 H s hs ha _) (costaBoundaryPhysicalL2 H s hs ha _) ≤ _
  rw [costaBoundaryPhysicalL2_inner]
  have h := costaArticlePhysicalHoleEnergySource_boundary_trace_l2_le_of_coefficient_lower_bound
    H s hs ha hn α m hm hf u
  simp only [sq] at h ⊢
  exact (le_div_iff₀' (by positivity : 0 < s⁻¹ * m)).mpr h |>.trans_eq
    (by field_simp)

def costaArticleCompletedTrace :
    costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α →L[ℝ]
      Lp ℝ 2 (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha) :=
  ((traceLinear H s hs ha hn α).mkContinuous (Real.sqrt (s/m))
    (trace_bound H s hs ha hn α m hm hf)).fromCompletion

theorem costaArticleCompletedTrace_apply
    (u : costaArticlePhysicalHoleEnergySource H s hs ha hn α) :
    costaArticleCompletedTrace H s hs ha hn α m hm hf
      (costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α u) =
      costaBoundaryPhysicalL2 H s hs ha (costaWeightedSourceBoundaryValue H s hs α u.toSource) := by
  unfold costaArticleCompletedTrace
  unfold costaArticlePhysicalHoleEnergyCompletionEmbedding
  change ((traceLinear H s hs ha hn α).mkContinuous (Real.sqrt (s/m))
    (trace_bound H s hs ha hn α m hm hf)).fromCompletion
      (u : UniformSpace.Completion (costaArticlePhysicalHoleEnergySource H s hs ha hn α)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem costaArticleCompletedTrace_norm_le
    (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α) :
    ‖costaArticleCompletedTrace H s hs ha hn α m hm hf U‖ ≤ Real.sqrt (s/m) * ‖U‖ := by
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α
  have hd : DenseRange E := UniformSpace.Completion.denseRange_coe
  refine hd.induction_on U ?_ ?_
  · exact isClosed_le (costaArticleCompletedTrace H s hs ha hn α m hm hf).continuous.norm
      (continuous_const.mul continuous_norm)
  intro u
  unfold E
  rw [costaArticleCompletedTrace_apply,LinearIsometry.norm_map]
  exact trace_bound H s hs ha hn α m hm hf u

/-- The mixed functional on the completion is represented by its actual
volume and boundary L² pairings, with the conformal density on the load. -/
theorem costaArticleCompletedTrace_mixed
    (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
    (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α) :
    (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g).fromCompletion U =
      inner ℝ (costaPhysicalHoleValueL2 s f)
        (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α U) +
      inner ℝ (costaBoundaryPhysicalL2 H s hs ha
        (costaArticlePhysicalHoleShiftedRobinExponential H s hs ha * g))
        (costaArticleCompletedTrace H s hs ha hn α m hm hf U) := by
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α
  have hd : DenseRange E := UniformSpace.Completion.denseRange_coe
  refine hd.induction_on U ?_ ?_
  · exact isClosed_eq (ContinuousLinearMap.continuous _)
      ((continuous_const.inner (ContinuousLinearMap.continuous _)).add
        (continuous_const.inner (ContinuousLinearMap.continuous _)))
  intro u
  unfold E
  rw [costaArticlePhysicalHoleCompletedValueL2_apply,costaArticleCompletedTrace_apply,
    costaBoundaryPhysicalL2_inner,costaPhysicalHoleValueL2_inner]
  exact ContinuousLinearMap.fromCompletion_apply_coe
    (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α f g) u


end SteklovLean.Costa
