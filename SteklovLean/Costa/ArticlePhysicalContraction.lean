module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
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
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.ArticleIntrinsicClosedRange

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Manifold Bundle Set
open scoped NNReal Manifold ContDiff Bundle
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
  weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace
open Metric


variable (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
  (e : CostaSmallParameter (costaUniformSequenceCutoff H))

abbrev CostaArticleForcing :=
  costaPhysicalHoleArticleWeightedTarget H e.val e.property.1 α ×
    CostaIntrinsicRobinData H e.val e.property.1 α

/-- Sum size on the scaled graph. Its second field already includes ε. -/
def costaArticleForcingSize (y : CostaArticleForcing H α e) : ℝ :=
  costaPhysicalHoleHolderTargetSumSize H e.val α y.1.val +
    (‖y.2.1‖ + ‖compactHolderToContinuous α y.2.2‖ +
      e.val ^ (α : ℝ) * (nnHolderNorm α (compactHolderToContinuous α y.2.2) : ℝ))

theorem costaArticleForcingSize_linear (hl : α ≤ 1) (u : CostaUniformSequenceSource H α e) :
    let hb := costaUniformSequenceParameter_lt_boundaryRadius H e
    let ho := hb.trans_le (costaWeightedHoleBoundaryRadius_le_Robin H)
    let hv := hb.trans_le (costaWeightedHoleBoundaryRadius_le_value H)
    costaArticleForcingSize H α e (costaArticleIntrinsicJacobiRobinProductMap H α hl e u) =
      costaPhysicalHoleHolderTargetSumSize H e.val α
        (costaWeightedHoleJacobi H e.val e.property.1 hv α hl u.val) +
      costaActualGTArticleRobinZData H e.val e.property.1 ho α hl u.val := by
  intro hb ho hv
  let hn := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
  let ha := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H e.val e.property.1 ha
  letI := costaPhysicalBoundary_isManifold H e.val e.property.1 ha
  let g := costaWeightedSourceBoundaryRobinContinuousOperator H e.val e.property.1 hn α u.val
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g :=
    (costaWeightedRobinOperator_function_class H e.val e.property.1 ho α hl u.val).1
  let d := costaBoundaryArclengthDerivativeCMap H e.val e.property.1 hn g hg
  have hd : MemHolder α d :=
    (costaWeightedRobinOperator_function_class H e.val e.property.1 ho α hl u.val).2
  unfold costaArticleForcingSize
  refine congrArg (fun a => costaPhysicalHoleHolderTargetSumSize H e.val α
    (costaWeightedHoleJacobi H e.val e.property.1 hv α hl u.val) + a) ?_
  change ‖g‖ + ‖e.val • d‖ + e.val ^ (α : ℝ) * (nnHolderNorm α (e.val • d) : ℝ) =
    ‖g‖ + e.val * ‖d‖ + e.val ^ (1 + (α : ℝ)) * (nnHolderNorm α d : ℝ)
  rw [norm_smul,ContinuousMap.coe_smul,hd.nnHolderNorm_smul,NNReal.coe_mul,coe_nnnorm,
    Real.norm_of_nonneg e.property.1.le,Real.rpow_add e.property.1,Real.rpow_one]
  ring

abbrev costaArticleXSize (u : CostaUniformSequenceSource H α e) :=
  costaPhysicalHoleWeightedArticleSize H e.val e.property.1 α u.val


end SteklovLean.Costa
