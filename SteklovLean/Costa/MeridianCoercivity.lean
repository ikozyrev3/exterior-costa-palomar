module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.MeridianRobinEstimate
public import SteklovLean.Costa.WeightedHoleBoundaryOperator

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
attribute [local instance] weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace

theorem costaRobinTraceBound_controls_scaled_Z (H : HoffmanMeeks1985CostaEmbeddedness)
    (s : ℝ) (hs : 0 < s) (ho : s < costaWeightedRobinOperatorRadius H)
    (α : ℝ≥0) (hα : α ≤ 1) (u : CostaPhysicalHoleWeightedSource H s hs α) (A : ℝ) :
    let hn := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
    costaRobinTraceBound H s hs hn α
      (s • costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u) A →
    s * costaActualGTArticleRobinZData H s hs ho α hα u ≤ A := by
  intro hn
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  let := costaPhysicalBoundaryChartedSpace H s hs hat
  let := costaPhysicalBoundary_isManifold H s hs hat
  let f := costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f :=
    (costaWeightedRobinOperator_function_class H s hs ho α hα u).1
  let d := costaBoundaryArclengthDerivativeCMap H s hs hn f hf
  have hd : MemHolder α d := (costaWeightedRobinOperator_function_class H s hs ho α hα u).2
  rintro ⟨J,hJ,_,_,_,hb⟩
  have he : J = s • d := by
    ext p
    rw [hJ]
    exact scalarFieldDerivative_const_mul_rule (costaBoundaryCanonicalTangent H s hs hn)
      s f p (hf.mdifferentiableAt (by norm_num))
  have hl : ‖s • f‖ ≤ costaScaledHolderSize s α (s • f) :=
    le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ ((add_le_add_left hl _).trans hb)
  rw [he,costaScaledHolderSize_const_smul s α d hd s,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  change s * (‖f‖ + s * ‖d‖ + s ^ (1 + (α : ℝ)) * (nnHolderNorm α d : ℝ)) ≤ _
  rw [Real.rpow_add hs,Real.rpow_one]
  unfold costaScaledHolderSize
  exact le_of_eq (by ring)


end SteklovLean.Costa
