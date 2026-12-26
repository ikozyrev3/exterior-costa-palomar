module

public import SteklovLean.Costa.ArticleIntrinsicClosedRange
public import SteklovLean.Costa.ArticleRobinInverse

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
local notation "B" => CostaPhysicalHoleBoundary

variable (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (e : CostaSmallParameter (costaUniformSequenceCutoff H))

/-- The intrinsic signed boundary graph, specified independently of the PDE. -/
def costaArticleRobinGraph (z : CostaIntrinsicRobinData H e.val e.property.1 α) : Prop :=
  let ho := (costaUniformSequenceParameter_lt_boundaryRadius H e).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin H)
  let hn := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
  let ha := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H e.val e.property.1 ha
  letI := costaPhysicalBoundary_isManifold H e.val e.property.1 ha
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 z.1 ∧
    MemHolder α (costaBoundaryArclengthDerivative H e.val e.property.1 hn z.1) ∧
    (∀ a q, z.1 (costaPhysicalBoundaryAction e.val a q) = costaArticleCharacter a * z.1 q) ∧
    ∀ q, compactHolderToContinuous α z.2 q =
      e.val * costaBoundaryArclengthDerivative H e.val e.property.1 hn z.1 q

theorem costaArticleRobinGraph_image (hl : α ≤ 1) (u : CostaUniformSequenceSource H α e) :
    costaArticleRobinGraph H α e (costaArticleIntrinsicJacobiRobinProductMap H α hl e u).2 := by
  let ho := (costaUniformSequenceParameter_lt_boundaryRadius H e).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin H)
  let hn := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
  let ha := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H e.val e.property.1 ha
  letI := costaPhysicalBoundary_isManifold H e.val e.property.1 ha
  change costaArticleRobinGraph H α e (costaArticleIntrinsicRobinDataValue H e.val e.property.1 ho α hl u.val)
  have hc := costaWeightedRobinOperator_function_class H e.val e.property.1 ho α hl u.val
  refine ⟨hc.1,hc.2,?_,fun q => rfl⟩
  intro a q
  let R := costaWeightedSourceBoundaryRobinContinuousOperator H e.val e.property.1 hn α
  change R u.val (costaPhysicalBoundaryAction e.val a q) = costaArticleCharacter a * R u.val q
  have h := costaWeightedSourceBoundaryRobinReading_pullback_apply H e.val e.property.1 ha α a u.val q
  have hs := costaPhysicalHoleArticleWeightedSource_pullback_eq_smul H e.val e.property.1 hn α a u.val
    u.property
  have read := costaWeightedRobinContinuousOperator_is_article_reading H e.val e.property.1 hn α
  exact (read u.val _).trans (h.symm.trans ((read _ q).symm.trans ((congrArg (fun v => R v q) hs).trans
    (congrArg (fun f : C(B e.val,ℝ) => f q) (R.map_smul (costaArticleCharacter a) u.val)))))

theorem costaArticleRobinGraph_range (N : CostaNoEquivariantKernel)
    (hp : 0 < α) (hl : α < 1) :
    ∃ δ > 0, ∀ t : CostaSmallParameter (costaUniformSequenceCutoff H), t.val < δ →
      ∀ y, y ∈ (costaArticleIntrinsicJacobiRobinProductMap H α hl.le t).range ↔
        costaArticleRobinGraph H α t y.2 := by
  let A := costaArticle_robin_classical_solvable H N α hp hl
  refine ⟨A.choose,A.choose_spec.1,?_⟩
  intro t ht y
  constructor
  · rintro ⟨u,rfl⟩
    exact costaArticleRobinGraph_image H α t hl.le u
  intro hy
  let hb := costaUniformSequenceParameter_lt_boundaryRadius H t
  let ho := hb.trans_le (costaWeightedHoleBoundaryRadius_le_Robin H)
  let hv := hb.trans_le (costaWeightedHoleBoundaryRadius_le_value H)
  let hn := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
  let ha := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H t.val t.property.1 ha
  letI := costaPhysicalBoundary_isManifold H t.val t.property.1 ha
  have ex := A.choose_spec.2 t.val t.property.1 ht ho hv y.1 y.2.1 hy.1 hy.2.1 hy.2.2.1
  let u := ex.exists.choose
  have hj := ex.exists.choose_spec.1
  have hr := ex.exists.choose_spec.2
  refine ⟨u,Prod.ext (Subtype.ext hj) (Prod.ext hr ?_)⟩
  apply compactHolderToContinuous_injective α
  apply ContinuousMap.ext
  intro q
  let R := costaWeightedSourceBoundaryRobinContinuousOperator H t.val t.property.1 hn α
  change t.val * costaBoundaryArclengthDerivative H t.val t.property.1 hn (R u.val) q =
    compactHolderToContinuous α y.2.2 q
  exact (congrArg (fun g : C(B t.val,ℝ) =>
    t.val * costaBoundaryArclengthDerivative H t.val t.property.1 hn g q) hr).trans
      (hy.2.2.2 q).symm


end SteklovLean.Costa
