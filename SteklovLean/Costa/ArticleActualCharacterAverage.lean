module

public import SteklovLean.Costa.ArticleCharacterReading
public import SteklovLean.Costa.EquivariantWeightedHoleSpaces
public import SteklovLean.Costa.PhysicalHoleInteriorDensity

@[expose] public section

/-! The character projection on the actual Costa source. -/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open scoped NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

def readSource (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    CostaPhysicalHoleCarrier ε → ℝ := costaWeightedSourceValueContinuousOperator hHM ε hε α u

theorem readSource_injective (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    Function.Injective (readSource hHM ε hε α) := by
  intro a b hab
  apply costaPhysicalHoleWeightedSource_value_injective hHM ε hε hn α
  apply ContinuousMap.ext
  exact congrFun hab

theorem readSource_pullback (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleCarrier ε) :
    readSource hHM ε hε α (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
      readSource hHM ε hε α u (costaPhysicalHoleAction ε e q) :=
  congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
    (costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e u)

theorem readSource_smul (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (α : ℝ≥0) (c : ℝ)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleCarrier ε) :
    readSource hHM ε hε α (c • u) q = c * readSource hHM ε hε α u q :=
  congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
    ((costaWeightedSourceValueContinuousOperator hHM ε hε α).map_smul c u)

theorem sourcePullback_one (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (α : ℝ≥0) :
    (costaPhysicalHoleWeightedSourcePullback hHM ε hε α 1).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact costaPhysicalHoleWeightedSourcePullback_one hHM ε hε α v

theorem sourcePullback_mul (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (α : ℝ≥0) (e f : costaArticleSymmetryGroup)
    (v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaPhysicalHoleWeightedSourcePullback hHM ε hε α e
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α f v) =
      costaPhysicalHoleWeightedSourcePullback hHM ε hε α (f * e) v :=
  costaPhysicalHoleWeightedSourcePullback_mul hHM ε hε α e f v

theorem costaArticleWeightedSourceAverage_reading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticleWeightedSourceAverage hHM ε hε α u ∈
      costaPhysicalHoleArticleWeightedSource hHM ε hε α := by
  apply (costaPhysicalHoleArticleWeightedSource_mem hHM ε hε α _).2
  exact signedPullbackAverage_reading costaArticleCharacterHom
    (fun e => (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e).toLinearMap)
    (sourcePullback_one hHM ε hε α) (sourcePullback_mul hHM ε hε α)
    (readSource hHM ε hε α) (readSource_injective hHM ε hε hn α)
    (readSource_smul hHM ε hε α) (costaPhysicalHoleAction ε)
    (costaPhysicalHoleAction_one ε) (costaPhysicalHoleAction_mul ε)
    (readSource_pullback hHM ε hε α) u

theorem costaArticleWeightedSourceAverage_eq_of_mem
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α) :
    costaArticleWeightedSourceAverage hHM ε hε α u = u := by
  apply finiteRepresentationAverage_fixed
  have h := (signedPullback_fixed_iff costaArticleCharacterHom
    (fun e => (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e).toLinearMap)
    (sourcePullback_one hHM ε hε α) (sourcePullback_mul hHM ε hε α)
    (readSource hHM ε hε α) (readSource_injective hHM ε hε hn α)
    (readSource_smul hHM ε hε α) (costaPhysicalHoleAction ε)
    (costaPhysicalHoleAction_one ε) (costaPhysicalHoleAction_mul ε)
    (readSource_pullback hHM ε hε α) u).2
  exact h ((costaPhysicalHoleArticleWeightedSource_mem hHM ε hε α u).1 hu)

end SteklovLean.Costa
