module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.ChallengeWeightedSource
public import SteklovLean.Costa.FlowResidualExtension
public import SteklovLean.Costa.TorusGenus

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped NNReal Topology ContDiff Manifold
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

theorem costaCapped_genus_one {K : Type} [TopologicalSpace K] [CompactSpace K]
    [ConnectedSpace K] [T2Space K] (A : MarkedCompactificationData K 3 1)
    (h : Nonempty (A.CappedSpace ≃ₜ CostaParameterTorus)) :
    A.HasCappedHomologicalGenus 1 :=
  (homologicalGenus_homeomorph (Classical.choice h) 1).mpr TorusHomology.genus

/-- The same weighted solution and the precise equation giving the deformation
at one parameter. These pointwise data are retained for interior estimates. -/
def costaSolvedDisplacement (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (α : ℝ≥0) (M s : ℝ) (v : CostaSquareTorus → ℝ) : Prop :=
  ∃ e : CostaSmallParameter (costaUniformSequenceCutoff H), e.val = s ∧
    ∃ u : CostaUniformSequenceSource H α e, costaArticleXSize H α e u ≤ M*e.val ∧
      (∀ x : costaCarrierRegularSet e.val,
        costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val x.val +
          costaRegularCarrierResidual D H e.val e.property.1 α u.val x = 0) ∧
      v = costaChallengeWeightedValue H e.val e.property.1 α u.val


end SteklovLean.Costa
