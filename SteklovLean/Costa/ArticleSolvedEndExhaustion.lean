module

public import SteklovLean.Costa.ArticleSolvedEndSmoothness

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Topology Manifold
open scoped Topology ContDiff NNReal RealInnerProductSpace Manifold
set_option maxHeartbeats 16000000

/-- The three actual source-shifted end graph images beyond a common radius. -/
def costaSolvedEndGraphUnion (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (R : ℝ) : Set CostaAmbient :=
  (costaEndGraphPoint (costaSolvedPlanarEndProfile H ε hε α u) '' {x : CostaEndPlane | R ≤ ‖x‖}) ∪
  (costaEndGraphPoint (costaSolvedLowerEndProfile H ε hε α u) '' {x : CostaEndPlane | R ≤ ‖x‖}) ∪
  (costaEndGraphPoint (costaSolvedUpperEndProfile H ε hε α u) '' {x : CostaEndPlane | R ≤ ‖x‖})


end SteklovLean.Costa
