module

public import SteklovLean.Costa.ArticleSolvedEndSmoothness

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Topology Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 2500000


/-- One of the three actual source-shifted graph maps. -/
def costaSolvedEndProfileFamily (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (i : Fin 3) : CostaEndPlane → ℝ :=
  ![costaSolvedPlanarEndProfile H ε hε α u,costaSolvedLowerEndProfile H ε hε α u,
    costaSolvedUpperEndProfile H ε hε α u] i


end SteklovLean.Costa
