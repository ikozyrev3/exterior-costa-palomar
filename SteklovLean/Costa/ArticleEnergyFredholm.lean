module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.ArticleRobinShiftedCompletion
public import SteklovLean.Costa.EquivariantWeightedHoleSpaces

@[expose] public section

/-! Conditional fixed-vector reduction on the article-character energy
subspace. Weak-to-classical readback is a premise here;
the physical Green identity is proved separately from the full-carrier flux. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open scoped NNReal

/-- The closure of the actual article-character source in shifted energy. -/
def costaArticleCharacterEnergyRange
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) :
    Set (costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :=
  Set.range ((costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α).comp
    (costaPhysicalHoleArticleWeightedSource hHM ε hε α).subtypeL)


end SteklovLean.Costa
