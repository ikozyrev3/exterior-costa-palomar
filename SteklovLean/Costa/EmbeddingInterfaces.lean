module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.Properness

@[expose] public section

/-! The statement that the Costa map is injective, and its consequences. -/
noncomputable section
namespace SteklovLean.Costa
open Set Topology


/-- The Costa surface is embedded (Hoffman and Meeks, 1985): the normalized Costa immersion is injective on the
regular square torus. The theorems below and in other files have this statement as a premise; it is proved in
`InputFree.EmbeddingFree` (`costaEmbeddedness`). -/
def HoffmanMeeks1985CostaEmbeddedness : Prop := Function.Injective costaEuclideanTorusMap

lemma costa_isClosedEmbedding_of_HoffmanMeeks1985
    (hHM : HoffmanMeeks1985CostaEmbeddedness) : IsClosedEmbedding costaEuclideanTorusMap :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    contMDiff_costaEuclideanTorusMap.continuous hHM isProperMap_costaEuclideanTorusMap.isClosedMap

lemma costa_isEmbedding_of_HoffmanMeeks1985
    (hHM : HoffmanMeeks1985CostaEmbeddedness) : IsEmbedding costaEuclideanTorusMap :=
  (costa_isClosedEmbedding_of_HoffmanMeeks1985 hHM).isEmbedding


end SteklovLean.Costa
