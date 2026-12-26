module

public import SteklovLean.Costa.ArticleCharacterEnergySpace
public import SteklovLean.Costa.ArticleL2Symmetry
public import SteklovLean.Costa.ArticleMassFactorization

@[expose] public section

/-! The closed article energy character is read in the physical L² character. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open scoped NNReal

theorem costaPhysicalHoleL2Character_mem_iff (ε : ℝ)
    (u : MeasureTheory.Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :
    u ∈ costaPhysicalHoleL2Character ε ↔ ∀ e, costaPhysicalHoleSignedL2Pullback ε e u = u := by
  simp only [costaPhysicalHoleL2Character, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rfl

theorem costaArticlePhysicalHoleCompletedValueL2_character
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α)
    (hu : u ∈ costaArticleCharacterEnergySubmodule hHM ε hε ha hn α) :
    costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α u ∈
      costaPhysicalHoleL2Character ε := by
  let V := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α
  let E := costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
  have hc : IsClosed {x | V x ∈ costaPhysicalHoleL2Character ε} :=
    (costaPhysicalHoleL2Character_closed ε).preimage V.continuous
  change V u ∈ _
  apply (closure_minimal (s := costaArticleCharacterEnergyRange hHM ε hε ha hn α)
    (t := {x | V x ∈ costaPhysicalHoleL2Character ε}) ?_ hc)
  · rw [← costaArticleCharacterEnergySubmodule_coe]
    exact hu
  · rintro x ⟨a, rfl⟩
    apply (costaPhysicalHoleL2Character_mem_iff ε _).2
    intro e
    have he : V (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α a) =
        costaPhysicalHoleValueL2 ε
          (costaPhysicalHoleWeightedSourceValue hHM ε hε α a.val) :=
      costaArticlePhysicalHoleCompletedValueL2_apply hHM ε hε ha hn α ⟨a.val⟩
    change costaPhysicalHoleSignedL2Pullback ε e
      (V (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α a)) =
      V (costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α a)
    rw [he]
    rw [costaPhysicalHoleSignedL2Pullback_value]
    congr 1
    ext q
    change costaArticleCharacter e *
      costaPhysicalHoleWeightedSourceValue hHM ε hε α a.val (costaPhysicalHoleAction ε e q) = _
    have ha' := (costaPhysicalHoleArticleWeightedSource_mem hHM ε hε α a.val).mp a.property e q
    change costaPhysicalHoleWeightedSourceValue hHM ε hε α a.val (costaPhysicalHoleAction ε e q) =
      costaArticleCharacter e * costaPhysicalHoleWeightedSourceValue hHM ε hε α a.val q at ha'
    rw [ha']
    rcases costaArticleCharacter_sign e with he | he <;> simp [he]

end SteklovLean.Costa
