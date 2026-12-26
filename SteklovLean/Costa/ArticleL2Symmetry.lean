module

public import SteklovLean.Costa.ArticleEnergyL2
public import SteklovLean.Costa.ArticlePhysicalMeasureSymmetry

@[expose] public section

/-! Signed article pullback on the physical flat-area L² space. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal ENNReal

/-- The signed pullback uses the article's normal character. -/
def costaPhysicalHoleSignedL2Pullback (ε : ℝ) (e : costaArticleSymmetryGroup) :
    Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) →L[ℝ]
      Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε) :=
  costaArticleCharacter e •
    (Lp.compMeasurePreservingₗᵢ ℝ (costaPhysicalHoleAction ε e)
      (costaPhysicalHoleAction_measurePreserving ε e)).toContinuousLinearMap

theorem costaPhysicalHoleSignedL2Pullback_value (ε : ℝ) (e : costaArticleSymmetryGroup)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ)) :
    costaPhysicalHoleSignedL2Pullback ε e (costaPhysicalHoleValueL2 ε f) =
      costaPhysicalHoleValueL2 ε
        (costaArticleCharacter e • costaPhysicalHoleContinuousPullback ε e f) := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hf : (costaPhysicalHoleValueL2 ε f : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μ] f :=
    ContinuousMap.coeFn_toLp μ f
  have hcomp := Lp.coeFn_compMeasurePreserving (costaPhysicalHoleValueL2 ε f)
    (costaPhysicalHoleAction_measurePreserving ε e)
  have ht := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
    (costaArticleCharacter e • costaPhysicalHoleContinuousPullback ε e f)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (costaArticleCharacter e)
    ((Lp.compMeasurePreservingₗᵢ ℝ (costaPhysicalHoleAction ε e)
      (costaPhysicalHoleAction_measurePreserving ε e)) (costaPhysicalHoleValueL2 ε f)),
    hcomp, (costaPhysicalHoleAction_measurePreserving ε e).quasiMeasurePreserving.ae_eq_comp hf,
    ht] with q h₁ h₂ h₃ h₄
  change (costaArticleCharacter e •
    (Lp.compMeasurePreservingₗᵢ ℝ (costaPhysicalHoleAction ε e)
      (costaPhysicalHoleAction_measurePreserving ε e)) (costaPhysicalHoleValueL2 ε f) :
        Lp ℝ 2 μ) q = _
  rw [h₁]
  change costaArticleCharacter e * _ = _
  change costaArticleCharacter e *
    ((Lp.compMeasurePreserving (costaPhysicalHoleAction ε e)
      (costaPhysicalHoleAction_measurePreserving ε e)) (costaPhysicalHoleValueL2 ε f) q) = _
  rw [h₂, h₃]
  exact h₄.symm

/-- Closed L² character space on the true flat area. -/
def costaPhysicalHoleL2Character (ε : ℝ) :
    Submodule ℝ (Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :=
  ⨅ e : costaArticleSymmetryGroup,
    LinearMap.ker ((costaPhysicalHoleSignedL2Pullback ε e).toLinearMap - LinearMap.id)

theorem costaPhysicalHoleL2Character_closed (ε : ℝ) :
    IsClosed (costaPhysicalHoleL2Character ε).carrier := by
  unfold costaPhysicalHoleL2Character
  change IsClosed ((↑(⨅ e : costaArticleSymmetryGroup,
    LinearMap.ker ((costaPhysicalHoleSignedL2Pullback ε e).toLinearMap - LinearMap.id)) : Set (Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε))))
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun e => ContinuousLinearMap.isClosed_ker
    (costaPhysicalHoleSignedL2Pullback ε e - ContinuousLinearMap.id ℝ _)

end SteklovLean.Costa
