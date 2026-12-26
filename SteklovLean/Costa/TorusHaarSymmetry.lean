module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import SteklovLean.Costa.TorusEndEscape
public import SteklovLean.Costa.TorusGroupAction

@[expose] public section

/-! Probability Haar measure on the actual Costa parameter torus and its
preservation by the actual source group. Identification with flat area is separate. -/
noncomputable section
namespace SteklovLean.Costa
open Complex MeasureTheory TopologicalSpace
open scoped Topology ComplexConjugate ENNReal

instance costaParameterTorusMeasurableSpace : MeasurableSpace CostaParameterTorus :=
  borel CostaParameterTorus

instance costaParameterTorusBorelSpace : BorelSpace CostaParameterTorus := ⟨rfl⟩

def costaTorusHaarProbability : Measure CostaParameterTorus :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts CostaParameterTorus)

instance costaTorusHaarProbability_isAddHaarMeasure :
    Measure.IsAddHaarMeasure costaTorusHaarProbability := by
  unfold costaTorusHaarProbability
  infer_instance

instance costaTorusHaarProbability_isProbabilityMeasure :
    IsProbabilityMeasure costaTorusHaarProbability := by
  constructor
  change Measure.addHaarMeasure (⊤ : PositiveCompacts CostaParameterTorus) Set.univ = 1
  rw [← PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

lemma costaTorusConj_add (q r : CostaParameterTorus) :
    costaTorusConj (q + r) = costaTorusConj q + costaTorusConj r := by
  induction q using Quotient.inductionOn with
  | _ z =>
    induction r using Quotient.inductionOn with
    | _ w =>
      change ((conj (z + w) : ℂ) : CostaParameterTorus) = ((conj z + conj w : ℂ) : CostaParameterTorus)
      rw [map_add]

lemma costaTorusQuarterTurn_add (q r : CostaParameterTorus) :
    costaTorusQuarterTurn (q + r) = costaTorusQuarterTurn q + costaTorusQuarterTurn r := by
  induction q using Quotient.inductionOn with
  | _ z =>
    induction r using Quotient.inductionOn with
    | _ w =>
      change ((I * (z + w) : ℂ) : CostaParameterTorus) = ((I * z + I * w : ℂ) : CostaParameterTorus)
      rw [mul_add]

lemma costaTorusQuarterTurn_pow_add (n : ℕ) (q r : CostaParameterTorus) :
    (costaTorusQuarterTurnIsometry ^ n) (q + r) =
      (costaTorusQuarterTurnIsometry ^ n) q + (costaTorusQuarterTurnIsometry ^ n) r := by
  induction n generalizing q r with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (costaTorusQuarterTurnIsometry ^ n) (costaTorusQuarterTurn (q + r)) = _
    rw [costaTorusQuarterTurn_add, ih]
    rfl

lemma costaFullTorusDihedralMap_add (g : DihedralGroup 4) (q r : CostaParameterTorus) :
    costaFullTorusDihedralMap g (q + r) = costaFullTorusDihedralMap g q + costaFullTorusDihedralMap g r := by
  cases g with
  | r i => exact costaTorusQuarterTurn_pow_add i.val q r
  | sr i =>
    change costaTorusConj ((costaTorusQuarterTurnIsometry ^ i.val) (q + r)) = _
    rw [costaTorusQuarterTurn_pow_add, costaTorusConj_add]
    rfl

lemma costaArticleFullTorusAction_add (e : costaArticleSymmetryGroup) (q r : CostaParameterTorus) :
    costaArticleFullTorusAction e (q + r) =
      costaArticleFullTorusAction e q + costaArticleFullTorusAction e r :=
  costaFullTorusDihedralMap_add (costaArticleDihedralEquiv.symm e) q r

def costaArticleFullTorusAddHom (e : costaArticleSymmetryGroup) :
    CostaParameterTorus →+ CostaParameterTorus :=
  AddMonoidHom.mk' (costaArticleFullTorusAction e) (costaArticleFullTorusAction_add e)

lemma measurePreserving_costaArticleFullTorusAction (e : costaArticleSymmetryGroup) :
    MeasurePreserving (costaArticleFullTorusAction e) costaTorusHaarProbability costaTorusHaarProbability := by
  exact (costaArticleFullTorusAddHom e).measurePreserving
    (costaArticleFullTorusAction e).continuous (costaArticleFullTorusAction e).surjective rfl


end SteklovLean.Costa
