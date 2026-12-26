module

public import SteklovLean.Costa.GlobalSmoothness
public import SteklovLean.Costa.PrimitiveSymmetries
public import SteklovLean.Costa.TorusSymmetryDomains

@[expose] public section

/-! Actual homeomorphisms of the punctured torus and equivariance of its actual Costa map. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set
open scoped ComplexConjugate

lemma costaTorusIota_coe (z : ℂ) :
    costaTorusIota (z : CostaParameterTorus) = ((I * conj z : ℂ) : CostaParameterTorus) := rfl

lemma costaTorusIota_involutive : Function.Involutive costaTorusIota := by
  intro q
  induction q using Quotient.inductionOn with
  | _ z =>
    simp only [costaTorusIota_coe]
    simp [← mul_assoc]

def costaTorusConjHomeomorph : CostaParameterTorus ≃ₜ CostaParameterTorus where
  toFun := costaTorusConj
  invFun := costaTorusConj
  left_inv := costaTorusConj_involutive
  right_inv := costaTorusConj_involutive
  continuous_toFun := continuous_costaTorusConj
  continuous_invFun := continuous_costaTorusConj

def costaTorusQuarterTurnHomeomorph : CostaParameterTorus ≃ₜ CostaParameterTorus where
  toFun := costaTorusQuarterTurn
  invFun q := costaTorusQuarterTurn (costaTorusQuarterTurn (costaTorusQuarterTurn q))
  left_inv := costaTorusQuarterTurn_four
  right_inv := costaTorusQuarterTurn_four
  continuous_toFun := continuous_costaTorusQuarterTurn
  continuous_invFun := continuous_costaTorusQuarterTurn.comp
    (continuous_costaTorusQuarterTurn.comp continuous_costaTorusQuarterTurn)

def costaTorusIotaHomeomorph : CostaParameterTorus ≃ₜ CostaParameterTorus where
  toFun := costaTorusIota
  invFun := costaTorusIota
  left_inv := costaTorusIota_involutive
  right_inv := costaTorusIota_involutive
  continuous_toFun := continuous_costaTorusIota
  continuous_invFun := continuous_costaTorusIota

def costaPuncturedConj : costaRegularTorusOpen ≃ₜ costaRegularTorusOpen :=
  costaTorusConjHomeomorph.subtype (fun q ↦ (costaTorusConj_regular q).symm)

def costaPuncturedQuarterTurn : costaRegularTorusOpen ≃ₜ costaRegularTorusOpen :=
  costaTorusQuarterTurnHomeomorph.subtype (fun q ↦ (costaTorusQuarterTurn_regular q).symm)

def costaPuncturedIota : costaRegularTorusOpen ≃ₜ costaRegularTorusOpen :=
  costaTorusIotaHomeomorph.subtype (fun q ↦ (costaTorusIota_regular q).symm)

lemma costaTorusParametrization_conj (q : CostaParameterTorus) (hq : q ∈ costaRegularTorusDomain) :
    costaTorusParametrization (costaTorusConj q) =
      ![costaTorusParametrization q 0, -costaTorusParametrization q 1, costaTorusParametrization q 2] := by
  induction q using Quotient.inductionOn with
  | _ z =>
    have hz := (mem_costaRegularTorusDomain z).mp hq
    rw [costaTorusConj_coe, costaTorusParametrization_coe ((costaRegularParameters_conj z).mpr hz),
      costaTorusParametrization_coe hz]
    exact costaGlobalParametrization_conj z

lemma costaTorusParametrization_quarterTurn (q : CostaParameterTorus) (hq : q ∈ costaRegularTorusDomain) :
    costaTorusParametrization (costaTorusQuarterTurn q) =
      ![-costaTorusParametrization q 1, costaTorusParametrization q 0, -costaTorusParametrization q 2] := by
  induction q using Quotient.inductionOn with
  | _ z =>
    have hz := (mem_costaRegularTorusDomain z).mp hq
    rw [costaTorusQuarterTurn_coe, costaTorusParametrization_coe ((costaRegularParameters_I_mul z).mpr hz),
      costaTorusParametrization_coe hz]
    exact costaGlobalParametrization_I_mul z


lemma costaSmoothTorusMap_conj (q : costaRegularTorusOpen) :
    costaSmoothTorusMap (costaPuncturedConj q) =
      ![costaSmoothTorusMap q 0, -costaSmoothTorusMap q 1, costaSmoothTorusMap q 2] :=
  costaTorusParametrization_conj q q.property

lemma costaSmoothTorusMap_quarterTurn (q : costaRegularTorusOpen) :
    costaSmoothTorusMap (costaPuncturedQuarterTurn q) =
      ![-costaSmoothTorusMap q 1, costaSmoothTorusMap q 0, -costaSmoothTorusMap q 2] :=
  costaTorusParametrization_quarterTurn q q.property


lemma costaTorusConj_saddle : costaTorusConj (omega : CostaParameterTorus) = (omega : CostaParameterTorus) := by
  rw [costaTorusConj_coe]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change conj omega - omega ∈ squareLattice
  convert squareLattice.neg_mem squarePeriods.ω₂_mem_lattice using 1
  simp [omega, squarePeriods, map_ofNat]
  ring

lemma costaTorusQuarterTurn_saddle :
    costaTorusQuarterTurn (omega : CostaParameterTorus) = (omega : CostaParameterTorus) := by
  rw [costaTorusQuarterTurn_coe]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change I * omega - omega ∈ squareLattice
  convert squareLattice.neg_mem squarePeriods.ω₁_mem_lattice using 1
  simp [omega, squarePeriods]
  ring_nf
  norm_num


end SteklovLean.Costa
