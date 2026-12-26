module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Covering.Quotient
public import SteklovLean.Costa.GlobalParametrization

@[expose] public section

/-! Preservation of the actual regular domain by the square-torus symmetries. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set
open scoped ComplexConjugate

lemma conj_mem_squareLattice_iff (z : ℂ) : conj z ∈ squareLattice ↔ z ∈ squareLattice :=
  ⟨fun h ↦ by simpa using conj_mem_squareLattice h, conj_mem_squareLattice⟩

lemma I_mul_mem_squareLattice_iff (z : ℂ) : I * z ∈ squareLattice ↔ z ∈ squareLattice := by
  refine ⟨fun h ↦ ?_, I_mul_mem_squareLattice⟩
  have hh := squareLattice.neg_mem (I_mul_mem_squareLattice h)
  simpa only [← mul_assoc, I_mul_I, neg_one_mul, neg_neg] using hh

lemma costaRegularParameters_conj (z : ℂ) :
    conj z ∈ costaRegularParameters ↔ z ∈ costaRegularParameters := by
  have h₁ : conj z - 1 / 2 = conj (z - 1 / 2) := by simp [map_ofNat]
  have h₂ : conj z - I / 2 = conj (z - I / 2) - I := by simp [map_ofNat]; ring
  have hi := add_period_mem_squareLattice_iff
    (⟨-I, squareLattice.neg_mem squarePeriods.ω₂_mem_lattice⟩ : squareLattice) (conj (z - I / 2))
  change conj (z - I / 2) - I ∈ squareLattice ↔ conj (z - I / 2) ∈ squareLattice at hi
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [h₁, h₂]
  simp only [hi, conj_mem_squareLattice_iff]

lemma costaRegularParameters_neg (z : ℂ) :
    -z ∈ costaRegularParameters ↔ z ∈ costaRegularParameters := by
  have h₁ : -z - 1 / 2 = -(z - 1 / 2) - 1 := by ring
  have h₂ : -z - I / 2 = -(z - I / 2) - I := by ring
  have hp₁ := add_period_mem_squareLattice_iff
    (⟨-1, squareLattice.neg_mem squarePeriods.ω₁_mem_lattice⟩ : squareLattice) (-(z - 1 / 2))
  have hp₂ := add_period_mem_squareLattice_iff
    (⟨-I, squareLattice.neg_mem squarePeriods.ω₂_mem_lattice⟩ : squareLattice) (-(z - I / 2))
  change -(z - 1 / 2) - 1 ∈ squareLattice ↔ -(z - 1 / 2) ∈ squareLattice at hp₁
  change -(z - I / 2) - I ∈ squareLattice ↔ -(z - I / 2) ∈ squareLattice at hp₂
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [h₁, h₂]
  simp only [hp₁, hp₂, neg_mem_iff]

lemma costaRegularParameters_I_mul (z : ℂ) :
    I * z ∈ costaRegularParameters ↔ z ∈ costaRegularParameters := by
  have h₁ : I * z - 1 / 2 = I * (z - I / 2) - 1 := by ring_nf; simp [I_sq]; ring
  have h₂ : I * z - I / 2 = I * (z - 1 / 2) := by ring
  have hp := add_period_mem_squareLattice_iff
    (⟨-1, squareLattice.neg_mem squarePeriods.ω₁_mem_lattice⟩ : squareLattice) (I * (z - I / 2))
  change I * (z - I / 2) - 1 ∈ squareLattice ↔ I * (z - I / 2) ∈ squareLattice at hp
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [h₁, h₂]
  simp only [hp, I_mul_mem_squareLattice_iff]
  tauto

def costaTorusConj : CostaParameterTorus → CostaParameterTorus :=
  Quotient.lift (fun z : ℂ ↦ ((conj z : ℂ) : CostaParameterTorus)) (by
    intro z w h
    have hm : z - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change conj z - conj w ∈ squareLattice
    simpa only [map_sub] using conj_mem_squareLattice hm)

def costaTorusQuarterTurn : CostaParameterTorus → CostaParameterTorus :=
  Quotient.lift (fun z : ℂ ↦ (I * z : CostaParameterTorus)) (by
    intro z w h
    have hm : z - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change I * z - I * w ∈ squareLattice
    simpa only [mul_sub] using I_mul_mem_squareLattice hm)

lemma costaTorusConj_coe (z : ℂ) : costaTorusConj (z : CostaParameterTorus) = ((conj z : ℂ) : CostaParameterTorus) := rfl
lemma costaTorusQuarterTurn_coe (z : ℂ) :
    costaTorusQuarterTurn (z : CostaParameterTorus) = (I * z : CostaParameterTorus) := rfl

lemma costaTorusConj_involutive : Function.Involutive costaTorusConj := by
  intro q
  induction q using Quotient.inductionOn with | _ z => simp [costaTorusConj_coe]

lemma costaTorusQuarterTurn_four (q : CostaParameterTorus) :
    costaTorusQuarterTurn (costaTorusQuarterTurn (costaTorusQuarterTurn (costaTorusQuarterTurn q))) = q := by
  induction q using Quotient.inductionOn with | _ z =>
    simp only [costaTorusQuarterTurn_coe]
    simp [← mul_assoc]

lemma costaTorusConj_regular (q : CostaParameterTorus) :
    costaTorusConj q ∈ costaRegularTorusDomain ↔ q ∈ costaRegularTorusDomain := by
  induction q using Quotient.inductionOn with
  | _ z => simpa only [costaTorusConj_coe, mem_costaRegularTorusDomain] using costaRegularParameters_conj z

lemma costaTorusQuarterTurn_regular (q : CostaParameterTorus) :
    costaTorusQuarterTurn q ∈ costaRegularTorusDomain ↔ q ∈ costaRegularTorusDomain := by
  induction q using Quotient.inductionOn with
  | _ z => simpa only [costaTorusQuarterTurn_coe, mem_costaRegularTorusDomain] using costaRegularParameters_I_mul z


def costaTorusIota (q : CostaParameterTorus) : CostaParameterTorus :=
  costaTorusQuarterTurn (costaTorusConj q)

lemma costaTorusIota_regular (q : CostaParameterTorus) :
    costaTorusIota q ∈ costaRegularTorusDomain ↔ q ∈ costaRegularTorusDomain := by
  rw [costaTorusIota, costaTorusQuarterTurn_regular, costaTorusConj_regular]


lemma continuous_costaTorusConj : Continuous costaTorusConj := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  change Continuous (fun z : ℂ ↦ ((conj z : ℂ) : CostaParameterTorus))
  exact QuotientAddGroup.continuous_mk.comp Complex.continuous_conj

lemma continuous_costaTorusQuarterTurn : Continuous costaTorusQuarterTurn := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  change Continuous (fun z : ℂ ↦ ((I * z : ℂ) : CostaParameterTorus))
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)

lemma continuous_costaTorusIota : Continuous costaTorusIota :=
  continuous_costaTorusQuarterTurn.comp continuous_costaTorusConj

end SteklovLean.Costa
