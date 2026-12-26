module

public import SteklovLean.Costa.AmbientSymmetryGroup

@[expose] public section

/-! Identification with the article's three generators and its vertical character. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set

def costaAmbientSigmaOne : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient := costaDihedralRepresentation (.sr 2)
def costaAmbientSigmaTwo : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient := costaDihedralRepresentation (.sr 0)
def costaAmbientTau : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient := costaDihedralRepresentation (.sr 3)

lemma costaAmbientSigmaOne_apply (v : CostaAmbient) :
    costaAmbientSigmaOne v = WithLp.toLp 2 ![-v 0, v 1, v 2] := by
  change (costaAmbientReflection * costaAmbientRotation ^ 2) v = _
  ext j
  fin_cases j <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]

lemma costaAmbientSigmaTwo_eq : costaAmbientSigmaTwo = costaAmbientReflection := by
  change costaAmbientReflection * costaAmbientRotation ^ 0 = _
  simp

lemma costaAmbientTau_apply (v : CostaAmbient) :
    costaAmbientTau v = WithLp.toLp 2 ![v 1, v 0, -v 2] := by
  change (costaAmbientReflection * costaAmbientRotation ^ 3) v = _
  ext j
  fin_cases j <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]

lemma costaAmbientRotation_eq_sigmaOne_mul_tau :
    costaAmbientRotation = costaAmbientSigmaOne * costaAmbientTau := by
  have h : (DihedralGroup.sr 2 : DihedralGroup 4) * .sr 3 = .r 1 := by decide
  have hh := congrArg costaDihedralRepresentation h
  rw [map_mul] at hh
  exact hh.symm

def costaArticleSymmetryGroup : Subgroup (CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient) :=
  Subgroup.closure {costaAmbientSigmaOne, costaAmbientSigmaTwo, costaAmbientTau}

lemma costaArticleSymmetryGroup_eq : costaArticleSymmetryGroup = costaAmbientSymmetryGroup := by
  have h₁ : costaAmbientSigmaOne ∈ costaArticleSymmetryGroup := Subgroup.subset_closure (by simp)
  have h₂ : costaAmbientSigmaTwo ∈ costaArticleSymmetryGroup := Subgroup.subset_closure (by simp)
  have ht : costaAmbientTau ∈ costaArticleSymmetryGroup := Subgroup.subset_closure (by simp)
  have hR : costaAmbientRotation ∈ costaArticleSymmetryGroup := by
    rw [costaAmbientRotation_eq_sigmaOne_mul_tau]
    exact costaArticleSymmetryGroup.mul_mem h₁ ht
  have hC : costaAmbientReflection ∈ costaArticleSymmetryGroup := costaAmbientSigmaTwo_eq ▸ h₂
  apply le_antisymm
  · apply (Subgroup.closure_le costaAmbientSymmetryGroup).mpr
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨.sr 2, rfl⟩
    · exact ⟨.sr 0, rfl⟩
    · exact ⟨.sr 3, rfl⟩
  · rintro e ⟨g, rfl⟩
    cases g with
    | r i => exact costaArticleSymmetryGroup.pow_mem hR i.val
    | sr i => exact costaArticleSymmetryGroup.mul_mem hC (costaArticleSymmetryGroup.pow_mem hR i.val)

lemma costaArticleSymmetryGroup_card : Nat.card costaArticleSymmetryGroup = 8 := by
  rw [costaArticleSymmetryGroup_eq]
  exact costaAmbientSymmetryGroup_card

lemma costaAmbientRotation_pow_vertical (n : ℕ) (v : CostaAmbient) :
    ((costaAmbientRotation ^ n) v) 2 = (-1 : ℝ) ^ n * v 2 := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [ih, costaAmbientRotation_apply]
    simp

def costaDihedralCharacter (g : DihedralGroup 4) : ℝ :=
  costaDihedralRepresentation g (WithLp.toLp 2 ![0, 0, 1]) 2

lemma costaDihedralCharacter_r (i : ZMod 4) : costaDihedralCharacter (.r i) = (-1 : ℝ) ^ i.val := by
  change ((costaAmbientRotation ^ i.val) (WithLp.toLp 2 ![0, 0, 1])) 2 = _
  rw [costaAmbientRotation_pow_vertical]
  simp

lemma costaDihedralCharacter_sr (i : ZMod 4) : costaDihedralCharacter (.sr i) = (-1 : ℝ) ^ i.val := by
  change costaAmbientReflection ((costaAmbientRotation ^ i.val) (WithLp.toLp 2 ![0, 0, 1])) 2 = _
  rw [costaAmbientReflection_apply]
  change ((costaAmbientRotation ^ i.val) (WithLp.toLp 2 ![0, 0, 1])) 2 = _
  rw [costaAmbientRotation_pow_vertical]
  simp

lemma costaDihedralRepresentation_vertical (g : DihedralGroup 4) (v : CostaAmbient) :
    costaDihedralRepresentation g v 2 = costaDihedralCharacter g * v 2 := by
  cases g with
  | r i => exact (costaAmbientRotation_pow_vertical i.val v).trans (by rw [costaDihedralCharacter_r])
  | sr i =>
    change costaAmbientReflection ((costaAmbientRotation ^ i.val) v) 2 = _
    rw [costaAmbientReflection_apply]
    change ((costaAmbientRotation ^ i.val) v) 2 = _
    rw [costaAmbientRotation_pow_vertical, costaDihedralCharacter_sr]

lemma costaDihedralCharacter_mul (g h : DihedralGroup 4) :
    costaDihedralCharacter (g * h) = costaDihedralCharacter g * costaDihedralCharacter h := by
  unfold costaDihedralCharacter at ⊢
  rw [map_mul]
  change costaDihedralRepresentation g
    (costaDihedralRepresentation h (WithLp.toLp 2 ![0, 0, 1])) 2 = _
  rw [costaDihedralRepresentation_vertical]
  rfl


lemma costaDihedralCharacter_sign (g : DihedralGroup 4) :
    costaDihedralCharacter g = 1 ∨ costaDihedralCharacter g = -1 := by
  have hsq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    calc
      _ = ((-1 : ℝ) ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 1 := by simp
  cases g with
  | r i => rw [costaDihedralCharacter_r]; exact sq_eq_one_iff.mp (hsq i.val)
  | sr i => rw [costaDihedralCharacter_sr]; exact sq_eq_one_iff.mp (hsq i.val)


lemma costaDihedralCharacter_named_generators :
    costaDihedralCharacter (.sr 2) = 1 ∧ costaDihedralCharacter (.sr 0) = 1 ∧
      costaDihedralCharacter (.sr 3) = -1 := by
  simp only [costaDihedralCharacter_sr]
  change ((-1 : ℝ) ^ 2 = 1) ∧ ((-1 : ℝ) ^ 0 = 1) ∧ ((-1 : ℝ) ^ 3 = -1)
  norm_num


lemma costaArticleSymmetryGroup_preimage (e : costaArticleSymmetryGroup) :
    ∃ g : DihedralGroup 4, costaDihedralRepresentation g = (e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient) := by
  have he : e.val ∈ costaAmbientSymmetryGroup := costaArticleSymmetryGroup_eq.le e.property
  exact he

def costaArticleCharacter (e : costaArticleSymmetryGroup) : ℝ :=
  e.val (WithLp.toLp 2 ![0, 0, 1]) 2

def costaArticleCharacterHom : costaArticleSymmetryGroup →* ℝ where
  toFun := costaArticleCharacter
  map_one' := rfl
  map_mul' e f := by
    obtain ⟨g, hg⟩ := costaArticleSymmetryGroup_preimage e
    obtain ⟨h, hh⟩ := costaArticleSymmetryGroup_preimage f
    change ((e.val * f.val) (WithLp.toLp 2 ![0, 0, 1])) 2 =
      e.val (WithLp.toLp 2 ![0, 0, 1]) 2 * f.val (WithLp.toLp 2 ![0, 0, 1]) 2
    rw [← hg, ← hh, ← map_mul]
    exact costaDihedralCharacter_mul g h

lemma costaArticleCharacter_sign (e : costaArticleSymmetryGroup) :
    costaArticleCharacter e = 1 ∨ costaArticleCharacter e = -1 := by
  obtain ⟨g, hg⟩ := costaArticleSymmetryGroup_preimage e
  unfold costaArticleCharacter
  rw [← hg]
  exact costaDihedralCharacter_sign g


end SteklovLean.Costa
