module

public import SteklovLean.Costa.AmbientSymmetryGroup
public import SteklovLean.Costa.GlobalHarmonicity

@[expose] public section

/-! Actual flat quotient distances and isometries of the punctured parameter torus. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric
open scoped ComplexConjugate

lemma costaTorus_dist_coe (z w : ℂ) :
    dist (z : CostaParameterTorus) (w : CostaParameterTorus) = infDist (z - w) (squareLattice : Set ℂ) := by
  rw [dist_eq_norm]
  change ‖((z - w : ℂ) : CostaParameterTorus)‖ = _
  exact QuotientAddGroup.norm_mk _

lemma conj_image_squareLattice : (conj : ℂ → ℂ) '' (squareLattice : Set ℂ) = squareLattice := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact conj_mem_squareLattice hw
  · intro hz
    exact ⟨conj z, conj_mem_squareLattice hz, by simp⟩

lemma I_mul_image_squareLattice : (fun z : ℂ ↦ I * z) '' (squareLattice : Set ℂ) = squareLattice := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact I_mul_mem_squareLattice hw
  · intro hz
    refine ⟨-(I * z), squareLattice.neg_mem (I_mul_mem_squareLattice hz), ?_⟩
    simp [← mul_assoc]

lemma isometry_costaTorusConj : Isometry costaTorusConj := by
  apply Isometry.of_dist_eq
  intro q r
  induction q using Quotient.inductionOn with
  | _ z =>
    induction r using Quotient.inductionOn with
    | _ w =>
      rw [costaTorusConj_coe, costaTorusConj_coe, costaTorus_dist_coe, costaTorus_dist_coe, ← map_sub]
      nth_rw 1 [← conj_image_squareLattice]
      exact infDist_image Complex.isometry_conj

lemma isometry_costaTorusQuarterTurn : Isometry costaTorusQuarterTurn := by
  have hI : Isometry (fun z : ℂ ↦ I * z) := by
    apply Isometry.of_dist_eq
    intro z w
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  apply Isometry.of_dist_eq
  intro q r
  induction q using Quotient.inductionOn with
  | _ z =>
    induction r using Quotient.inductionOn with
    | _ w =>
      rw [costaTorusQuarterTurn_coe, costaTorusQuarterTurn_coe, costaTorus_dist_coe,
        costaTorus_dist_coe, ← mul_sub]
      nth_rw 1 [← I_mul_image_squareLattice]
      exact infDist_image hI


def costaTorusConjIsometry : CostaParameterTorus ≃ᵢ CostaParameterTorus where
  toEquiv := costaTorusConjHomeomorph.toEquiv
  isometry_toFun := isometry_costaTorusConj

def costaTorusQuarterTurnIsometry : CostaParameterTorus ≃ᵢ CostaParameterTorus where
  toEquiv := costaTorusQuarterTurnHomeomorph.toEquiv
  isometry_toFun := isometry_costaTorusQuarterTurn

lemma isometry_costaPuncturedConj : Isometry costaPuncturedConj := by
  apply Isometry.of_dist_eq
  intro q r
  exact isometry_costaTorusConj.dist_eq q.val r.val

lemma isometry_costaPuncturedQuarterTurn : Isometry costaPuncturedQuarterTurn := by
  apply Isometry.of_dist_eq
  intro q r
  exact isometry_costaTorusQuarterTurn.dist_eq q.val r.val


lemma isometry_costaPuncturedQuarterTurn_pow (n : ℕ) : Isometry (costaPuncturedQuarterTurn ^ n) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih =>
    change Isometry (fun q ↦ (costaPuncturedQuarterTurn ^ n) (costaPuncturedQuarterTurn q))
    exact ih.comp isometry_costaPuncturedQuarterTurn

lemma isometry_costaPuncturedDihedralMap (g : DihedralGroup 4) : Isometry (costaPuncturedDihedralMap g) := by
  cases g with
  | r i => exact isometry_costaPuncturedQuarterTurn_pow i.val
  | sr i => exact isometry_costaPuncturedConj.comp (isometry_costaPuncturedQuarterTurn_pow i.val)

def costaPuncturedDihedralIsometry (g : DihedralGroup 4) : costaRegularTorusOpen ≃ᵢ costaRegularTorusOpen where
  toEquiv := (costaPuncturedDihedralMap g).toEquiv
  isometry_toFun := isometry_costaPuncturedDihedralMap g

end SteklovLean.Costa
