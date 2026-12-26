module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.EuclideanParametrization
public import SteklovLean.Costa.TorusSymmetryEquivariance

@[expose] public section

/-! Orthogonal ambient generators and the eight-element Costa symmetry representation. -/
noncomputable section
namespace SteklovLean.Costa
open Complex
open scoped RealInnerProductSpace

def costaAmbientRotationLinear : CostaAmbient ≃ₗ[ℝ] CostaAmbient where
  toFun v := WithLp.toLp 2 ![-v 1, v 0, -v 2]
  invFun v := WithLp.toLp 2 ![v 1, -v 0, -v 2]
  left_inv v := by ext j; fin_cases j <;> simp
  right_inv v := by ext j; fin_cases j <;> simp
  map_add' v w := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' a v := by ext j; fin_cases j <;> simp

def costaAmbientReflectionLinear : CostaAmbient ≃ₗ[ℝ] CostaAmbient where
  toFun v := WithLp.toLp 2 ![v 0, -v 1, v 2]
  invFun v := WithLp.toLp 2 ![v 0, -v 1, v 2]
  left_inv v := by ext j; fin_cases j <;> simp
  right_inv v := by ext j; fin_cases j <;> simp
  map_add' v w := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' a v := by ext j; fin_cases j <;> simp

def costaAmbientRotation : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient :=
  costaAmbientRotationLinear.isometryOfInner (by
    intro v w
    simp [costaAmbientRotationLinear, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring)

def costaAmbientReflection : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient :=
  costaAmbientReflectionLinear.isometryOfInner (by
    intro v w
    simp [costaAmbientReflectionLinear, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three])

lemma costaAmbientRotation_apply (v : CostaAmbient) :
    costaAmbientRotation v = WithLp.toLp 2 ![-v 1, v 0, -v 2] := rfl
lemma costaAmbientReflection_apply (v : CostaAmbient) :
    costaAmbientReflection v = WithLp.toLp 2 ![v 0, -v 1, v 2] := rfl

def costaDihedralMap : DihedralGroup 4 → (CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient)
  | .r i => costaAmbientRotation ^ i.val
  | .sr i => costaAmbientReflection * costaAmbientRotation ^ i.val

-- One uniform simplification set is shared by all finite multiplication cases.
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
lemma costaDihedralMap_mul (g h : DihedralGroup 4) :
    costaDihedralMap (g * h) = costaDihedralMap g * costaDihedralMap h := by
  cases g with
  | r i =>
    cases h with
    | r j =>
      fin_cases i <;> fin_cases j
      · change costaAmbientRotation ^ 0 = costaAmbientRotation ^ 0 * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = costaAmbientRotation ^ 0 * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = costaAmbientRotation ^ 0 * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = costaAmbientRotation ^ 0 * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = costaAmbientRotation ^ 1 * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = costaAmbientRotation ^ 1 * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = costaAmbientRotation ^ 1 * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 0 = costaAmbientRotation ^ 1 * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = costaAmbientRotation ^ 2 * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = costaAmbientRotation ^ 2 * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 0 = costaAmbientRotation ^ 2 * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = costaAmbientRotation ^ 2 * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = costaAmbientRotation ^ 3 * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 0 = costaAmbientRotation ^ 3 * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = costaAmbientRotation ^ 3 * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = costaAmbientRotation ^ 3 * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
    | sr j =>
      fin_cases i <;> fin_cases j
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = costaAmbientRotation ^ 0 * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = costaAmbientRotation ^ 0 * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = costaAmbientRotation ^ 0 * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = costaAmbientRotation ^ 0 * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = costaAmbientRotation ^ 1 * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = costaAmbientRotation ^ 1 * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = costaAmbientRotation ^ 1 * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = costaAmbientRotation ^ 1 * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = costaAmbientRotation ^ 2 * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = costaAmbientRotation ^ 2 * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = costaAmbientRotation ^ 2 * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = costaAmbientRotation ^ 2 * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = costaAmbientRotation ^ 3 * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = costaAmbientRotation ^ 3 * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = costaAmbientRotation ^ 3 * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = costaAmbientRotation ^ 3 * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
  | sr i =>
    cases h with
    | r j =>
      fin_cases i <;> fin_cases j
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = (costaAmbientReflection * costaAmbientRotation ^ 0) * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = (costaAmbientReflection * costaAmbientRotation ^ 0) * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = (costaAmbientReflection * costaAmbientRotation ^ 0) * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = (costaAmbientReflection * costaAmbientRotation ^ 0) * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = (costaAmbientReflection * costaAmbientRotation ^ 1) * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = (costaAmbientReflection * costaAmbientRotation ^ 1) * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = (costaAmbientReflection * costaAmbientRotation ^ 1) * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = (costaAmbientReflection * costaAmbientRotation ^ 1) * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = (costaAmbientReflection * costaAmbientRotation ^ 2) * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = (costaAmbientReflection * costaAmbientRotation ^ 2) * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = (costaAmbientReflection * costaAmbientRotation ^ 2) * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = (costaAmbientReflection * costaAmbientRotation ^ 2) * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 3) = (costaAmbientReflection * costaAmbientRotation ^ 3) * costaAmbientRotation ^ 0
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 0) = (costaAmbientReflection * costaAmbientRotation ^ 3) * costaAmbientRotation ^ 1
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 1) = (costaAmbientReflection * costaAmbientRotation ^ 3) * costaAmbientRotation ^ 2
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change (costaAmbientReflection * costaAmbientRotation ^ 2) = (costaAmbientReflection * costaAmbientRotation ^ 3) * costaAmbientRotation ^ 3
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
    | sr j =>
      fin_cases i <;> fin_cases j
      · change costaAmbientRotation ^ 0 = (costaAmbientReflection * costaAmbientRotation ^ 0) * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = (costaAmbientReflection * costaAmbientRotation ^ 0) * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = (costaAmbientReflection * costaAmbientRotation ^ 0) * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = (costaAmbientReflection * costaAmbientRotation ^ 0) * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = (costaAmbientReflection * costaAmbientRotation ^ 1) * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 0 = (costaAmbientReflection * costaAmbientRotation ^ 1) * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = (costaAmbientReflection * costaAmbientRotation ^ 1) * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = (costaAmbientReflection * costaAmbientRotation ^ 1) * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = (costaAmbientReflection * costaAmbientRotation ^ 2) * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = (costaAmbientReflection * costaAmbientRotation ^ 2) * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 0 = (costaAmbientReflection * costaAmbientRotation ^ 2) * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = (costaAmbientReflection * costaAmbientRotation ^ 2) * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 1 = (costaAmbientReflection * costaAmbientRotation ^ 3) * (costaAmbientReflection * costaAmbientRotation ^ 0)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 2 = (costaAmbientReflection * costaAmbientRotation ^ 3) * (costaAmbientReflection * costaAmbientRotation ^ 1)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 3 = (costaAmbientReflection * costaAmbientRotation ^ 3) * (costaAmbientReflection * costaAmbientRotation ^ 2)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]
      · change costaAmbientRotation ^ 0 = (costaAmbientReflection * costaAmbientRotation ^ 3) * (costaAmbientReflection * costaAmbientRotation ^ 3)
        ext v k
        fin_cases k <;> simp [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply]

def costaDihedralRepresentation : DihedralGroup 4 →* (CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient) where
  toFun := costaDihedralMap
  map_one' := rfl
  map_mul' := costaDihedralMap_mul

lemma costaDihedralRepresentation_injective : Function.Injective costaDihedralRepresentation := by
  apply (injective_iff_map_eq_one costaDihedralRepresentation).mpr
  intro g hg
  cases g with
  | r i =>
    fin_cases i
    · rfl
    · change costaAmbientRotation ^ 1 = 1 at hg
      have h₀ := congrArg (fun e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient ↦ e (WithLp.toLp 2 ![1, 0, 0]) 0) hg
      norm_num [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply] at h₀
    · change costaAmbientRotation ^ 2 = 1 at hg
      have h₀ := congrArg (fun e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient ↦ e (WithLp.toLp 2 ![1, 0, 0]) 0) hg
      norm_num [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply] at h₀
    · change costaAmbientRotation ^ 3 = 1 at hg
      have h₀ := congrArg (fun e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient ↦ e (WithLp.toLp 2 ![1, 0, 0]) 0) hg
      norm_num [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply] at h₀
  | sr i =>
    fin_cases i
    · change costaAmbientReflection * costaAmbientRotation ^ 0 = 1 at hg
      have h₁ := congrArg (fun e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient ↦ e (WithLp.toLp 2 ![0, 1, 0]) 1) hg
      norm_num [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply] at h₁
    · change costaAmbientReflection * costaAmbientRotation ^ 1 = 1 at hg
      have h₀ := congrArg (fun e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient ↦ e (WithLp.toLp 2 ![1, 0, 0]) 0) hg
      norm_num [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply] at h₀
    · change costaAmbientReflection * costaAmbientRotation ^ 2 = 1 at hg
      have h₀ := congrArg (fun e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient ↦ e (WithLp.toLp 2 ![1, 0, 0]) 0) hg
      norm_num [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply] at h₀
    · change costaAmbientReflection * costaAmbientRotation ^ 3 = 1 at hg
      have h₀ := congrArg (fun e : CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient ↦ e (WithLp.toLp 2 ![1, 0, 0]) 0) hg
      norm_num [pow_succ, costaAmbientRotation_apply, costaAmbientReflection_apply] at h₀

def costaAmbientSymmetryGroup : Subgroup (CostaAmbient ≃ₗᵢ[ℝ] CostaAmbient) :=
  costaDihedralRepresentation.range

lemma costaAmbientSymmetryGroup_card : Nat.card costaAmbientSymmetryGroup = 8 := by
  have h := Nat.card_congr (Equiv.ofInjective costaDihedralRepresentation costaDihedralRepresentation_injective)
  change Nat.card (Set.range costaDihedralRepresentation) = 8
  rw [← h, DihedralGroup.nat_card]

lemma costaEuclideanTorusMap_rotation (q : costaRegularTorusOpen) :
    costaEuclideanTorusMap (costaPuncturedQuarterTurn q) = costaAmbientRotation (costaEuclideanTorusMap q) := by
  unfold costaEuclideanTorusMap
  rw [costaSmoothTorusMap_quarterTurn, costaAmbientRotation_apply]
  rfl

lemma costaEuclideanTorusMap_reflection (q : costaRegularTorusOpen) :
    costaEuclideanTorusMap (costaPuncturedConj q) = costaAmbientReflection (costaEuclideanTorusMap q) := by
  unfold costaEuclideanTorusMap
  rw [costaSmoothTorusMap_conj, costaAmbientReflection_apply]
  rfl

lemma costaEuclideanTorusMap_rotation_pow (n : ℕ) (q : costaRegularTorusOpen) :
    costaEuclideanTorusMap ((costaPuncturedQuarterTurn ^ n) q) =
      (costaAmbientRotation ^ n) (costaEuclideanTorusMap q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ, Homeomorph.mul_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [ih, costaEuclideanTorusMap_rotation]

def costaPuncturedDihedralMap : DihedralGroup 4 → (costaRegularTorusOpen ≃ₜ costaRegularTorusOpen)
  | .r i => costaPuncturedQuarterTurn ^ i.val
  | .sr i => costaPuncturedConj * costaPuncturedQuarterTurn ^ i.val

lemma costaEuclideanTorusMap_dihedral (g : DihedralGroup 4) (q : costaRegularTorusOpen) :
    costaEuclideanTorusMap (costaPuncturedDihedralMap g q) =
      costaDihedralRepresentation g (costaEuclideanTorusMap q) := by
  cases g with
  | r i => exact costaEuclideanTorusMap_rotation_pow i.val q
  | sr i =>
    change costaEuclideanTorusMap (costaPuncturedConj ((costaPuncturedQuarterTurn ^ i.val) q)) =
      costaAmbientReflection ((costaAmbientRotation ^ i.val) (costaEuclideanTorusMap q))
    rw [costaEuclideanTorusMap_reflection, costaEuclideanTorusMap_rotation_pow]


end SteklovLean.Costa
