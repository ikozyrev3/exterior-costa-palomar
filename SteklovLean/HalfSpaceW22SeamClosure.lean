module

public import SteklovLean.EuclideanClosable
public import SteklovLean.HalfSpaceW22Extension

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

/-!
# The coordinate axes of the plane

`coordinateAxis i` is the `i`th standard vector of the coordinate plane. The module contains no
statement on weak derivatives.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceW22SeamClosure

open SteklovLean
open SteklovLean.WeakDeriv
open SteklovLean.HalfSpaceW22Extension

noncomputable def coordinateAxis (i : Fin 2) : CoordinatePlane :=
  fun j ↦ if i = j then 1 else 0

@[simp] theorem coordinateAxis_apply (i j : Fin 2) : coordinateAxis i j = if i = j then 1 else 0 := by
  rfl

noncomputable def normalRescaleCLM (r : ℝ) : CoordinatePlane →L[ℝ] CoordinatePlane :=
  LinearMap.toContinuousLinearMap (normalRescale r)

@[simp] theorem normalRescaleCLM_apply (r : ℝ) (x : CoordinatePlane) :
    normalRescaleCLM r x = normalRescale r x := rfl

def directionScale (r : ℝ) (i : Fin 2) : ℝ := if i = 0 then -r else 1

theorem normalRescale_inv_apply_axis {r : ℝ} (_hr : r ≠ 0) (i : Fin 2) :
    normalRescale r⁻¹ (coordinateAxis i) = directionScale r i • coordinateAxis i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [coordinateAxis, directionScale, normalRescale_apply_zero,
      normalRescale_apply_one]

theorem normalRescale_inv_comp {r : ℝ} (hr : r ≠ 0) (x : CoordinatePlane) :
    normalRescale r⁻¹ (normalRescale r x) = x := by
  funext i
  fin_cases i
  · simp [normalRescale_apply_zero, hr]
  · simp [normalRescale_apply_one]

noncomputable def normalRescaleLinearEquiv (r : ℝ) (hr : r ≠ 0) :
    CoordinatePlane ≃ₗ[ℝ] CoordinatePlane where
  toLinearMap := normalRescale r
  invFun := normalRescale r⁻¹
  left_inv x := by
    funext i
    fin_cases i
    · simp [normalRescale_apply_zero, hr]
    · simp [normalRescale_apply_one]
  right_inv x := by
    funext i
    fin_cases i
    · simp [normalRescale_apply_zero, hr]
    · simp [normalRescale_apply_one]

noncomputable def normalRescaleContinuousLinearEquiv (r : ℝ) (hr : r ≠ 0) :
    CoordinatePlane ≃L[ℝ] CoordinatePlane :=
  (normalRescaleLinearEquiv r hr).toContinuousLinearEquiv

@[simp] theorem normalRescaleContinuousLinearEquiv_apply (r : ℝ) (hr : r ≠ 0)
    (x : CoordinatePlane) : normalRescaleContinuousLinearEquiv r hr x = normalRescale r x := rfl

def pullbackTest (r : ℝ) (φ : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  φ ∘ normalRescaleCLM r⁻¹

theorem contDiff_pullbackTest {r : ℝ} {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (pullbackTest r φ) := by
  exact hφ.comp (normalRescaleCLM r⁻¹).contDiff

theorem hasCompactSupport_pullbackTest {r : ℝ} (hr : r ≠ 0)
    {φ : CoordinatePlane → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (pullbackTest r φ) := by
  change HasCompactSupport (φ ∘ normalRescaleCLM r⁻¹)
  convert hφc.comp_homeomorph
      (normalRescaleContinuousLinearEquiv r⁻¹ (inv_ne_zero hr)).toHomeomorph using 1
  funext x
  rfl

theorem fderiv_pullbackTest_axis {r : ℝ} (hr : r ≠ 0)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : CoordinatePlane) (i : Fin 2) :
    fderiv ℝ (pullbackTest r φ) x (coordinateAxis i) =
      directionScale r i * fderiv ℝ φ (normalRescale r⁻¹ x) (coordinateAxis i) := by
  have hcomp := fderiv_comp x
    (hφ.differentiable (by simp)).differentiableAt
    (normalRescaleCLM r⁻¹).differentiableAt
  unfold pullbackTest
  rw [hcomp]
  simp only [normalRescaleCLM_apply,
    ContinuousLinearMap.comp_apply, (normalRescaleCLM r⁻¹).fderiv]
  rw [normalRescale_inv_apply_axis hr]
  exact map_smul _ _ _

def boundaryPlane : Set CoordinatePlane := {x | x 0 = 0}

theorem volume_boundaryPlane : (volume : Measure CoordinatePlane) boundaryPlane = 0 := by
  rw [show (volume : Measure CoordinatePlane) = Measure.pi (fun _ : Fin 2 ↦ volume) from volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0 0

theorem upperHalfPlane_ae_eq_openUpperHalfPlane :
    upperHalfPlane =ᵐ[(volume : Measure CoordinatePlane)] openUpperHalfPlane := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · apply measure_mono_null (t := boundaryPlane) _ volume_boundaryPlane
    intro x hx
    change 0 ≤ x 0 ∧ ¬ 0 < x 0 at hx
    change x 0 = 0
    exact le_antisymm (not_lt.mp hx.2) hx.1
  · have hempty : openUpperHalfPlane \ upperHalfPlane = (∅ : Set CoordinatePlane) := by
      ext x
      change (0 < x 0 ∧ ¬ 0 ≤ x 0) ↔ False
      constructor
      · rintro ⟨hpos, hnot⟩
        exact (hnot hpos.le).elim
      · intro h
        exact h.elim
    rw [hempty, measure_empty]

theorem restrict_openUpperHalfPlane_eq_upperHalfPlane :
    (volume : Measure CoordinatePlane).restrict openUpperHalfPlane =
      volume.restrict upperHalfPlane := by
  exact Measure.restrict_congr_set upperHalfPlane_ae_eq_openUpperHalfPlane.symm

/-- Change variables from the lower half-plane to the upper half-plane.  The scalar `r` is the
actual inverse-determinant factor, not a separately assumed comparison constant. -/
theorem integral_comp_normalRescale_restrict_openLower {r : ℝ} (hr : 0 < r)
    {F : CoordinatePlane → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict upperHalfPlane)) :
    ∫ x, F (normalRescale r x) ∂(volume.restrict openLowerHalfPlane) =
      r * ∫ y, F y ∂(volume.restrict upperHalfPlane) := by
  have hFmap : AEStronglyMeasurable F
      (Measure.map (normalRescale r) (volume.restrict openLowerHalfPlane)) := by
    rw [map_normalRescale_restrict_openLower hr,
      restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact hF.smul_measure (ENNReal.ofReal r)
  calc
    ∫ x, F (normalRescale r x) ∂(volume.restrict openLowerHalfPlane) =
        ∫ y, F y ∂(Measure.map (normalRescale r)
          (volume.restrict openLowerHalfPlane)) := by
      symm
      exact integral_map
        (LinearMap.continuous_of_finiteDimensional (normalRescale r)).aemeasurable hFmap
    _ = ∫ y, F y ∂(ENNReal.ofReal r • volume.restrict upperHalfPlane) := by
      rw [map_normalRescale_restrict_openLower hr,
        restrict_openUpperHalfPlane_eq_upperHalfPlane]
    _ = r * ∫ y, F y ∂(volume.restrict upperHalfPlane) := by
      rw [integral_smul_measure]
      simp [ENNReal.toReal_ofReal hr.le]

def jacobianDirectionScale (r : ℝ) (i : Fin 2) : ℝ := if i = 0 then -1 else r

/-- Change variables in exactly the pairing that occurs in weak differentiation.  A normal
derivative contributes `-1`; a tangential derivative contributes the Jacobian `r`. -/
theorem integral_comp_mul_fderiv_axis_restrict_openLower {r : ℝ} (hr : 0 < r)
    {q φ : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane))
    (hφ : ContDiff ℝ ∞ φ) (_hφc : HasCompactSupport φ) (i : Fin 2) :
    ∫ x, q (normalRescale r x) * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict openLowerHalfPlane) =
      jacobianDirectionScale r i *
        ∫ y, q y * fderiv ℝ (pullbackTest r φ) y (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) := by
  let dφ : CoordinatePlane → ℝ := fun y ↦
    fderiv ℝ φ (normalRescale r⁻¹ y) (coordinateAxis i)
  have hdφcont : Continuous dφ := by
    exact ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous.comp
      (normalRescaleCLM r⁻¹).continuous)
  have hprod : AEStronglyMeasurable (fun y ↦ q y * dφ y)
      (volume.restrict upperHalfPlane) := by
    exact hq.aestronglyMeasurable.mul hdφcont.aestronglyMeasurable
  have hfun : (fun x ↦ q (normalRescale r x) * fderiv ℝ φ x (coordinateAxis i)) =
      (fun y ↦ q y * dφ y) ∘ normalRescale r := by
    funext x
    simp only [Function.comp_apply, dφ, normalRescale_inv_comp hr.ne']
  rw [hfun]
  change (∫ x, (fun y ↦ q y * dφ y) (normalRescale r x)
      ∂(volume.restrict openLowerHalfPlane)) = _
  rw [integral_comp_normalRescale_restrict_openLower hr hprod]
  calc
    r * ∫ y, q y * dφ y ∂(volume.restrict upperHalfPlane) =
        ∫ y, r * (q y * dφ y) ∂(volume.restrict upperHalfPlane) := by
      rw [integral_const_mul]
    _ = ∫ y, jacobianDirectionScale r i *
          (q y * fderiv ℝ (pullbackTest r φ) y (coordinateAxis i))
          ∂(volume.restrict upperHalfPlane) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hpull := fderiv_pullbackTest_axis hr.ne' hφ y i
      fin_cases i
      · norm_num [jacobianDirectionScale, directionScale, dφ] at hpull ⊢
        rw [hpull]
        ring
      · norm_num [jacobianDirectionScale, directionScale, dφ] at hpull ⊢
        rw [hpull]
        exact Or.inl (Or.inl rfl)
    _ = jacobianDirectionScale r i *
        ∫ y, q y * fderiv ℝ (pullbackTest r φ) y (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) := by
      rw [integral_const_mul]

theorem integral_comp_mul_restrict_openLower {r : ℝ} (hr : 0 < r)
    {q φ : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane))
    (hφ : Continuous φ) :
    ∫ x, q (normalRescale r x) * φ x ∂(volume.restrict openLowerHalfPlane) =
      r * ∫ y, q y * pullbackTest r φ y ∂(volume.restrict upperHalfPlane) := by
  let pφ : CoordinatePlane → ℝ := fun y ↦ φ (normalRescale r⁻¹ y)
  have hpφcont : Continuous pφ := hφ.comp (normalRescaleCLM r⁻¹).continuous
  have hprod : AEStronglyMeasurable (fun y ↦ q y * pφ y)
      (volume.restrict upperHalfPlane) :=
    hq.aestronglyMeasurable.mul hpφcont.aestronglyMeasurable
  have hfun : (fun x ↦ q (normalRescale r x) * φ x) =
      (fun y ↦ q y * pφ y) ∘ normalRescale r := by
    funext x
    simp only [Function.comp_apply, pφ, normalRescale_inv_comp hr.ne']
  rw [hfun]
  change (∫ x, (fun y ↦ q y * pφ y) (normalRescale r x)
      ∂(volume.restrict openLowerHalfPlane)) = _
  rw [integral_comp_normalRescale_restrict_openLower hr hprod]
  rfl

def boundaryPoint (t : ℝ) : CoordinatePlane := fun i ↦ if i = 0 then 0 else t

def boundaryPairing (trace : ℝ → ℝ) (φ : CoordinatePlane → ℝ) : ℝ :=
  ∫ t, trace t * φ (boundaryPoint t)

@[simp] theorem normalRescale_boundaryPoint (r t : ℝ) :
    normalRescale r (boundaryPoint t) = boundaryPoint t := by
  funext i
  fin_cases i <;> simp [boundaryPoint, normalRescale_apply_zero, normalRescale_apply_one]

theorem boundaryPairing_pullbackTest (r : ℝ) (trace : ℝ → ℝ)
    (φ : CoordinatePlane → ℝ) :
    boundaryPairing trace (pullbackTest r φ) = boundaryPairing trace φ := by
  apply integral_congr_ae
  exact .of_forall fun t ↦ by
    simp [pullbackTest]


/-- Split a whole-plane volume integral into its upper- and open-lower-half-plane parts.  The two
sets partition the plane (their common boundary is `volume`-null but here they already tile it up
to the closed/open convention), so no measure is lost. -/
theorem integral_split_upper_lower {F : CoordinatePlane → ℝ}
    (hF : Integrable F (volume : Measure CoordinatePlane)) :
    ∫ x, F x ∂(volume : Measure CoordinatePlane) =
      ∫ x, F x ∂(volume.restrict upperHalfPlane) +
        ∫ x, F x ∂(volume.restrict openLowerHalfPlane) := by
  have hcompl : upperHalfPlaneᶜ = openLowerHalfPlane := by
    ext x
    simp [upperHalfPlane, openLowerHalfPlane]
  rw [← integral_add_compl measurableSet_upperHalfPlane hF, hcompl]


end SteklovLean.HalfSpaceW22SeamClosure

section AxiomCheck


end AxiomCheck
