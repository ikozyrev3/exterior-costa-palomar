module

public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Costa.GlobalMinimality

@[expose] public section

/-! The exact spherical meridian field used by the article near the Costa saddle. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped ContDiff
open scoped RealInnerProductSpace
open scoped Topology

/-- The upward unit vector in the article's ambient coordinates. -/
def costaVerticalUnitDirection : CostaAmbient :=
  costaAmbientCoordinates ![0, 0, 1]

/-- The article's uncut meridian field, defined away from the origin by
`e₃ - (x₃ / |x|²) x`.  This is the field used in the region where the article's
cutoff is identically one. -/
def costaSphericalMeridianField (x : CostaAmbient) : CostaAmbient :=
  costaVerticalUnitDirection - (x 2 / ‖x‖ ^ 2) • x

/-- The uncut article field is smooth on the punctured ambient space.  This
records the regularity needed for local ODE theory; it does not claim a smooth
extension through the singular origin or construct the article's cutoff
field. -/
theorem costaSphericalMeridianField_contDiffOn :
    ContDiffOn ℝ ∞ costaSphericalMeridianField {x : CostaAmbient | x ≠ 0} := by
  let S : Set CostaAmbient := {x | x ≠ 0}
  have hcoord : ContDiff ℝ ∞ (fun x : CostaAmbient => x 2) := by
    change ContDiff ℝ ∞ ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘
      fun x : CostaAmbient => costaAmbientCoordinates.symm x)
    exact (ContinuousLinearMap.proj 2).contDiff.comp costaAmbientCoordinates.symm.contDiff
  have hnorm : ContDiff ℝ ∞ (fun x : CostaAmbient => ‖x‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hden : ∀ x ∈ S, ‖x‖ ^ 2 ≠ 0 := by
    intro x hx
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hratio : ContDiffOn ℝ ∞ (fun x : CostaAmbient => x 2 / ‖x‖ ^ 2) S :=
    hcoord.contDiffOn.div hnorm.contDiffOn hden
  have hprod : ContDiffOn ℝ ∞
      (fun x : CostaAmbient => (x 2 / ‖x‖ ^ 2) • x) S :=
    hratio.smul contDiffOn_id
  have hfield : ContDiffOn ℝ ∞ costaSphericalMeridianField S := by
    change ContDiffOn ℝ ∞ (fun x : CostaAmbient => costaVerticalUnitDirection -
      (x 2 / ‖x‖ ^ 2) • x) S
    exact contDiffOn_const.sub hprod
  simpa [S] using hfield


/-- The article's local meridian field is tangent to every centered sphere.
This pointwise identity is the differential input for sphere preservation by
its integral curves; it does not assert existence or regularity of the global
cutoff flow used to deform the Costa surface. -/
theorem costaSphericalMeridianField_tangent (x : CostaAmbient) :
    inner ℝ x (costaSphericalMeridianField x) = 0 := by
  by_cases hx : x = 0
  · subst x
    simp [costaSphericalMeridianField]
  · let v := costaAmbientCoordinates.symm x
    have hrep : costaAmbientCoordinates v = x := by simp [v]
    have hvertical : inner ℝ x costaVerticalUnitDirection = x 2 := by
      calc
        inner ℝ x costaVerticalUnitDirection =
            inner ℝ (costaAmbientCoordinates v) costaVerticalUnitDirection := by rw [hrep]
        _ = (costaAmbientCoordinates v) 2 := by
          rw [costaVerticalUnitDirection, inner_costaAmbientCoordinates]
          simp [dotProduct, Fin.sum_univ_three]
          rfl
        _ = x 2 := by rw [hrep]
    have hnorm : ‖x‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [costaSphericalMeridianField, inner_sub_right, inner_smul_right,
      hvertical, real_inner_self_eq_norm_sq]
    field_simp [hnorm]
    ring

/-- The positive radial denominator in the explicit integral curve of the
article's meridian field. -/
def costaMeridianDenominator (x : CostaAmbient) (t : ℝ) : ℝ :=
  (‖x‖ + x 2) + (‖x‖ - x 2) * (Real.exp (-t / ‖x‖)) ^ 2

/-- The numerator for the vertical coordinate of the explicit meridian curve. -/
def costaMeridianVerticalNumerator (x : CostaAmbient) (t : ℝ) : ℝ :=
  (‖x‖ + x 2) - (‖x‖ - x 2) * (Real.exp (-t / ‖x‖)) ^ 2

/-- Horizontal scale of the explicit meridian curve. -/
noncomputable def costaMeridianHorizontalScale (x : CostaAmbient) (t : ℝ) : ℝ :=
  2 * ‖x‖ * Real.exp (-t / ‖x‖) / costaMeridianDenominator x t

/-- Vertical coordinate of the explicit meridian curve. -/
noncomputable def costaMeridianVerticalCoordinate (x : CostaAmbient) (t : ℝ) : ℝ :=
  ‖x‖ * costaMeridianVerticalNumerator x t / costaMeridianDenominator x t

/-- The meridian curve written in the article's three Euclidean coordinates. -/
noncomputable def costaSphericalMeridianPathCoordinates (x : CostaAmbient) (t : ℝ) :
    Fin 3 → ℝ := by
  let r := ‖x‖
  let a := x 2
  let q := Real.exp (-t / r)
  let d := (r + a) + (r - a) * q ^ 2
  exact ![2 * r * q * x 0 / d, 2 * r * q * x 1 / d,
    r * ((r + a) - (r - a) * q ^ 2) / d]

/-- The actual ambient curve, obtained from its coordinate expression by the
fixed Euclidean coordinate equivalence. -/
noncomputable def costaSphericalMeridianPath (x : CostaAmbient) (t : ℝ) : CostaAmbient :=
  costaAmbientCoordinates (costaSphericalMeridianPathCoordinates x t)

/-- For every nonzero starting point, the denominator of the meridian formula
is positive for every real time, including the two vertical poles. -/
theorem costaMeridianDenominator_pos (x : CostaAmbient) (hx : x ≠ 0) (t : ℝ) :
    0 < costaMeridianDenominator x t := by
  let r := ‖x‖
  let a := x 2
  let q := Real.exp (-t / r)
  let d := (r + a) + (r - a) * q ^ 2
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at h
    dsimp [r]
    nlinarith [h]
  have ha : |a| ≤ r := by
    have hsqa : a ^ 2 ≤ r ^ 2 := by
      dsimp [a]
      nlinarith [hsum]
    have hsqa' : |a| ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using hsqa
    nlinarith [sq_abs a, sq_abs r, hr]
  have hb : 0 ≤ r + a := by
    rcases abs_le.mp ha with ⟨hlo, hhi⟩
    linarith
  have hc : 0 ≤ r - a := by
    rcases abs_le.mp ha with ⟨hlo, hhi⟩
    linarith
  have hbch : 0 < r + a ∨ 0 < r - a := by
    by_contra hn
    push Not at hn
    linarith
  have hq : 0 < q := Real.exp_pos _
  have hd : 0 < d := by
    rcases hbch with hbpos | hcpos
    · dsimp [d]
      exact add_pos_of_pos_of_nonneg hbpos (mul_nonneg hc (sq_nonneg q))
    · dsimp [d]
      exact add_pos_of_nonneg_of_pos hb (mul_pos hcpos (sq_pos_of_pos hq))
  simpa [costaMeridianDenominator, r, a, q, d] using hd

/-- The actual path stays on the initial centered sphere for all time. -/
theorem costaSphericalMeridianPath_norm_sq (x : CostaAmbient) (t : ℝ)
    (hx : x ≠ 0) :
    ‖costaSphericalMeridianPath x t‖ ^ 2 = ‖x‖ ^ 2 := by
  let r := ‖x‖
  let a := x 2
  let q := Real.exp (-t / r)
  let d := (r + a) + (r - a) * q ^ 2
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at h
    dsimp [r]
    nlinarith [h]
  have ha : |a| ≤ r := by
    have hsqa : a ^ 2 ≤ r ^ 2 := by
      dsimp [a]
      nlinarith [hsum]
    have hsqa' : |a| ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using hsqa
    nlinarith [sq_abs a, sq_abs r, hr]
  have hb : 0 ≤ r + a := by
    rcases abs_le.mp ha with ⟨hlo, hhi⟩
    linarith
  have hc : 0 ≤ r - a := by
    rcases abs_le.mp ha with ⟨hlo, hhi⟩
    linarith
  have hbch : 0 < r + a ∨ 0 < r - a := by
    by_contra hn
    push Not at hn
    linarith
  have hq : 0 < q := Real.exp_pos _
  have hd : 0 < d := by
    rcases hbch with hbpos | hcpos
    · dsimp [d]
      exact add_pos_of_pos_of_nonneg hbpos (mul_nonneg hc (sq_nonneg q))
    · dsimp [d]
      exact add_pos_of_nonneg_of_pos hb (mul_pos hcpos (sq_pos_of_pos hq))
  have hcoords (v : Fin 3 → ℝ) :
      ‖costaAmbientCoordinates v‖ ^ 2 = ∑ j : Fin 3, (v j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [costaAmbientCoordinates]
  change ‖costaAmbientCoordinates
    ![2 * r * q * x 0 / d, 2 * r * q * x 1 / d,
      r * ((r + a) - (r - a) * q ^ 2) / d]‖ ^ 2 = ‖x‖ ^ 2
  rw [hcoords]
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  change (2 * r * q * x 0 / d) ^ 2 + (2 * r * q * x 1 / d) ^ 2 +
    (r * ((r + a) - (r - a) * q ^ 2) / d) ^ 2 = r ^ 2
  have hhor : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 - a ^ 2 := by
    dsimp [a] at hsum ⊢
    nlinarith [hsum]
  calc
    _ = (4 * r ^ 2 * q ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
          r ^ 2 * ((r + a) - (r - a) * q ^ 2) ^ 2) / d ^ 2 := by
      field_simp [ne_of_gt hd]
      ring
    _ = r ^ 2 := by
      rw [hhor]
      field_simp [ne_of_gt hd]
      ring

/-- The explicit meridian path starts at its prescribed ambient point. -/
theorem costaSphericalMeridianPath_zero (x : CostaAmbient) (hx : x ≠ 0) :
    costaSphericalMeridianPath x 0 = x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  ext i
  fin_cases i
  · change (costaSphericalMeridianPathCoordinates x 0) 0 = x 0
    simp [costaSphericalMeridianPathCoordinates]
    field_simp [hr]
    ring
  · change (costaSphericalMeridianPathCoordinates x 0) 1 = x 1
    simp [costaSphericalMeridianPathCoordinates]
    field_simp [hr]
    ring
  · change (costaSphericalMeridianPathCoordinates x 0) 2 = x 2
    simp [costaSphericalMeridianPathCoordinates]
    field_simp [hr]

/-- The explicit meridian flow is homogeneous under positive ambient dilation
when time is dilated by the same factor. This exact scaling is the basic
normalization for source-dependent times of order `ε ‖x‖` near the saddle. -/
theorem costaSphericalMeridianPath_smul_time (c : ℝ) (hc : 0 < c)
    (x : CostaAmbient) (t : ℝ) :
    costaSphericalMeridianPath (c • x) (c * t) =
      c • costaSphericalMeridianPath x t := by
  by_cases hx : x = 0
  · subst x
    have hzero : ![(0 : ℝ), 0, 0] = (0 : Fin 3 → ℝ) := by
      ext i
      fin_cases i <;> simp
    simp [costaSphericalMeridianPath, costaSphericalMeridianPathCoordinates,
      hzero]
  · have hnorm : ‖c • x‖ = c * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hcoord (i : Fin 3) : (c • x) i = c * x i := by simp
    have hratio : -(c * t) / (c * ‖x‖) = -t / ‖x‖ := by
      have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp [ne_of_gt hc, hxnorm]
    have hden : costaMeridianDenominator (c • x) (c * t) =
        c * costaMeridianDenominator x t := by
      unfold costaMeridianDenominator
      rw [hnorm, hcoord 2, hratio]
      ring
    have hdenne : costaMeridianDenominator x t ≠ 0 :=
      (costaMeridianDenominator_pos x hx t).ne'
    have hcoords : costaSphericalMeridianPathCoordinates (c • x) (c * t) =
        c • costaSphericalMeridianPathCoordinates x t := by
      ext i
      fin_cases i
      · change 2 * ‖c • x‖ * Real.exp (-(c * t) / ‖c • x‖) *
            (c • x) 0 / costaMeridianDenominator (c • x) (c * t) =
          c * (2 * ‖x‖ * Real.exp (-t / ‖x‖) * x 0 /
            costaMeridianDenominator x t)
        rw [hnorm, hcoord 0, hratio, hden]
        field_simp [ne_of_gt hc, hdenne]
      · change 2 * ‖c • x‖ * Real.exp (-(c * t) / ‖c • x‖) *
            (c • x) 1 / costaMeridianDenominator (c • x) (c * t) =
          c * (2 * ‖x‖ * Real.exp (-t / ‖x‖) * x 1 /
            costaMeridianDenominator x t)
        rw [hnorm, hcoord 1, hratio, hden]
        field_simp [ne_of_gt hc, hdenne]
      · change ‖c • x‖ * (‖c • x‖ + (c • x) 2 -
            (‖c • x‖ - (c • x) 2) * Real.exp (-(c * t) / ‖c • x‖) ^ 2) /
            costaMeridianDenominator (c • x) (c * t) =
          c * (‖x‖ * (‖x‖ + x 2 - (‖x‖ - x 2) *
            Real.exp (-t / ‖x‖) ^ 2) / costaMeridianDenominator x t)
        rw [hnorm, hcoord 2, hratio, hden]
        field_simp [ne_of_gt hc, hdenne]
    change costaAmbientCoordinates
        (costaSphericalMeridianPathCoordinates (c • x) (c * t)) = _
    rw [hcoords]
    exact map_smul _ _ _

/-- Derivatives of the exponential factor and the two quadratic meridian
denominator numerators. -/
theorem costaMeridianAuxiliaryDerivatives (x : CostaAmbient) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s / ‖x‖))
        (Real.exp (-t / ‖x‖) * (-1 / ‖x‖)) t ∧
      HasDerivAt (fun s : ℝ => (Real.exp (-s / ‖x‖)) ^ 2)
        (2 * Real.exp (-t / ‖x‖) *
          (Real.exp (-t / ‖x‖) * (-1 / ‖x‖))) t ∧
      HasDerivAt (fun s : ℝ => (‖x‖ + x 2) + (‖x‖ - x 2) *
        (Real.exp (-s / ‖x‖)) ^ 2)
        ((‖x‖ - x 2) * (2 * Real.exp (-t / ‖x‖) *
          (Real.exp (-t / ‖x‖) * (-1 / ‖x‖)))) t ∧
      HasDerivAt (fun s : ℝ => (‖x‖ + x 2) - (‖x‖ - x 2) *
        (Real.exp (-s / ‖x‖)) ^ 2)
        (-((‖x‖ - x 2) * (2 * Real.exp (-t / ‖x‖) *
          (Real.exp (-t / ‖x‖) * (-1 / ‖x‖))))) t := by
  let r := ‖x‖
  let a := x 2
  let b := r + a
  let c := r - a
  let q := Real.exp (-t / r)
  have hq : HasDerivAt (fun s : ℝ => Real.exp (-s / r))
      (q * (-1 / r)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -s / r) (-1 / r) t :=
      (hasDerivAt_id t).neg.div_const r
    have he := (Real.hasDerivAt_exp (-t / r)).comp t hlin
    change HasDerivAt (fun s : ℝ => Real.exp (-s / r)) _ _ at he
    simpa [q] using he
  have hq2 : HasDerivAt (fun s : ℝ => (Real.exp (-s / r)) ^ 2)
      (2 * q * (q * (-1 / r))) t := by
    change HasDerivAt ((fun s : ℝ => Real.exp (-s / r)) ^ 2) _ _
    simpa [q, mul_assoc] using hq.pow 2
  have hd : HasDerivAt (fun s : ℝ => b + c * (Real.exp (-s / r)) ^ 2)
      (c * (2 * q * (q * (-1 / r)))) t :=
    (hq2.const_mul c).const_add b
  have hn : HasDerivAt (fun s : ℝ => b - c * (Real.exp (-s / r)) ^ 2)
      (-(c * (2 * q * (q * (-1 / r))))) t :=
    HasDerivAt.const_sub b (hq2.const_mul c)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [r, q] using hq
  · simpa [r, q] using hq2
  · simpa [r, a, b, c, q] using hd
  · simpa [r, a, b, c, q] using hn

/-- The horizontal scale in the explicit meridian curve has the horizontal
component of the vector-field equation `x' = e₃ - (x₃/|x|²)x`. -/
theorem costaMeridianHorizontalScale_hasDerivAt (x : CostaAmbient)
    (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (costaMeridianHorizontalScale x)
      (-(costaMeridianVerticalCoordinate x t) / ‖x‖ ^ 2 *
        costaMeridianHorizontalScale x t) t := by
  let r := ‖x‖
  let a := x 2
  let b := r + a
  let c := r - a
  let q := Real.exp (-t / r)
  let d := b + c * q ^ 2
  let n := b - c * q ^ 2
  have hr : 0 < r := norm_pos_iff.mpr hx
  have haux := costaMeridianAuxiliaryDerivatives x t
  have hq := haux.1
  have hq2 := haux.2.1
  have hd := haux.2.2.1
  have hdenpos : 0 < d := by
    simpa [costaMeridianDenominator, r, a, b, c, q, d] using
      costaMeridianDenominator_pos x hx t
  have hnum : HasDerivAt (fun s : ℝ => 2 * r * Real.exp (-s / r))
      (2 * r * (q * (-1 / r))) t := hq.const_mul (2 * r)
  have hraw := hnum.div hd (ne_of_gt hdenpos)
  have hval :
      (2 * r * (q * (-1 / r)) * d -
        (2 * r * q) * (c * (2 * q * (q * (-1 / r))))) / d ^ 2 =
        -(r * n / d) / r ^ 2 * (2 * r * q / d) := by
    field_simp [ne_of_gt hr, ne_of_gt hdenpos]
    ring
  have hval' :
      (2 * r * (q * (-1 / r)) * (b + c * Real.exp (-t / r) ^ 2) -
        (2 * r * Real.exp (-t / r)) *
          (c * (2 * q * (q * (-1 / r))))) /
          (b + c * Real.exp (-t / r) ^ 2) ^ 2 =
        -(costaMeridianVerticalCoordinate x t) / ‖x‖ ^ 2 *
          costaMeridianHorizontalScale x t := by
    simpa [costaMeridianHorizontalScale, costaMeridianVerticalCoordinate,
      costaMeridianDenominator, costaMeridianVerticalNumerator,
      r, a, b, c, d, n, q] using hval
  have hfun : costaMeridianHorizontalScale x =ᶠ[𝓝 t]
      (fun s : ℝ => (2 * r * Real.exp (-s / r)) /
        (b + c * Real.exp (-s / r) ^ 2)) :=
    Filter.Eventually.of_forall fun s => by
      simp [costaMeridianHorizontalScale, costaMeridianDenominator, r, a, b, c]
  exact (hraw.congr_deriv hval').congr_of_eventuallyEq hfun

/-- The vertical coordinate in the explicit meridian curve has the vertical
component of the same vector-field equation. -/
theorem costaMeridianVerticalCoordinate_hasDerivAt (x : CostaAmbient)
    (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (costaMeridianVerticalCoordinate x)
      (1 - (costaMeridianVerticalCoordinate x t) ^ 2 / ‖x‖ ^ 2) t := by
  let r := ‖x‖
  let a := x 2
  let b := r + a
  let c := r - a
  let q := Real.exp (-t / r)
  let d := b + c * q ^ 2
  let n := b - c * q ^ 2
  have hr : 0 < r := norm_pos_iff.mpr hx
  have haux := costaMeridianAuxiliaryDerivatives x t
  have hq2 := haux.2.1
  have hd := haux.2.2.1
  have hn := haux.2.2.2
  have hdenpos : 0 < d := by
    simpa [costaMeridianDenominator, r, a, b, c, q, d] using
      costaMeridianDenominator_pos x hx t
  have hnum : HasDerivAt (fun s : ℝ => r *
      (b - c * (Real.exp (-s / r)) ^ 2))
      (r * (-(c * (2 * q * (q * (-1 / r)))))) t := hn.const_mul r
  have hraw := hnum.div hd (ne_of_gt hdenpos)
  have hval :
      (r * (-(c * (2 * q * (q * (-1 / r))))) * d -
        (r * n) * (c * (2 * q * (q * (-1 / r))))) / d ^ 2 =
        1 - (r * n / d) ^ 2 / r ^ 2 := by
    field_simp [ne_of_gt hr, ne_of_gt hdenpos]
    ring
  have hval' :
      (r * (-(c * (2 * q * (q * (-1 / r))))) *
        (b + c * Real.exp (-t / r) ^ 2) -
        (r * (b - c * Real.exp (-t / r) ^ 2)) *
          (c * (2 * q * (q * (-1 / r))))) /
          (b + c * Real.exp (-t / r) ^ 2) ^ 2 =
        1 - (costaMeridianVerticalCoordinate x t) ^ 2 / ‖x‖ ^ 2 := by
    simpa [costaMeridianVerticalCoordinate, costaMeridianDenominator,
      costaMeridianVerticalNumerator, r, a, b, c, d, n, q] using hval
  have hfun : costaMeridianVerticalCoordinate x =ᶠ[𝓝 t]
      (fun s : ℝ => (r * (b - c * Real.exp (-s / r) ^ 2)) /
        (b + c * Real.exp (-s / r) ^ 2)) :=
    Filter.Eventually.of_forall fun s => by
      simp [costaMeridianVerticalCoordinate, costaMeridianDenominator,
        costaMeridianVerticalNumerator, r, a, b, c]
  exact (hraw.congr_deriv hval').congr_of_eventuallyEq hfun

/-- The coordinate curve is differentiable and its three components satisfy
the article's local meridian vector-field equation. -/
theorem costaSphericalMeridianPathCoordinates_hasDerivAt (x : CostaAmbient)
    (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (costaSphericalMeridianPathCoordinates x)
      ![x 0 * (-costaMeridianVerticalCoordinate x t / ‖x‖ ^ 2 *
          costaMeridianHorizontalScale x t),
        x 1 * (-costaMeridianVerticalCoordinate x t / ‖x‖ ^ 2 *
          costaMeridianHorizontalScale x t),
        1 - (costaMeridianVerticalCoordinate x t) ^ 2 / ‖x‖ ^ 2] t := by
  have hH := costaMeridianHorizontalScale_hasDerivAt x hx t
  have hZ := costaMeridianVerticalCoordinate_hasDerivAt x hx t
  have hcoords :
      HasDerivAt
        (fun s : ℝ => ![x 0 * costaMeridianHorizontalScale x s,
          x 1 * costaMeridianHorizontalScale x s,
          costaMeridianVerticalCoordinate x s])
        ![x 0 * (-costaMeridianVerticalCoordinate x t / ‖x‖ ^ 2 *
            costaMeridianHorizontalScale x t),
          x 1 * (-costaMeridianVerticalCoordinate x t / ‖x‖ ^ 2 *
            costaMeridianHorizontalScale x t),
          1 - (costaMeridianVerticalCoordinate x t) ^ 2 / ‖x‖ ^ 2] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using (hH.const_mul (x 0)).congr_deriv (by ring)
    · simpa using (hH.const_mul (x 1)).congr_deriv (by ring)
    · exact hZ
  have hcoordinateEquality : costaSphericalMeridianPathCoordinates x =ᶠ[𝓝 t]
      (fun s : ℝ => ![x 0 * costaMeridianHorizontalScale x s,
        x 1 * costaMeridianHorizontalScale x s,
        costaMeridianVerticalCoordinate x s]) :=
    Filter.Eventually.of_forall fun s => by
      ext i
      fin_cases i <;> simp [costaSphericalMeridianPathCoordinates,
        costaMeridianHorizontalScale, costaMeridianVerticalCoordinate,
        costaMeridianDenominator, costaMeridianVerticalNumerator] <;> ring
  exact hcoords.congr_of_eventuallyEq hcoordinateEquality

/-- The coordinate expression of the article's meridian field. -/
def costaSphericalMeridianFieldCoordinates (x : CostaAmbient) : Fin 3 → ℝ :=
  ![-(x 2 / ‖x‖ ^ 2) * x 0,
    -(x 2 / ‖x‖ ^ 2) * x 1,
    1 - (x 2 / ‖x‖ ^ 2) * x 2]

/-- The field formula agrees exactly with its coordinate vector in the fixed
Euclidean coordinate equivalence. -/
theorem costaSphericalMeridianField_eq_coordinates (x : CostaAmbient) :
    costaSphericalMeridianField x =
      costaAmbientCoordinates (costaSphericalMeridianFieldCoordinates x) := by
  ext i
  fin_cases i <;> simp [costaSphericalMeridianField,
    costaSphericalMeridianFieldCoordinates, costaVerticalUnitDirection,
    costaAmbientCoordinates]

/-- At each time the derivative vector of the explicit path has precisely the
coordinates of the article's ambient meridian field at the actual point of the
path. -/
theorem costaSphericalMeridianPath_velocity_coordinates (x : CostaAmbient)
    (hx : x ≠ 0) (t : ℝ) :
    ![x 0 * (-costaMeridianVerticalCoordinate x t / ‖x‖ ^ 2 *
        costaMeridianHorizontalScale x t),
      x 1 * (-costaMeridianVerticalCoordinate x t / ‖x‖ ^ 2 *
        costaMeridianHorizontalScale x t),
      1 - (costaMeridianVerticalCoordinate x t) ^ 2 / ‖x‖ ^ 2] =
      costaSphericalMeridianFieldCoordinates (costaSphericalMeridianPath x t) := by
  have hnorm := costaSphericalMeridianPath_norm_sq x t hx
  have h₀ : (costaSphericalMeridianPath x t) 0 =
      x 0 * costaMeridianHorizontalScale x t := by
    change (costaSphericalMeridianPathCoordinates x t) 0 = _
    simp [costaSphericalMeridianPathCoordinates,
      costaMeridianHorizontalScale, costaMeridianDenominator]
    ring
  have h₁ : (costaSphericalMeridianPath x t) 1 =
      x 1 * costaMeridianHorizontalScale x t := by
    change (costaSphericalMeridianPathCoordinates x t) 1 = _
    simp [costaSphericalMeridianPathCoordinates,
      costaMeridianHorizontalScale, costaMeridianDenominator]
    ring
  have h₂ : (costaSphericalMeridianPath x t) 2 =
      costaMeridianVerticalCoordinate x t := by
    change (costaSphericalMeridianPathCoordinates x t) 2 = _
    simp [costaSphericalMeridianPathCoordinates, costaMeridianVerticalCoordinate,
      costaMeridianDenominator,
      costaMeridianVerticalNumerator]
  simp only [costaSphericalMeridianFieldCoordinates]
  rw [hnorm]
  rw [h₀, h₁, h₂]
  ext i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;> ring

/-- The ambient meridian path is an integral curve of the actual local
Costa vector field, not only of its coordinate representation. -/
theorem costaSphericalMeridianPath_hasDerivAt (x : CostaAmbient)
    (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (costaSphericalMeridianPath x)
      (costaSphericalMeridianField (costaSphericalMeridianPath x t)) t := by
  have hc := costaSphericalMeridianPathCoordinates_hasDerivAt x hx t
  have hm := costaAmbientCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (f := costaSphericalMeridianPathCoordinates x) hc
  rw [costaSphericalMeridianField_eq_coordinates]
  rw [← costaSphericalMeridianPath_velocity_coordinates x hx t]
  convert hm using 1 <;> rfl


/-! Explicit coordinate formulas and the flow composition law for the
all-time meridian paths. -/

/-- The first horizontal coordinate of the explicit meridian path. -/
theorem costaSphericalMeridianPath_horizontal₀ (x : CostaAmbient) (t : ℝ) :
    (costaSphericalMeridianPath x t) 0 =
      2 * ‖x‖ * Real.exp (-t / ‖x‖) * x 0 /
        costaMeridianDenominator x t := by
  change (costaSphericalMeridianPathCoordinates x t) 0 = _
  simp [costaSphericalMeridianPathCoordinates, costaMeridianDenominator]

/-- The second horizontal coordinate of the explicit meridian path. -/
theorem costaSphericalMeridianPath_horizontal₁ (x : CostaAmbient) (t : ℝ) :
    (costaSphericalMeridianPath x t) 1 =
      2 * ‖x‖ * Real.exp (-t / ‖x‖) * x 1 /
        costaMeridianDenominator x t := by
  change (costaSphericalMeridianPathCoordinates x t) 1 = _
  simp [costaSphericalMeridianPathCoordinates, costaMeridianDenominator]

/-- The vertical coordinate of the explicit meridian path. -/
theorem costaSphericalMeridianPath_vertical (x : CostaAmbient) (t : ℝ) :
    (costaSphericalMeridianPath x t) 2 =
      ‖x‖ * costaMeridianVerticalNumerator x t /
        costaMeridianDenominator x t := by
  change (costaSphericalMeridianPathCoordinates x t) 2 = _
  simp [costaSphericalMeridianPathCoordinates,
    costaMeridianVerticalNumerator, costaMeridianDenominator]

/-- The explicit meridian trajectories compose exactly in time. Thus the
all-time integral curves define a global flow on the punctured ambient space
for the uncut local meridian field. -/
theorem costaSphericalMeridianPath_add (x : CostaAmbient) (hx : x ≠ 0)
    (s t : ℝ) :
    costaSphericalMeridianPath (costaSphericalMeridianPath x s) t =
      costaSphericalMeridianPath x (s + t) := by
  let r := ‖x‖
  let a := x 2
  let b := r + a
  let c := r - a
  let q₁ := Real.exp (-s / r)
  let q₂ := Real.exp (-t / r)
  let q₁₂ := Real.exp (-(s + t) / r)
  let d₁ := costaMeridianDenominator x s
  let d₁₂ := costaMeridianDenominator x (s + t)
  let z := costaSphericalMeridianPath x s
  let dcomp := (r + z 2) + (r - z 2) * q₂ ^ 2
  have hr : 0 < r := by dsimp [r]; exact norm_pos_iff.mpr hx
  have hd₁ : 0 < d₁ := by dsimp [d₁]; exact costaMeridianDenominator_pos x hx s
  have hd₁₂ : 0 < d₁₂ := by
    dsimp [d₁₂]
    exact costaMeridianDenominator_pos x hx (s + t)
  have hq : q₁ * q₂ = q₁₂ := by
    dsimp [q₁, q₂, q₁₂]
    rw [← Real.exp_add]
    congr 1
    field_simp [ne_of_gt hr]
    ring
  have hnormSq := costaSphericalMeridianPath_norm_sq x s hx
  have hnorm : ‖z‖ = r := by
    dsimp [z, r]
    nlinarith [hnormSq, norm_nonneg (costaSphericalMeridianPath x s),
      norm_nonneg x]
  have hz0 : z 0 = 2 * r * q₁ * x 0 / d₁ := by
    simpa [z, r, q₁, d₁] using costaSphericalMeridianPath_horizontal₀ x s
  have hz1 : z 1 = 2 * r * q₁ * x 1 / d₁ := by
    simpa [z, r, q₁, d₁] using costaSphericalMeridianPath_horizontal₁ x s
  have hz2 : z 2 = r * (b - c * q₁ ^ 2) / d₁ := by
    simpa [z, r, a, b, c, q₁, d₁, costaMeridianVerticalNumerator] using
      costaSphericalMeridianPath_vertical x s
  have hd₁ne : d₁ ≠ 0 := hd₁.ne'
  have hd₁₂ne : d₁₂ ≠ 0 := hd₁₂.ne'
  have hd₁formula : d₁ = b + c * q₁ ^ 2 := by
    simp [d₁, b, c, r, a, q₁, costaMeridianDenominator]
  have hd₁₂formula : d₁₂ = b + c * q₁₂ ^ 2 := by
    simp [d₁₂, b, c, r, a, q₁₂, costaMeridianDenominator]
  have hplus : r + z 2 = 2 * r * b / d₁ := by
    rw [hz2]
    field_simp [hd₁ne]
    rw [hd₁formula]
    dsimp [b, c]
    ring
  have hminus : r - z 2 = 2 * r * c * q₁ ^ 2 / d₁ := by
    rw [hz2]
    field_simp [hd₁ne]
    rw [hd₁formula]
    dsimp [b, c]
    ring
  have hdcomp : dcomp = 2 * r * d₁₂ / d₁ := by
    change (r + z 2) + (r - z 2) * q₂ ^ 2 = _
    rw [hplus, hminus]
    field_simp [hd₁ne]
    calc
      b + c * q₁ ^ 2 * q₂ ^ 2 = b + c * (q₁ * q₂) ^ 2 := by ring
      _ = d₁₂ := by rw [hq, hd₁₂formula]
  have hdcompne : dcomp ≠ 0 := by rw [hdcomp]; positivity
  have hdcomp_formula : costaMeridianDenominator z t = dcomp := by
    simp [dcomp, costaMeridianDenominator, q₂, hnorm]
  have hleft0 : (costaSphericalMeridianPath z t) 0 =
      (costaSphericalMeridianPath x (s + t)) 0 := by
    simp only [costaSphericalMeridianPath_horizontal₀, hnorm, hz0,
      hdcomp_formula]
    change 2 * r * q₂ * (2 * r * q₁ * x 0 / d₁) / dcomp =
      2 * r * q₁₂ * x 0 / d₁₂
    rw [hdcomp]
    field_simp [hd₁ne, hd₁₂ne, ne_of_gt hr]
    rw [mul_comm q₂ q₁, hq]
    ring
  have hleft1 : (costaSphericalMeridianPath z t) 1 =
      (costaSphericalMeridianPath x (s + t)) 1 := by
    simp only [costaSphericalMeridianPath_horizontal₁, hnorm, hz1,
      hdcomp_formula]
    change 2 * r * q₂ * (2 * r * q₁ * x 1 / d₁) / dcomp =
      2 * r * q₁₂ * x 1 / d₁₂
    rw [hdcomp]
    field_simp [hd₁ne, hd₁₂ne, ne_of_gt hr]
    rw [mul_comm q₂ q₁, hq]
    ring
  have hnum : costaMeridianVerticalNumerator z t =
      2 * r * (b - c * q₁₂ ^ 2) / d₁ := by
    change (‖z‖ + z 2) - (‖z‖ - z 2) *
      (Real.exp (-t / ‖z‖)) ^ 2 = _
    rw [hnorm]
    change (r + z 2) - (r - z 2) * q₂ ^ 2 = _
    rw [hplus, hminus]
    field_simp [hd₁ne]
    calc
      b - c * q₁ ^ 2 * q₂ ^ 2 = b - c * (q₁ * q₂) ^ 2 := by ring
      _ = b - c * q₁₂ ^ 2 := by rw [hq]
  have hleft2 : (costaSphericalMeridianPath z t) 2 =
      (costaSphericalMeridianPath x (s + t)) 2 := by
    simp only [costaSphericalMeridianPath_vertical, hnorm, hnum,
      hdcomp_formula]
    change r * (2 * r * (b - c * q₁₂ ^ 2) / d₁) / dcomp =
      r * (b - c * q₁₂ ^ 2) / d₁₂
    rw [hdcomp]
    field_simp [hd₁ne, hd₁₂ne, ne_of_gt hr]
  ext i
  fin_cases i
  · exact hleft0
  · exact hleft1
  · exact hleft2

end SteklovLean.Costa
