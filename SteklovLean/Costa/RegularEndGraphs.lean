module

public import SteklovLean.Costa.CatenoidSlopeEstimates
public import SteklovLean.Costa.EndGraphSmoothness
public import SteklovLean.Costa.PlanarEndEstimates
public import SteklovLean.Costa.Statement.RegularEndDipoleAdapter

@[expose] public section

/-! Regular graph end predicates: the carriers, fixed orthonormal coordinates, smoothness, and explicit
expansion bounds. These predicates alone do not assert a topological end count. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Bornology
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate

abbrev CostaEndPlane := EuclideanSpace ℝ (Fin 2)

def costaEndGraphPoint (f : CostaEndPlane → ℝ) (x : CostaEndPlane) : CostaAmbient :=
  WithLp.toLp 2 ![x 0, x 1, f x]

def HasRegularEndExpansion (f : CostaEndPlane → ℝ) (μ ζ : ℝ) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
    ∀ x : CostaEndPlane, R ≤ ‖x‖ → |f x - (μ * Real.log ‖x‖ + ζ)| ≤ C / ‖x‖

def IsRegularEndGraph (f : CostaEndPlane → ℝ) (μ ζ : ℝ) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
    ContDiffOn ℝ ∞ f {x : CostaEndPlane | R < ‖x‖} ∧
    ∀ x : CostaEndPlane, R ≤ ‖x‖ → |f x - (μ * Real.log ‖x‖ + ζ)| ≤ C / ‖x‖

def IsCatenoidalEndGraph (f : CostaEndPlane → ℝ) (μ ζ : ℝ) : Prop :=
  IsRegularEndGraph f μ ζ ∧ μ ≠ 0

def IsPlanarEndGraph (f : CostaEndPlane → ℝ) (μ ζ : ℝ) : Prop :=
  IsRegularEndGraph f μ ζ ∧ μ = 0

/-- The exact two-dimensional dipole expansion from the published
Mazet--Mendes (2024) article, equation (2.5), with its cutoff, coefficient,
and error bound explicit. -/
def HasPlanarDipoleExpansion (f : CostaEndPlane → ℝ) (μ ζ : ℝ) : Prop :=
  ∃ R C : ℝ, ∃ c : CostaEndPlane, 0 < R ∧ 0 ≤ C ∧
    ∀ x : CostaEndPlane, R ≤ ‖x‖ →
      |f x - (μ * Real.log ‖x‖ + ζ + inner ℝ c x / ‖x‖ ^ 2)| ≤ C / ‖x‖ ^ 2

/-- The published dipole expansion implies the weaker logarithmic-plus-`O(1/r)`
growth bound used by the article's regular graph charts. The cutoff is enlarged
to radius at least one so the dipole and quadratic remainder both have the
required `1/r` bound. -/
theorem HasPlanarDipoleExpansion.hasRegularEndExpansion
    {f : CostaEndPlane → ℝ} {μ ζ : ℝ}
    (h : HasPlanarDipoleExpansion f μ ζ) : HasRegularEndExpansion f μ ζ := by
  obtain ⟨R, C, c, hR, hC, hexp⟩ := h
  let S := max R 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨S, C + ‖c‖, hS, add_nonneg hC (norm_nonneg _), ?_⟩
  intro x hx
  have hxR : R ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxone : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hxone
  have hxne : ‖x‖ ≠ 0 := ne_of_gt hxpos
  have hrecip : 1 / ‖x‖ ^ 2 ≤ 1 / ‖x‖ := by
    have hnormle : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have h := one_div_le_one_div_of_le hxpos hnormle
    simpa [one_div, pow_two] using h
  have hinner : |inner ℝ c x / ‖x‖ ^ 2| ≤ ‖c‖ / ‖x‖ := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
    calc
      |inner ℝ c x| / ‖x‖ ^ 2 ≤ (‖c‖ * ‖x‖) / ‖x‖ ^ 2 :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm c x) (sq_nonneg _)
      _ = ‖c‖ / ‖x‖ := by field_simp [hxne]
  have hdecomp : f x - (μ * Real.log ‖x‖ + ζ) =
      (f x - (μ * Real.log ‖x‖ + ζ + inner ℝ c x / ‖x‖ ^ 2)) +
        inner ℝ c x / ‖x‖ ^ 2 := by ring
  rw [hdecomp]
  calc
    |(f x - (μ * Real.log ‖x‖ + ζ + inner ℝ c x / ‖x‖ ^ 2)) +
        inner ℝ c x / ‖x‖ ^ 2| ≤
      |f x - (μ * Real.log ‖x‖ + ζ + inner ℝ c x / ‖x‖ ^ 2)| +
        |inner ℝ c x / ‖x‖ ^ 2| := abs_add_le _ _
    _ ≤ C / ‖x‖ ^ 2 + ‖c‖ / ‖x‖ := add_le_add (hexp x hxR) hinner
    _ ≤ C / ‖x‖ + ‖c‖ / ‖x‖ := by
      have hfirst : C / ‖x‖ ^ 2 ≤ C / ‖x‖ := by
        calc
          C / ‖x‖ ^ 2 = C * (1 / ‖x‖ ^ 2) := by ring
          _ ≤ C * (1 / ‖x‖) := mul_le_mul_of_nonneg_left hrecip hC
          _ = C / ‖x‖ := by ring
      exact add_le_add hfirst le_rfl
    _ = (C + ‖c‖) / ‖x‖ := by rw [add_div]

/-- Bounded graph gradient outside a compact set. -/
def HasBoundedGraphGradient (f : CostaEndPlane → ℝ) : Prop :=
  ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
    ∀ x : CostaEndPlane, R ≤ ‖x‖ → ‖fderiv ℝ f x‖ ≤ K

/-- The exact planar regular-end conditions used in the surface case of
Mazet--Mendes: smooth regular graph end, bounded gradient, and dipole expansion.
This is a graph condition and does not itself assert global end topology. -/
def IsMazetMendesRegularEndGraph (f : CostaEndPlane → ℝ) (μ ζ : ℝ) : Prop :=
  IsRegularEndGraph f μ ζ ∧ HasBoundedGraphGradient f ∧ HasPlanarDipoleExpansion f μ ζ

/-- Exact orthonormal identification of the standalone end plane with ℂ. -/
def costaEndPlaneCoordinate : CostaEndPlane ≃ₗᵢ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + I * (x 1 : ℂ)
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv z := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, smul_eq_mul]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring

lemma isRegularEndGraph_of_complex {f : ℂ → ℝ} {μ ζ : ℝ}
    (hs : ∀ᶠ u in cobounded ℂ, ContDiffAt ℝ ∞ f u)
    (he : (fun u : ℂ => f u - (μ * Real.log ‖u‖ + ζ)) =O[cobounded ℂ] (fun u : ℂ => u⁻¹)) :
    IsRegularEndGraph (fun x => f (costaEndPlaneCoordinate x)) μ ζ := by
  obtain ⟨C, hC, hbound⟩ := he.exists_pos
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp (hs.and hbound.bound)
  refine ⟨max r 1, C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hC.le, ?_, ?_⟩
  · intro x hx
    have hxr : r ≤ ‖costaEndPlaneCoordinate x‖ := by
      rw [costaEndPlaneCoordinate.norm_map]
      exact (le_max_left _ _).trans hx.le
    exact ((hr hxr).1.comp x costaEndPlaneCoordinate.toContinuousLinearEquiv.contDiff.contDiffAt).contDiffWithinAt
  · intro x hx
    have hxr : r ≤ ‖costaEndPlaneCoordinate x‖ := by
      rw [costaEndPlaneCoordinate.norm_map]
      exact (le_max_left _ _).trans hx
    simpa only [Real.norm_eq_abs, norm_inv, costaEndPlaneCoordinate.norm_map, div_eq_mul_inv] using (hr hxr).2

def costaPlanarEndHeight (x : CostaEndPlane) : ℝ := costaPlanarGraphHeight (costaEndPlaneCoordinate x)
def costaLowerEndHeight (x : CostaEndPlane) : ℝ := costaHalfGraphHeight (costaEndPlaneCoordinate x)
def costaUpperEndHeight (x : CostaEndPlane) : ℝ := costaUpperGraphHeight (costaEndPlaneCoordinate x)

/-- The lower catenoidal correction in the Euclidean inverted chart. -/
def costaLowerCompactifiedEndCorrection (y : CostaEndPlane) : ℝ :=
  costaHalfCompactRadialRemainder
    (costaCatenoidHorizontalScale * conj (costaEndPlaneCoordinate y))

/-- The upper correction is obtained from the same compactified half-end by
the article's quarter-turn and reflection. -/
def costaUpperCompactifiedEndCorrection (y : CostaEndPlane) : ℝ :=
  -costaHalfCompactRadialRemainder
    (costaCatenoidHorizontalScale * conj (-Complex.I * costaEndPlaneCoordinate y))

lemma costaLowerCompactifiedEndCorrection_contDiffAt :
    ContDiffAt ℝ 2 costaLowerCompactifiedEndCorrection 0 := by
  have hcoord : ContDiffAt ℝ ∞ (costaEndPlaneCoordinate : CostaEndPlane → ℂ) 0 :=
    costaEndPlaneCoordinate.toContinuousLinearEquiv.contDiff.contDiffAt
  have hconj : ContDiffAt ℝ ∞ (fun y : CostaEndPlane =>
      conj (costaEndPlaneCoordinate y)) 0 := by
    exact Complex.conjCLE.contDiff.contDiffAt.comp 0 hcoord
  have harg : ContDiffAt ℝ ∞ (fun y : CostaEndPlane =>
      costaCatenoidHorizontalScale * conj (costaEndPlaneCoordinate y)) 0 := by
    exact contDiffAt_const.mul hconj
  have harg0 : costaCatenoidHorizontalScale *
      conj (costaEndPlaneCoordinate (0 : CostaEndPlane)) = 0 := by simp
  have houter : ContDiffAt ℝ 2 costaHalfCompactRadialRemainder
      (costaCatenoidHorizontalScale * conj (costaEndPlaneCoordinate 0)) := by
    rw [harg0]
    exact contDiffAt_costaHalfCompactRadialRemainder.of_le
      (show (2 : ℕ∞ω) ≤ ∞ by norm_num)
  exact houter.comp 0 (harg.of_le (show (2 : ℕ∞ω) ≤ ∞ by norm_num))

lemma costaUpperCompactifiedEndCorrection_contDiffAt :
    ContDiffAt ℝ 2 costaUpperCompactifiedEndCorrection 0 := by
  have hcoord : ContDiffAt ℝ ∞ (costaEndPlaneCoordinate : CostaEndPlane → ℂ) 0 :=
    costaEndPlaneCoordinate.toContinuousLinearEquiv.contDiff.contDiffAt
  have hrot : ContDiffAt ℝ ∞ (fun y : CostaEndPlane =>
      -Complex.I * costaEndPlaneCoordinate y) 0 := by
    exact contDiffAt_const.mul hcoord
  have hconj : ContDiffAt ℝ ∞ (fun y : CostaEndPlane =>
      conj (-Complex.I * costaEndPlaneCoordinate y)) 0 := by
    exact Complex.conjCLE.contDiff.contDiffAt.comp 0 hrot
  have harg : ContDiffAt ℝ ∞ (fun y : CostaEndPlane =>
      costaCatenoidHorizontalScale * conj (-Complex.I * costaEndPlaneCoordinate y)) 0 := by
    exact contDiffAt_const.mul hconj
  have harg0 : costaCatenoidHorizontalScale *
      conj (-Complex.I * costaEndPlaneCoordinate (0 : CostaEndPlane)) = 0 := by simp
  have houter : ContDiffAt ℝ 2 costaHalfCompactRadialRemainder
      (costaCatenoidHorizontalScale *
        conj (-Complex.I * costaEndPlaneCoordinate 0)) := by
    rw [harg0]
    exact contDiffAt_costaHalfCompactRadialRemainder.of_le
      (show (2 : ℕ∞ω) ≤ ∞ by norm_num)
  exact (houter.comp 0 (harg.of_le (show (2 : ℕ∞ω) ≤ ∞ by norm_num))).neg

lemma costaCatenoidInversion_eq_compactifiedInversion {x : CostaEndPlane}
    (hx : x ≠ 0) :
    costaCatenoidHorizontalScale * conj
      (costaEndPlaneCoordinate (CostaChallenge.articlePlanarInversion x)) =
        costaCatenoidHorizontalInversion (costaEndPlaneCoordinate x) := by
  let u := costaEndPlaneCoordinate x
  have hu : u ≠ 0 := by
    intro h
    apply hx
    exact costaEndPlaneCoordinate.injective (by simpa [u] using h)
  have hnorm : (‖u‖ ^ 2 : ℝ) = u.normSq := (Complex.normSq_eq_norm_sq u).symm
  have hconj : conj ((‖u‖ ^ 2)⁻¹ • u) = (u.normSq : ℂ)⁻¹ * conj u := by
    have hmap : conj ((‖u‖ ^ 2)⁻¹ • u) = (‖u‖ ^ 2)⁻¹ • conj u := by
      change (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((‖u‖ ^ 2)⁻¹ • u) = _
      exact map_smul _ _ _
    rw [hmap]
    change (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) * conj u = (u.normSq : ℂ)⁻¹ * conj u
    have hcast : (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) = (u.normSq : ℂ)⁻¹ := by
      rw [← hnorm]
      norm_cast
    rw [hcast]
  have hinv : (u.normSq : ℂ)⁻¹ * conj u = u⁻¹ := by
    calc
      (u.normSq : ℂ)⁻¹ * conj u = conj u / (u.normSq : ℂ) := by ring
      _ = u⁻¹ := by rw [Complex.inv_def, div_eq_mul_inv]; norm_cast
  change costaCatenoidHorizontalScale *
      conj (costaEndPlaneCoordinate ((‖x‖ ^ 2)⁻¹ • x)) = _
  rw [costaEndPlaneCoordinate.map_smul, ← costaEndPlaneCoordinate.norm_map x]
  change costaCatenoidHorizontalScale * conj ((‖u‖ ^ 2)⁻¹ • u) = _
  rw [hconj, hinv]
  simp [costaCatenoidHorizontalInversion, u, div_eq_mul_inv]

lemma costaUpperCatenoidInversion_eq_compactifiedInversion {x : CostaEndPlane}
    (hx : x ≠ 0) :
    costaCatenoidHorizontalScale * conj
      (-Complex.I * costaEndPlaneCoordinate (CostaChallenge.articlePlanarInversion x)) =
        costaCatenoidHorizontalInversion (-Complex.I * costaEndPlaneCoordinate x) := by
  let u := costaEndPlaneCoordinate x
  have hu : u ≠ 0 := by
    intro h
    apply hx
    exact costaEndPlaneCoordinate.injective (by simpa [u] using h)
  have hlower := costaCatenoidInversion_eq_compactifiedInversion hx
  change costaCatenoidHorizontalScale * conj
      (-Complex.I * costaEndPlaneCoordinate (CostaChallenge.articlePlanarInversion x)) = _
  rw [map_mul, map_neg, Complex.conj_I, neg_neg]
  calc
    costaCatenoidHorizontalScale * (Complex.I *
        conj (costaEndPlaneCoordinate (CostaChallenge.articlePlanarInversion x))) =
        Complex.I * (costaCatenoidHorizontalScale *
          conj (costaEndPlaneCoordinate (CostaChallenge.articlePlanarInversion x))) := by ring
    _ = Complex.I * costaCatenoidHorizontalInversion u := by rw [hlower]
    _ = costaCatenoidHorizontalInversion (-Complex.I * u) := by
      simp [costaCatenoidHorizontalInversion, u, div_eq_mul_inv]
      field_simp [hu]

lemma costaLowerEndHeight_radial_eventuallyEq_compactified :
    ∀ᶠ x : CostaEndPlane in cobounded CostaEndPlane,
      costaLowerEndHeight x + costaCatenoidLogCoefficient * Real.log ‖x‖ =
        costaLowerCompactifiedEndCorrection (CostaChallenge.articlePlanarInversion x) := by
  obtain ⟨R, hR, hEq⟩ :=
    (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp costaHalfGraphHeight_radial_eventuallyEq
  filter_upwards [eventually_cobounded_le_norm (E := CostaEndPlane) (max R 1)] with x hx
  have hxR : R ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hmem : costaEndPlaneCoordinate x ∈ {u : ℂ | R ≤ ‖u‖} := hxR
  have hEqx := hEq hmem
  change costaHalfGraphHeight (costaEndPlaneCoordinate x) +
    costaCatenoidLogCoefficient * Real.log ‖costaEndPlaneCoordinate x‖ =
      costaHalfCompactRadialRemainder
        (costaCatenoidHorizontalInversion (costaEndPlaneCoordinate x)) at hEqx
  have hxne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_right R 1) hx))
  calc
    costaLowerEndHeight x + costaCatenoidLogCoefficient * Real.log ‖x‖ =
        costaHalfGraphHeight (costaEndPlaneCoordinate x) +
          costaCatenoidLogCoefficient * Real.log ‖costaEndPlaneCoordinate x‖ := by
      simp [costaLowerEndHeight, costaEndPlaneCoordinate.norm_map]
    _ = costaHalfCompactRadialRemainder
        (costaCatenoidHorizontalInversion (costaEndPlaneCoordinate x)) := hEqx
    _ = costaLowerCompactifiedEndCorrection (CostaChallenge.articlePlanarInversion x) := by
      rw [costaLowerCompactifiedEndCorrection,
        costaCatenoidInversion_eq_compactifiedInversion hxne]

lemma costaUpperEndHeight_radial_eventuallyEq_compactified :
    ∀ᶠ x : CostaEndPlane in cobounded CostaEndPlane,
      costaUpperEndHeight x - costaCatenoidLogCoefficient * Real.log ‖x‖ =
        costaUpperCompactifiedEndCorrection (CostaChallenge.articlePlanarInversion x) := by
  obtain ⟨R, hR, hEq⟩ :=
    (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp costaHalfGraphHeight_radial_eventuallyEq
  filter_upwards [eventually_cobounded_le_norm (E := CostaEndPlane) (max R 1)] with x hx
  have hxR : R ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hmem : -Complex.I * costaEndPlaneCoordinate x ∈ {u : ℂ | R ≤ ‖u‖} := by
    change R ≤ ‖-Complex.I * costaEndPlaneCoordinate x‖
    have hrotNormCoord : ‖-Complex.I * costaEndPlaneCoordinate x‖ =
        ‖costaEndPlaneCoordinate x‖ := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [hrotNormCoord]
    exact hxR
  have hEqx := hEq hmem
  change costaHalfGraphHeight (-Complex.I * costaEndPlaneCoordinate x) +
    costaCatenoidLogCoefficient *
      Real.log ‖-Complex.I * costaEndPlaneCoordinate x‖ =
        costaHalfCompactRadialRemainder
          (costaCatenoidHorizontalInversion (-Complex.I * costaEndPlaneCoordinate x)) at hEqx
  have hxne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_right R 1) hx))
  have hrotNorm : ‖-Complex.I * costaEndPlaneCoordinate x‖ = ‖x‖ := by
    rw [norm_mul]
    simp [costaEndPlaneCoordinate.norm_map]
  calc
    costaUpperEndHeight x - costaCatenoidLogCoefficient * Real.log ‖x‖ =
        -(costaHalfGraphHeight (-Complex.I * costaEndPlaneCoordinate x) +
          costaCatenoidLogCoefficient *
            Real.log ‖-Complex.I * costaEndPlaneCoordinate x‖) := by
      change -costaHalfGraphHeight (-Complex.I * costaEndPlaneCoordinate x) -
        costaCatenoidLogCoefficient * Real.log ‖x‖ = _
      rw [hrotNorm]
      ring
    _ = -costaHalfCompactRadialRemainder
        (costaCatenoidHorizontalInversion (-Complex.I * costaEndPlaneCoordinate x)) :=
      congrArg Neg.neg hEqx
    _ = costaUpperCompactifiedEndCorrection (CostaChallenge.articlePlanarInversion x) := by
      rw [costaUpperCompactifiedEndCorrection,
        costaUpperCatenoidInversion_eq_compactifiedInversion hxne]

lemma costaPlanarEndHeight_isPlanar : IsPlanarEndGraph costaPlanarEndHeight 0 0 := by
  refine ⟨isRegularEndGraph_of_complex costaPlanarGraphHeight_eventually_smooth ?_, rfl⟩
  simpa only [zero_mul, zero_add, sub_zero] using costaPlanarGraphHeight_isLittleO_inv.isBigO

lemma norm_fderiv_costaPlanarEndHeight_le {x : CostaEndPlane}
    (hf : DifferentiableAt ℝ costaPlanarGraphHeight (costaEndPlaneCoordinate x)) :
    ‖fderiv ℝ costaPlanarEndHeight x‖ ≤
      ‖fderiv ℝ costaPlanarGraphHeight (costaEndPlaneCoordinate x)‖ := by
  let L : CostaEndPlane →L[ℝ] ℂ := costaEndPlaneCoordinate.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoord : HasFDerivAt (costaEndPlaneCoordinate : CostaEndPlane → ℂ) L x :=
    ContinuousLinearMap.hasFDerivAt L
  have hcomp := hf.hasFDerivAt.comp x hcoord
  have hderiv : fderiv ℝ costaPlanarEndHeight x =
      (fderiv ℝ costaPlanarGraphHeight (costaEndPlaneCoordinate x)).comp L := by
    exact hcomp.fderiv
  rw [hderiv]
  calc
    ‖(fderiv ℝ costaPlanarGraphHeight (costaEndPlaneCoordinate x)).comp L‖ ≤
        ‖fderiv ℝ costaPlanarGraphHeight (costaEndPlaneCoordinate x)‖ * ‖L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ costaPlanarGraphHeight (costaEndPlaneCoordinate x)‖ := by
      simp [L, costaEndPlaneCoordinate.norm_toContinuousLinearMap]

lemma norm_fderiv_comp_costaEndPlaneCoordinate_le {f : ℂ → ℝ}
    {x : CostaEndPlane} (hf : DifferentiableAt ℝ f (costaEndPlaneCoordinate x)) :
    ‖fderiv ℝ (fun y : CostaEndPlane => f (costaEndPlaneCoordinate y)) x‖ ≤
      ‖fderiv ℝ f (costaEndPlaneCoordinate x)‖ := by
  let L : CostaEndPlane →L[ℝ] ℂ := costaEndPlaneCoordinate.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoord : HasFDerivAt (costaEndPlaneCoordinate : CostaEndPlane → ℂ) L x :=
    ContinuousLinearMap.hasFDerivAt L
  have hcomp := hf.hasFDerivAt.comp x hcoord
  have hderiv : fderiv ℝ (fun y : CostaEndPlane => f (costaEndPlaneCoordinate y)) x =
      (fderiv ℝ f (costaEndPlaneCoordinate x)).comp L := hcomp.fderiv
  rw [hderiv]
  calc
    ‖(fderiv ℝ f (costaEndPlaneCoordinate x)).comp L‖ ≤
        ‖fderiv ℝ f (costaEndPlaneCoordinate x)‖ * ‖L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ f (costaEndPlaneCoordinate x)‖ := by
      simp [L, costaEndPlaneCoordinate.norm_toContinuousLinearMap]

/-- The actual planar Costa end satisfies the exact surface-case dipole
expansion. Its dipole coefficient is zero: the compactified height has zero
value and zero first derivative, and the quantitative exterior estimate is
already `O(|x|⁻²)`. -/
theorem costaPlanarEndHeight_hasPlanarDipoleExpansion :
    HasPlanarDipoleExpansion costaPlanarEndHeight 0 0 := by
  obtain ⟨C, R, hC, _hR, hbounds⟩ := exists_costaPlanarHeight_and_slope_bounds
  refine ⟨max R 1, C, 0, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hC.le, ?_⟩
  intro x hx
  have hu : R ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hval := (hbounds (costaEndPlaneCoordinate x) hu).1
  simpa [costaPlanarEndHeight, div_eq_mul_inv] using hval

/-- The actual planar Costa graph has bounded gradient in its orthonormal
horizontal coordinates. The estimate is transferred through the explicit
linear isometry from `CostaEndPlane` to the complex chart. -/
theorem costaPlanarEndHeight_hasBoundedGraphGradient :
    HasBoundedGraphGradient costaPlanarEndHeight := by
  obtain ⟨C, R, hC, _hR, hbounds⟩ := exists_costaPlanarHeight_and_slope_bounds
  refine ⟨max R 1, C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hC.le, ?_⟩
  intro x hx
  have hu : R ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hpoint := hbounds (costaEndPlaneCoordinate x) hu
  have hunit : ‖(costaEndPlaneCoordinate x)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have hxnorm : max R 1 ≤ ‖costaEndPlaneCoordinate x‖ := by
      rw [costaEndPlaneCoordinate.norm_map]
      exact hx
    have hnorm : 1 ≤ ‖costaEndPlaneCoordinate x‖ :=
      le_trans (le_max_right _ _) hxnorm
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hnorm)
  have hpow : ‖(costaEndPlaneCoordinate x)⁻¹‖ ^ 3 ≤ (1 : ℝ) := by
    calc
      ‖(costaEndPlaneCoordinate x)⁻¹‖ ^ 3 ≤ (1 : ℝ) ^ 3 := by gcongr
      _ = 1 := by norm_num
  have hbound : C * ‖(costaEndPlaneCoordinate x)⁻¹‖ ^ 3 ≤ C := by
    calc
      C * ‖(costaEndPlaneCoordinate x)⁻¹‖ ^ 3 ≤ C * 1 :=
        mul_le_mul_of_nonneg_left hpow hC.le
      _ = C := mul_one _
  have hdiff : DifferentiableAt ℝ costaPlanarGraphHeight (costaEndPlaneCoordinate x) :=
    hpoint.2.2.differentiableAt (by norm_num)
  exact (norm_fderiv_costaPlanarEndHeight_le hdiff).trans (hpoint.2.1.trans hbound)

/-- The actual planar Costa end satisfies the complete graph-level
Mazet--Mendes regularity conditions in dimension two. -/
theorem costaPlanarEndHeight_isMazetMendesRegularEndGraph :
    IsMazetMendesRegularEndGraph costaPlanarEndHeight 0 0 := by
  exact ⟨costaPlanarEndHeight_isPlanar.1,
    costaPlanarEndHeight_hasBoundedGraphGradient,
    costaPlanarEndHeight_hasPlanarDipoleExpansion⟩

lemma costaLowerEndHeight_isCatenoidal :
    IsCatenoidalEndGraph costaLowerEndHeight (-costaCatenoidLogCoefficient) costaHalfRadialConstant := by
  refine ⟨isRegularEndGraph_of_complex costaHalfGraphHeight_eventually_smooth ?_,
    neg_ne_zero.mpr costaCatenoidLogCoefficient_pos.ne'⟩
  convert! costaHalfGraphHeight_radial_isBigO_inv using 1
  funext u
  ring

lemma costaUpperEndHeight_isCatenoidal :
    IsCatenoidalEndGraph costaUpperEndHeight costaCatenoidLogCoefficient (-costaHalfRadialConstant) := by
  refine ⟨isRegularEndGraph_of_complex costaUpperGraphHeight_eventually_smooth ?_,
    costaCatenoidLogCoefficient_pos.ne'⟩
  convert! costaUpperGraphHeight_radial_isBigO_inv using 1
  funext u
  ring

/-- The lower original Costa catenoidal end has bounded graph gradient in its
orthonormal horizontal coordinates. This statement concerns the base Costa
surface, before solving the free-boundary perturbation problem. -/
theorem costaLowerEndHeight_hasBoundedGraphGradient :
    HasBoundedGraphGradient costaLowerEndHeight := by
  obtain ⟨C, R, hC, hR, hbounds⟩ := exists_costaCatenoid_slope_bounds
  refine ⟨max R 1, C, lt_of_lt_of_le hR (le_max_left _ _), hC.le, ?_⟩
  intro x hx
  have hu : R ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hunit : 1 ≤ ‖costaEndPlaneCoordinate x‖ :=
    le_trans (le_max_right R 1) (by rw [costaEndPlaneCoordinate.norm_map]; exact hx)
  have hpoint := hbounds (costaEndPlaneCoordinate x) hu
  have hinv : ‖(costaEndPlaneCoordinate x)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hunit
  have hterm : C * ‖(costaEndPlaneCoordinate x)⁻¹‖ ≤ C := by
    calc
      C * ‖(costaEndPlaneCoordinate x)⁻¹‖ ≤ C * 1 :=
        mul_le_mul_of_nonneg_left hinv hC.le
      _ = C := mul_one _
  have hdiff : DifferentiableAt ℝ costaHalfGraphHeight (costaEndPlaneCoordinate x) :=
    hpoint.2.2.2.2.1.differentiableAt (by norm_num)
  exact (norm_fderiv_comp_costaEndPlaneCoordinate_le hdiff).trans
    (hpoint.1.trans hterm)

/-- The upper original Costa catenoidal end has bounded graph gradient in its
orthonormal horizontal coordinates. -/
theorem costaUpperEndHeight_hasBoundedGraphGradient :
    HasBoundedGraphGradient costaUpperEndHeight := by
  obtain ⟨C, R, hC, hR, hbounds⟩ := exists_costaCatenoid_slope_bounds
  refine ⟨max R 1, C, lt_of_lt_of_le hR (le_max_left _ _), hC.le, ?_⟩
  intro x hx
  have hu : R ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hunit : 1 ≤ ‖costaEndPlaneCoordinate x‖ :=
    le_trans (le_max_right R 1) (by rw [costaEndPlaneCoordinate.norm_map]; exact hx)
  have hpoint := hbounds (costaEndPlaneCoordinate x) hu
  have hinv : ‖(costaEndPlaneCoordinate x)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hunit
  have hterm : C * ‖(costaEndPlaneCoordinate x)⁻¹‖ ≤ C := by
    calc
      C * ‖(costaEndPlaneCoordinate x)⁻¹‖ ≤ C * 1 :=
        mul_le_mul_of_nonneg_left hinv hC.le
      _ = C := mul_one _
  have hdiff : DifferentiableAt ℝ costaUpperGraphHeight (costaEndPlaneCoordinate x) :=
    hpoint.2.2.2.2.2.differentiableAt (by norm_num)
  exact (norm_fderiv_comp_costaEndPlaneCoordinate_le hdiff).trans
    (hpoint.2.1.trans hterm)

/-- The lower original Costa end satisfies the exact two-dimensional
logarithmic-plus-dipole expansion. The coefficient is the actual first jet of
its C² compactified correction. -/
theorem costaLowerEndHeight_hasPlanarDipoleExpansion :
    HasPlanarDipoleExpansion costaLowerEndHeight
      (-costaCatenoidLogCoefficient) costaHalfRadialConstant := by
  obtain ⟨R, C, c, hR, hC, hTaylor⟩ :=
    CostaChallenge.exists_exact_planar_dipole_expansion_of_compactified_c2
      costaLowerCompactifiedEndCorrection costaLowerCompactifiedEndCorrection_contDiffAt
  obtain ⟨r, hr, hgraph⟩ :=
    (Filter.hasBasis_cobounded_norm (E := CostaEndPlane)).mem_iff.mp
      costaLowerEndHeight_radial_eventuallyEq_compactified
  have hzero : costaLowerCompactifiedEndCorrection 0 = costaHalfRadialConstant := by
    simp [costaLowerCompactifiedEndCorrection, costaHalfCompactRadialRemainder_zero]
  refine ⟨max R r, C, c, lt_of_lt_of_le hR (le_max_left _ _), hC, ?_⟩
  intro x hx
  have hxR : R ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hxr : r ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hgraphx := hgraph hxr
  change costaLowerEndHeight x + costaCatenoidLogCoefficient * Real.log ‖x‖ =
    costaLowerCompactifiedEndCorrection (CostaChallenge.articlePlanarInversion x) at hgraphx
  have hTaylorx := hTaylor x hxR
  have hrewrite : costaLowerEndHeight x -
      ((-costaCatenoidLogCoefficient) * Real.log ‖x‖ + costaHalfRadialConstant +
        inner ℝ c x / ‖x‖ ^ 2) =
      (costaLowerEndHeight x + costaCatenoidLogCoefficient * Real.log ‖x‖) -
        (costaHalfRadialConstant + inner ℝ c x / ‖x‖ ^ 2) := by ring
  rw [hrewrite, hgraphx]
  simpa [hzero] using hTaylorx

/-- The upper original Costa end satisfies the exact two-dimensional
logarithmic-plus-dipole expansion. Its compactified correction is the rotated
negative of the lower correction. -/
theorem costaUpperEndHeight_hasPlanarDipoleExpansion :
    HasPlanarDipoleExpansion costaUpperEndHeight
      costaCatenoidLogCoefficient (-costaHalfRadialConstant) := by
  obtain ⟨R, C, c, hR, hC, hTaylor⟩ :=
    CostaChallenge.exists_exact_planar_dipole_expansion_of_compactified_c2
      costaUpperCompactifiedEndCorrection costaUpperCompactifiedEndCorrection_contDiffAt
  obtain ⟨r, hr, hgraph⟩ :=
    (Filter.hasBasis_cobounded_norm (E := CostaEndPlane)).mem_iff.mp
      costaUpperEndHeight_radial_eventuallyEq_compactified
  have hzero : costaUpperCompactifiedEndCorrection 0 = -costaHalfRadialConstant := by
    simp [costaUpperCompactifiedEndCorrection, costaHalfCompactRadialRemainder_zero]
  refine ⟨max R r, C, c, lt_of_lt_of_le hR (le_max_left _ _), hC, ?_⟩
  intro x hx
  have hxR : R ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hxr : r ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hgraphx := hgraph hxr
  change costaUpperEndHeight x - costaCatenoidLogCoefficient * Real.log ‖x‖ =
    costaUpperCompactifiedEndCorrection (CostaChallenge.articlePlanarInversion x) at hgraphx
  have hTaylorx := hTaylor x hxR
  have hrewrite : costaUpperEndHeight x -
      (costaCatenoidLogCoefficient * Real.log ‖x‖ + (-costaHalfRadialConstant) +
        inner ℝ c x / ‖x‖ ^ 2) =
      (costaUpperEndHeight x - costaCatenoidLogCoefficient * Real.log ‖x‖) -
        (-costaHalfRadialConstant + inner ℝ c x / ‖x‖ ^ 2) := by ring
  rw [hrewrite, hgraphx]
  simpa [hzero] using hTaylorx

/-- The lower original Costa catenoidal graph meets the graph-level
Mazet--Mendes regularity conditions. It is a base-end statement, not a proof
of the corresponding three ends of the perturbed free-boundary surface. -/
theorem costaLowerEndHeight_isMazetMendesRegularEndGraph :
    IsMazetMendesRegularEndGraph costaLowerEndHeight
      (-costaCatenoidLogCoefficient) costaHalfRadialConstant := by
  exact ⟨costaLowerEndHeight_isCatenoidal.1,
    costaLowerEndHeight_hasBoundedGraphGradient,
    costaLowerEndHeight_hasPlanarDipoleExpansion⟩

/-- The upper original Costa catenoidal graph meets the graph-level
Mazet--Mendes regularity conditions. -/
theorem costaUpperEndHeight_isMazetMendesRegularEndGraph :
    IsMazetMendesRegularEndGraph costaUpperEndHeight
      costaCatenoidLogCoefficient (-costaHalfRadialConstant) := by
  exact ⟨costaUpperEndHeight_isCatenoidal.1,
    costaUpperEndHeight_hasBoundedGraphGradient,
    costaUpperEndHeight_hasPlanarDipoleExpansion⟩

lemma costaEndGraphPoint_horizontal_eq {f g : CostaEndPlane → ℝ} {x y : CostaEndPlane}
    (he : costaEndGraphPoint f x = costaEndGraphPoint g y) : x = y := by
  ext j
  fin_cases j
  · exact congrArg (fun v : CostaAmbient => v 0) he
  · exact congrArg (fun v : CostaAmbient => v 1) he


lemma exists_costaEndGraphs_ordered : ∃ R : ℝ, 0 < R ∧ ∀ x : CostaEndPlane, R ≤ ‖x‖ →
    costaLowerEndHeight x < costaPlanarEndHeight x ∧ costaPlanarEndHeight x < costaUpperEndHeight x := by
  have hp : ∀ᶠ u in cobounded ℂ, |costaPlanarGraphHeight u| < 1 := by
    have h := tendsto_costaPlanarGraphHeight.norm
    exact h.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))
  have hl := tendsto_atBot.1 tendsto_costaHalfGraphHeight (-2)
  have hu := tendsto_atTop.1 tendsto_costaUpperGraphHeight 2
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp (hp.and (hl.and hu))
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hxr : r ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hv := hr hxr
  change costaHalfGraphHeight (costaEndPlaneCoordinate x) < costaPlanarGraphHeight (costaEndPlaneCoordinate x) ∧
    costaPlanarGraphHeight (costaEndPlaneCoordinate x) < costaUpperGraphHeight (costaEndPlaneCoordinate x)
  have habs := abs_lt.mp hv.1
  constructor <;> linarith [hv.2.1, hv.2.2]


lemma exists_costaEndGraphs_in_actual_image : ∃ R : ℝ, 0 < R ∧ ∀ x : CostaEndPlane, R ≤ ‖x‖ →
    costaEndGraphPoint costaPlanarEndHeight x ∈ Set.range costaEuclideanTorusMap ∧
    costaEndGraphPoint costaLowerEndHeight x ∈ Set.range costaEuclideanTorusMap ∧
    costaEndGraphPoint costaUpperEndHeight x ∈ Set.range costaEuclideanTorusMap := by
  have h := (costaPlanarGraphParameter_eventually_regular.and costaPlanarGraph_eventually_position).and
    ((costaHalfGraphDisplacement_eventually_regular.and costaHalfGraph_eventually_position).and
      (costaUpperGraphParameter_eventually_regular.and costaUpperGraph_eventually_position))
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp h
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hxr : r ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans hx
  have hv := hr hxr
  have lift (z : ℂ) (hz : z ∈ costaRegularParameters) :
      costaEuclideanCover z ∈ Set.range costaEuclideanTorusMap := by
    exact ⟨⟨(z : CostaParameterTorus), (mem_costaRegularTorusDomain z).mpr hz⟩, costaEuclideanTorusMap_lift hz⟩
  refine ⟨?_, ?_, ?_⟩
  · have hi := lift _ hv.1.1
    rw [hv.1.2] at hi
    simpa [costaEndGraphPoint, costaPlanarEndHeight, costaEndPlaneCoordinate] using hi
  · have hi := lift _ hv.2.1.1
    rw [hv.2.1.2] at hi
    simpa [costaEndGraphPoint, costaLowerEndHeight, costaEndPlaneCoordinate] using hi
  · have hi := lift _ hv.2.2.1
    rw [hv.2.2.2] at hi
    simpa [costaEndGraphPoint, costaUpperEndHeight, costaEndPlaneCoordinate] using hi

end SteklovLean.Costa
