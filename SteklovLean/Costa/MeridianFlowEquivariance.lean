module

public import SteklovLean.Costa.ArticleSymmetryGroup
public import SteklovLean.Costa.SphericalMeridianField

@[expose] public section

/-! Equivariance of the actual uncut spherical meridian flow under the Costa
ambient symmetry group. This is the local-flow part of the symmetry needed for
the article's cutoff deformation. -/
noncomputable section
namespace SteklovLean.Costa

open scoped RealInnerProductSpace

lemma costaVerticalUnitDirection_inner (x : CostaAmbient) :
    inner ℝ x costaVerticalUnitDirection = x 2 := by
  let v := costaAmbientCoordinates.symm x
  have hrep : costaAmbientCoordinates v = x := by simp [v]
  calc
    inner ℝ x costaVerticalUnitDirection =
        inner ℝ (costaAmbientCoordinates v) costaVerticalUnitDirection := by rw [hrep]
    _ = (costaAmbientCoordinates v) 2 := by
      rw [costaVerticalUnitDirection, inner_costaAmbientCoordinates]
      simp [dotProduct, Fin.sum_univ_three]
      rfl
    _ = x 2 := by rw [hrep]

lemma costaArticleSymmetryGroup_verticalCoordinate
    (e : costaArticleSymmetryGroup) (x : CostaAmbient) :
    (e.val x) 2 = costaArticleCharacter e * x 2 := by
  obtain ⟨g, hg⟩ := costaArticleSymmetryGroup_preimage e
  have hcharacter : costaArticleCharacter e = costaDihedralCharacter g := by
    change (e.val costaVerticalUnitDirection) 2 = costaDihedralCharacter g
    rw [← hg]
    rfl
  rw [← hg]
  rw [costaDihedralRepresentation_vertical, ← hcharacter]

lemma costaArticleCharacter_sq (e : costaArticleSymmetryGroup) :
    costaArticleCharacter e ^ 2 = 1 := by
  rcases costaArticleCharacter_sign e with h | h <;> simp [h]

/-- Powers of the quarter-turn preserve the vertical axis and act on it by
the same sign as the article character. -/
lemma costaAmbientRotation_pow_verticalUnit (n : ℕ) :
    (costaAmbientRotation ^ n) costaVerticalUnitDirection =
      (-1 : ℝ) ^ n • costaVerticalUnitDirection := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      have hrot : costaAmbientRotation costaVerticalUnitDirection =
          -costaVerticalUnitDirection := by
        ext j
        fin_cases j <;>
          simp [costaAmbientRotation_apply, costaVerticalUnitDirection,
            costaAmbientCoordinates]
      rw [hrot, map_neg, ih]
      have hp : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
        rw [pow_succ]
        ring
      rw [hp]
      simp

lemma costaDihedralRepresentation_verticalUnit (g : DihedralGroup 4) :
    costaDihedralRepresentation g costaVerticalUnitDirection =
      costaDihedralCharacter g • costaVerticalUnitDirection := by
  cases g with
  | r i =>
      change (costaAmbientRotation ^ i.val) costaVerticalUnitDirection = _
      rw [costaAmbientRotation_pow_verticalUnit, costaDihedralCharacter_r]
  | sr i =>
      change costaAmbientReflection ((costaAmbientRotation ^ i.val)
        costaVerticalUnitDirection) = _
      rw [costaAmbientRotation_pow_verticalUnit, costaAmbientReflection_apply,
        costaDihedralCharacter_sr]
      ext j
      fin_cases j <;> simp [costaVerticalUnitDirection, costaAmbientCoordinates]

/-- Every Costa ambient symmetry sends the vertical unit vector to its vertical
character times that vector. -/
lemma costaArticleSymmetryGroup_verticalUnit
    (e : costaArticleSymmetryGroup) :
    e.val costaVerticalUnitDirection =
      costaArticleCharacter e • costaVerticalUnitDirection := by
  obtain ⟨g, hg⟩ := costaArticleSymmetryGroup_preimage e
  have hcharacter : costaArticleCharacter e = costaDihedralCharacter g := by
    change (e.val costaVerticalUnitDirection) 2 = costaDihedralCharacter g
    rw [← hg]
    rfl
  rw [← hg, hcharacter]
  exact costaDihedralRepresentation_verticalUnit g

/-- The meridian vector field transforms with the article's vertical
character. -/
theorem costaSphericalMeridianField_equivariant
    (e : costaArticleSymmetryGroup) (x : CostaAmbient) :
    costaSphericalMeridianField (e.val x) =
      costaArticleCharacter e • e.val (costaSphericalMeridianField x) := by
  let χ := costaArticleCharacter e
  have hχ : χ ^ 2 = 1 := costaArticleCharacter_sq e
  have hcoord : (e.val x) 2 = χ * x 2 :=
    costaArticleSymmetryGroup_verticalCoordinate e x
  have hnorm : ‖e.val x‖ = ‖x‖ := e.val.norm_map x
  have hvertical : e.val costaVerticalUnitDirection = χ • costaVerticalUnitDirection :=
    costaArticleSymmetryGroup_verticalUnit e
  have hmap : e.val (costaSphericalMeridianField x) =
      χ • costaVerticalUnitDirection - (x 2 / ‖x‖ ^ 2) • e.val x := by
    rw [costaSphericalMeridianField, e.val.map_sub, e.val.map_smul, hvertical]
  change costaSphericalMeridianField (e.val x) = χ • e.val (costaSphericalMeridianField x)
  rw [costaSphericalMeridianField, hcoord, hnorm]
  rw [hmap, smul_sub, smul_smul]
  have hχmul : χ * χ = 1 := by nlinarith [hχ]
  rw [hχmul, one_smul]
  rw [smul_smul]
  have hscalar : χ * (x 2 / ‖x‖ ^ 2) = χ * x 2 / ‖x‖ ^ 2 := by ring
  rw [hscalar]

lemma costaVerticalCoordinate_abs_le_norm (x : CostaAmbient) :
    |x 2| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x costaVerticalUnitDirection
  rw [costaVerticalUnitDirection_inner] at h
  have hunit : ‖costaVerticalUnitDirection‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [costaVerticalUnitDirection, costaAmbientCoordinates, Fin.sum_univ_three]
  simpa [hunit] using h

/-- The uncut meridian field is globally Lipschitz on each centered ambient
sphere, with a constant depending only on its positive radius. -/
lemma costaSphericalMeridianField_lipschitzOn_sphere (r : ℝ) (hr : 0 < r) :
    LipschitzOnWith ⟨2 / r, by positivity⟩ costaSphericalMeridianField
      {x : CostaAmbient | ‖x‖ = r} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  change ‖costaSphericalMeridianField y - costaSphericalMeridianField z‖ ≤
    (2 / r) * ‖y - z‖
  change ‖y‖ = r at hy
  change ‖z‖ = r at hz
  have hycoord : |y 2| ≤ r := by simpa [hy] using costaVerticalCoordinate_abs_le_norm y
  have hzcoord : |z 2| ≤ r := by simpa [hz] using costaVerticalCoordinate_abs_le_norm z
  have hdiffcoord : |z 2 - y 2| ≤ ‖z - y‖ := by
    simpa using costaVerticalCoordinate_abs_le_norm (z - y)
  have hform : costaSphericalMeridianField y - costaSphericalMeridianField z =
      -(y 2 / r ^ 2) • (y - z) + ((z 2 - y 2) / r ^ 2) • z := by
    rw [costaSphericalMeridianField, costaSphericalMeridianField, hy, hz]
    module
  have hfirst : |y 2 / r ^ 2| ≤ 1 / r := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hr)]
    calc
      |y 2| / r ^ 2 ≤ r / r ^ 2 := div_le_div_of_nonneg_right hycoord (sq_nonneg r)
      _ = 1 / r := by field_simp [ne_of_gt hr]
  have hsecond : |(z 2 - y 2) / r ^ 2| * ‖z‖ ≤
      (1 / r) * ‖y - z‖ := by
    rw [hz, abs_div, abs_of_pos (sq_pos_of_pos hr)]
    calc
      |z 2 - y 2| / r ^ 2 * r ≤ ‖z - y‖ / r ^ 2 * r :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hdiffcoord (sq_nonneg r)) (by positivity)
      _ = (1 / r) * ‖y - z‖ := by
        rw [norm_sub_rev z y]
        field_simp [ne_of_gt hr]
  have hnormLeft : ‖-(y 2 / r ^ 2) • (y - z)‖ =
      |y 2 / r ^ 2| * ‖y - z‖ := by
    calc
      ‖-(y 2 / r ^ 2) • (y - z)‖ = ‖-(y 2 / r ^ 2)‖ * ‖y - z‖ := norm_smul _ _
      _ = |y 2 / r ^ 2| * ‖y - z‖ := by rw [Real.norm_eq_abs, abs_neg]
  have hnormRight : ‖((z 2 - y 2) / r ^ 2) • z‖ =
      |(z 2 - y 2) / r ^ 2| * ‖z‖ := by
    calc
      ‖((z 2 - y 2) / r ^ 2) • z‖ = ‖(z 2 - y 2) / r ^ 2‖ * ‖z‖ := norm_smul _ _
      _ = |(z 2 - y 2) / r ^ 2| * ‖z‖ := by rw [Real.norm_eq_abs]
  calc
    ‖costaSphericalMeridianField y - costaSphericalMeridianField z‖ =
        ‖-(y 2 / r ^ 2) • (y - z) + ((z 2 - y 2) / r ^ 2) • z‖ := by rw [hform]
    _ ≤ ‖-(y 2 / r ^ 2) • (y - z)‖ + ‖((z 2 - y 2) / r ^ 2) • z‖ := norm_add_le _ _
    _ = |y 2 / r ^ 2| * ‖y - z‖ + |(z 2 - y 2) / r ^ 2| * ‖z‖ := by
      rw [hnormLeft, hnormRight]
    _ ≤ (1 / r) * ‖y - z‖ + (1 / r) * ‖y - z‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hfirst (norm_nonneg _)) hsecond
    _ = (2 / r) * ‖y - z‖ := by ring

/-- The explicit all-time uncut meridian flow is equivariant under the Costa
group, with time reversed precisely when the vertical character is negative. -/
theorem costaSphericalMeridianPath_equivariant
    (e : costaArticleSymmetryGroup) (x : CostaAmbient) (hx : x ≠ 0) (t : ℝ) :
    costaSphericalMeridianPath (e.val x) t =
      e.val (costaSphericalMeridianPath x (costaArticleCharacter e * t)) := by
  let χ := costaArticleCharacter e
  let r := ‖x‖
  let f : ℝ → CostaAmbient := fun s => costaSphericalMeridianPath (e.val x) s
  let g : ℝ → CostaAmbient := fun s => e.val (costaSphericalMeridianPath x (χ * s))
  let v : ℝ → CostaAmbient → CostaAmbient := fun _ y => costaSphericalMeridianField y
  let S : ℝ → Set CostaAmbient := fun _ => {y | ‖y‖ = r}
  let K : NNReal := ⟨2 / r, by positivity⟩
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hxE : e.val x ≠ 0 := by
    intro h
    have hn : ‖e.val x‖ = 0 := norm_eq_zero.mpr h
    rw [e.val.norm_map] at hn
    exact hx (norm_eq_zero.mp hn)
  have hnormE : ‖e.val x‖ = r := by rw [e.val.norm_map]
  have hLip : ∀ s, LipschitzOnWith K (v s) (S s) := by
    intro s
    simpa [v, S, K] using costaSphericalMeridianField_lipschitzOn_sphere r hr
  have hf : ∀ s, HasDerivAt f (v s (f s)) s ∧ f s ∈ S s := by
    intro s
    constructor
    · simpa [f, v] using costaSphericalMeridianPath_hasDerivAt (e.val x) hxE s
    · change ‖costaSphericalMeridianPath (e.val x) s‖ = r
      have hsq := costaSphericalMeridianPath_norm_sq (e.val x) s hxE
      rw [hnormE] at hsq
      nlinarith [hsq, norm_nonneg (costaSphericalMeridianPath (e.val x) s)]
  have hg : ∀ s, HasDerivAt g (v s (g s)) s ∧ g s ∈ S s := by
    intro s
    constructor
    · have htime : HasDerivAt (fun u : ℝ => χ * u) χ s := by
        simpa [mul_comm] using (hasDerivAt_id s).const_mul χ
      have hpath := costaSphericalMeridianPath_hasDerivAt x hx (χ * s)
      have hcomp := HasDerivAt.scomp (𝕜 := ℝ) s hpath htime
      have hlin := e.val.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hcomp
      have hcov := costaSphericalMeridianField_equivariant e
        (costaSphericalMeridianPath x (χ * s))
      have hcov' : costaSphericalMeridianField
          (e.val (costaSphericalMeridianPath x (χ * s))) =
          χ • e.val (costaSphericalMeridianField
            (costaSphericalMeridianPath x (χ * s))) := by
        simpa [χ] using hcov
      change HasDerivAt g
        (costaSphericalMeridianField (e.val (costaSphericalMeridianPath x (χ * s)))) s
      rw [hcov']
      simpa [g, Function.comp_def, map_smul] using hlin
    · change ‖e.val (costaSphericalMeridianPath x (χ * s))‖ = r
      rw [e.val.norm_map]
      have hsq := costaSphericalMeridianPath_norm_sq x (χ * s) hx
      dsimp [r]
      nlinarith [hsq, norm_nonneg (costaSphericalMeridianPath x (χ * s))]
  have hzero : f 0 = g 0 := by
    simp [f, g, costaSphericalMeridianPath_zero, hx, hxE]
  have heq := ODE_solution_unique_univ (K := K) (v := v) (s := S)
    (f := f) (g := g) (t₀ := 0) hLip hf hg hzero
  exact congrFun heq t

/-- The vertical velocity used on an article end slab, with the end sign as
an explicit scalar function. -/
def costaArticleEndVelocity (varsigma : CostaAmbient → ℝ) (x : CostaAmbient) :
    CostaAmbient := varsigma x • costaVerticalUnitDirection

/-- The signed vertical end velocity has the article covariance when the end
label is invariant under the Costa group action. -/
lemma costaArticleEndVelocity_equivariant
    (e : costaArticleSymmetryGroup) (varsigma : CostaAmbient → ℝ)
    (hvarsigma : ∀ x, varsigma (e.val x) = varsigma x) (x : CostaAmbient) :
    costaArticleEndVelocity varsigma (e.val x) =
      costaArticleCharacter e • e.val (costaArticleEndVelocity varsigma x) := by
  change varsigma (e.val x) • costaVerticalUnitDirection =
    costaArticleCharacter e • e.val (varsigma x • costaVerticalUnitDirection)
  rw [hvarsigma x, e.val.map_smul, costaArticleSymmetryGroup_verticalUnit]
  rcases costaArticleCharacter_sign e with h | h
  · rw [h]
    simp
  · rw [h]
    simp

/-- The article cutoff formula as a blend of the spherical meridian field, an
extended normal field, and the signed vertical end velocity. -/
def costaArticleCutoffBlend (eta etaInf : CostaAmbient → ℝ)
    (normalExtension endVelocity : CostaAmbient → CostaAmbient) (x : CostaAmbient) :
    CostaAmbient :=
  eta x • costaSphericalMeridianField x +
    (1 - eta x - etaInf x) • normalExtension x +
    etaInf x • endVelocity x

/-- A scalar cutoff depending only on the ambient radius. -/
def costaRadialCutoff (f : ℝ → ℝ) (x : CostaAmbient) : ℝ := f ‖x‖

/-- Radial cutoff coefficients are invariant under every article symmetry. -/
lemma costaRadialCutoff_invariant (e : costaArticleSymmetryGroup)
    (f : ℝ → ℝ) (x : CostaAmbient) :
    costaRadialCutoff f (e.val x) = costaRadialCutoff f x := by
  simp [costaRadialCutoff, e.val.norm_map]

/-- Invariant cutoff coefficients preserve the article covariance when the
three velocity fields have it individually. This is the algebraic step for
the article's global cutoff field; existence and regularity of its geometric
inputs are separate claims. -/
theorem costaArticleCutoffBlend_equivariant
    (e : costaArticleSymmetryGroup) (eta etaInf : CostaAmbient → ℝ)
    (normalExtension endVelocity : CostaAmbient → CostaAmbient)
    (heta : ∀ x, eta (e.val x) = eta x)
    (hetaInf : ∀ x, etaInf (e.val x) = etaInf x)
    (hnormal : ∀ x, normalExtension (e.val x) =
      costaArticleCharacter e • e.val (normalExtension x))
    (hend : ∀ x, endVelocity (e.val x) =
      costaArticleCharacter e • e.val (endVelocity x))
    (x : CostaAmbient) :
    costaArticleCutoffBlend eta etaInf normalExtension endVelocity (e.val x) =
      costaArticleCharacter e • e.val
        (costaArticleCutoffBlend eta etaInf normalExtension endVelocity x) := by
  rw [costaArticleCutoffBlend, costaArticleCutoffBlend,
    heta x, hetaInf x, costaSphericalMeridianField_equivariant,
    hnormal x, hend x]
  rw [map_add, map_add, e.val.map_smul, e.val.map_smul, e.val.map_smul]
  module

/-- The cutoff-blend covariance specializes to radial article cutoffs. The
only geometric input left in the identity is the covariance of the extended
normal and the invariance of the end label. -/
theorem costaArticleRadialCutoffBlend_equivariant
    (e : costaArticleSymmetryGroup) (eta etaInf : ℝ → ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (varsigma : CostaAmbient → ℝ)
    (hvarsigma : ∀ x, varsigma (e.val x) = varsigma x)
    (hnormal : ∀ x, normalExtension (e.val x) =
      costaArticleCharacter e • e.val (normalExtension x))
    (x : CostaAmbient) :
    costaArticleCutoffBlend (costaRadialCutoff eta) (costaRadialCutoff etaInf)
      normalExtension (costaArticleEndVelocity varsigma) (e.val x) =
      costaArticleCharacter e • e.val
        (costaArticleCutoffBlend (costaRadialCutoff eta) (costaRadialCutoff etaInf)
          normalExtension (costaArticleEndVelocity varsigma) x) := by
  apply costaArticleCutoffBlend_equivariant e (costaRadialCutoff eta)
    (costaRadialCutoff etaInf) normalExtension (costaArticleEndVelocity varsigma)
  · exact costaRadialCutoff_invariant e eta
  · exact costaRadialCutoff_invariant e etaInf
  · exact hnormal
  · exact costaArticleEndVelocity_equivariant e varsigma hvarsigma

end SteklovLean.Costa
