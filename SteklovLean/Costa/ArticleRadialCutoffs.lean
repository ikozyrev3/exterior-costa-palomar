module

public import SteklovLean.Costa.MeridianFlowEquivariance

@[expose] public section

/-! Concrete smooth radial cutoffs with the plateaus and separated supports
used in the Costa article's deformation field. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff

/-- The inner cutoff profile equals one through radius `2ρ` and vanishes from
radius `3ρ` onward. -/
def costaArticleInnerCutoffProfile (ρ r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r ^ 2 - (2 * ρ) ^ 2) / ((3 * ρ) ^ 2 - (2 * ρ) ^ 2))

/-- The outer cutoff profile vanishes through radius `R` and equals one from
radius `2R` onward. -/
def costaArticleOuterCutoffProfile (R r : ℝ) : ℝ :=
  Real.smoothTransition ((r ^ 2 - R ^ 2) / ((2 * R) ^ 2 - R ^ 2))

/-- The article's inner cutoff evaluated at the actual Costa ambient radius. -/
def costaArticleInnerCutoff (ρ : ℝ) (x : CostaAmbient) : ℝ :=
  costaArticleInnerCutoffProfile ρ ‖x‖

/-- The article's end cutoff evaluated at the actual Costa ambient radius. -/
def costaArticleOuterCutoff (R : ℝ) (x : CostaAmbient) : ℝ :=
  costaArticleOuterCutoffProfile R ‖x‖

theorem costaArticleInnerCutoffProfile_contDiff (ρ : ℝ) :
    ContDiff ℝ ∞ (costaArticleInnerCutoffProfile ρ) := by
  fun_prop [costaArticleInnerCutoffProfile]

theorem costaArticleOuterCutoffProfile_contDiff (R : ℝ) :
    ContDiff ℝ ∞ (costaArticleOuterCutoffProfile R) := by
  fun_prop [costaArticleOuterCutoffProfile]

/-- Although the norm itself is not smooth at the origin, these radial cutoffs
are smooth there because their defining profile is a smooth function of the
squared norm. -/
theorem costaArticleInnerCutoff_contDiff (ρ : ℝ) :
    ContDiff ℝ ∞ (costaArticleInnerCutoff ρ) := by
  have hn : ContDiff ℝ ∞ (fun x : CostaAmbient => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  unfold costaArticleInnerCutoff costaArticleInnerCutoffProfile
  fun_prop

theorem costaArticleOuterCutoff_contDiff (R : ℝ) :
    ContDiff ℝ ∞ (costaArticleOuterCutoff R) := by
  have hn : ContDiff ℝ ∞ (fun x : CostaAmbient => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  unfold costaArticleOuterCutoff costaArticleOuterCutoffProfile
  fun_prop

theorem costaArticleInnerCutoff_radial (ρ : ℝ) :
    costaArticleInnerCutoff ρ = costaRadialCutoff (costaArticleInnerCutoffProfile ρ) := rfl

theorem costaArticleOuterCutoff_radial (R : ℝ) :
    costaArticleOuterCutoff R = costaRadialCutoff (costaArticleOuterCutoffProfile R) := rfl

theorem costaArticleInnerCutoff_nonneg (ρ : ℝ) (x : CostaAmbient) :
    0 ≤ costaArticleInnerCutoff ρ x := by
  have h := Real.smoothTransition.le_one
    ((‖x‖ ^ 2 - (2 * ρ) ^ 2) / ((3 * ρ) ^ 2 - (2 * ρ) ^ 2))
  dsimp [costaArticleInnerCutoff, costaArticleInnerCutoffProfile]
  linarith

theorem costaArticleInnerCutoff_le_one (ρ : ℝ) (x : CostaAmbient) :
    costaArticleInnerCutoff ρ x ≤ 1 := by
  have h := Real.smoothTransition.nonneg
    ((‖x‖ ^ 2 - (2 * ρ) ^ 2) / ((3 * ρ) ^ 2 - (2 * ρ) ^ 2))
  dsimp [costaArticleInnerCutoff, costaArticleInnerCutoffProfile]
  linarith

theorem costaArticleOuterCutoff_nonneg (R : ℝ) (x : CostaAmbient) :
    0 ≤ costaArticleOuterCutoff R x :=
  Real.smoothTransition.nonneg _

theorem costaArticleOuterCutoff_le_one (R : ℝ) (x : CostaAmbient) :
    costaArticleOuterCutoff R x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem costaArticleInnerCutoff_eq_one_of_norm_le
    (ρ : ℝ) (hρ : 0 < ρ) (x : CostaAmbient) (hx : ‖x‖ ≤ 2 * ρ) :
    costaArticleInnerCutoff ρ x = 1 := by
  have hsquare : ‖x‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
    nlinarith [norm_nonneg x]
  have hden : 0 < (3 * ρ) ^ 2 - (2 * ρ) ^ 2 := by nlinarith
  have harg : (‖x‖ ^ 2 - (2 * ρ) ^ 2) / ((3 * ρ) ^ 2 - (2 * ρ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsquare) hden.le
  rw [costaArticleInnerCutoff, costaArticleInnerCutoffProfile,
    Real.smoothTransition.zero_of_nonpos harg]
  ring

theorem costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm
    (ρ : ℝ) (hρ : 0 < ρ) (x : CostaAmbient) (hx : 3 * ρ ≤ ‖x‖) :
    costaArticleInnerCutoff ρ x = 0 := by
  have hsquare : (3 * ρ) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hden : 0 < (3 * ρ) ^ 2 - (2 * ρ) ^ 2 := by nlinarith
  have harg : 1 ≤ (‖x‖ ^ 2 - (2 * ρ) ^ 2) / ((3 * ρ) ^ 2 - (2 * ρ) ^ 2) := by
    rw [one_le_div₀ hden]
    nlinarith [hsquare]
  rw [costaArticleInnerCutoff, costaArticleInnerCutoffProfile,
    Real.smoothTransition.one_of_one_le harg]
  ring

theorem costaArticleOuterCutoff_eq_zero_of_norm_le
    (R : ℝ) (hR : 0 < R) (x : CostaAmbient) (hx : ‖x‖ ≤ R) :
    costaArticleOuterCutoff R x = 0 := by
  have hsquare : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  have hden : 0 < (2 * R) ^ 2 - R ^ 2 := by nlinarith
  have harg : (‖x‖ ^ 2 - R ^ 2) / ((2 * R) ^ 2 - R ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsquare) hden.le
  rw [costaArticleOuterCutoff, costaArticleOuterCutoffProfile,
    Real.smoothTransition.zero_of_nonpos harg]

theorem costaArticleOuterCutoff_eq_one_of_two_mul_le_norm
    (R : ℝ) (hR : 0 < R) (x : CostaAmbient) (hx : 2 * R ≤ ‖x‖) :
    costaArticleOuterCutoff R x = 1 := by
  have hsquare : (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hden : 0 < (2 * R) ^ 2 - R ^ 2 := by nlinarith
  have harg : 1 ≤ (‖x‖ ^ 2 - R ^ 2) / ((2 * R) ^ 2 - R ^ 2) := by
    rw [one_le_div₀ hden]
    nlinarith [hsquare]
  rw [costaArticleOuterCutoff, costaArticleOuterCutoffProfile,
    Real.smoothTransition.one_of_one_le harg]

theorem costaArticleRadialCutoffs_support_disjoint
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R) :
    Disjoint (Function.support (costaArticleInnerCutoff ρ))
      (Function.support (costaArticleOuterCutoff R)) := by
  rw [Set.disjoint_left]
  intro x hinner houter
  have hinner' : costaArticleInnerCutoff ρ x ≠ 0 := by
    simpa only [Function.mem_support] using hinner
  have houter' : costaArticleOuterCutoff R x ≠ 0 := by
    simpa only [Function.mem_support] using houter
  have hxinner : ‖x‖ < 3 * ρ := by
    by_contra hnot
    exact hinner' (costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm ρ hρ x
      (le_of_not_gt hnot))
  have hxouter : R < ‖x‖ := by
    by_contra hnot
    exact houter' (costaArticleOuterCutoff_eq_zero_of_norm_le R (by linarith [hgap, hρ]) x
      (le_of_not_gt hnot))
  linarith

/-- The actual three-term article formula with the constructed inner and end
cutoffs and the signed vertical end velocity. -/
def costaArticleCutoffField (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (varsigma : CostaAmbient → ℝ) (x : CostaAmbient) : CostaAmbient :=
  costaArticleCutoffBlend (costaArticleInnerCutoff ρ) (costaArticleOuterCutoff R)
    normalExtension (costaArticleEndVelocity varsigma) x


/-- The same convex-combination estimate needs a component bound only where
its coefficient is nonzero. This support-sensitive form is the one used to
combine the saddle estimate, a normal trace, and the estimate on the three
ends of the actual Costa surface. -/
theorem costaArticleCutoffField_inner_ge_half_of_active_component_bounds
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (varsigma : CostaAmbient → ℝ) (x n : CostaAmbient)
    (hmeridian : costaArticleInnerCutoff ρ x = 0 ∨
      (1 / 2 : ℝ) ≤ inner ℝ (costaSphericalMeridianField x) n)
    (hmiddle : 1 - costaArticleInnerCutoff ρ x - costaArticleOuterCutoff R x = 0 ∨
      (1 / 2 : ℝ) ≤ inner ℝ (normalExtension x) n)
    (hend : costaArticleOuterCutoff R x = 0 ∨
      (1 / 2 : ℝ) ≤ inner ℝ (costaArticleEndVelocity varsigma x) n) :
    (1 / 2 : ℝ) ≤ inner ℝ
      (costaArticleCutoffField ρ R normalExtension varsigma x) n := by
  let η := costaArticleInnerCutoff ρ x
  let ηInf := costaArticleOuterCutoff R x
  have hη0 : 0 ≤ η := costaArticleInnerCutoff_nonneg ρ x
  have hη1 : η ≤ 1 := costaArticleInnerCutoff_le_one ρ x
  have hηInf0 : 0 ≤ ηInf := costaArticleOuterCutoff_nonneg R x
  have hηInf1 : ηInf ≤ 1 := costaArticleOuterCutoff_le_one R x
  have hdisjoint := costaArticleRadialCutoffs_support_disjoint ρ R hρ hgap
  have hsum : η + ηInf ≤ 1 := by
    by_cases hηInf : ηInf = 0
    · rw [hηInf]
      linarith
    · have hη : η = 0 := by
        by_contra hη
        have hmem : x ∈ Function.support (costaArticleInnerCutoff ρ) := by
          simpa [Function.mem_support] using hη
        have hmemInf : x ∈ Function.support (costaArticleOuterCutoff R) := by
          simpa [Function.mem_support] using hηInf
        exact (Set.disjoint_left.mp hdisjoint) hmem hmemInf
      rw [hη]
      simpa using hηInf1
  have hmiddle0 : 0 ≤ 1 - η - ηInf := by linarith
  have hweights : η + (1 - η - ηInf) + ηInf = 1 := by ring
  have hpair : inner ℝ
      (costaArticleCutoffField ρ R normalExtension varsigma x) n =
      η * inner ℝ (costaSphericalMeridianField x) n +
        (1 - η - ηInf) * inner ℝ (normalExtension x) n +
        ηInf * inner ℝ (costaArticleEndVelocity varsigma x) n := by
    simp [costaArticleCutoffField, costaArticleCutoffBlend, η, ηInf,
      inner_add_left, inner_smul_left]
  have h₁ : 0 ≤ η * (inner ℝ (costaSphericalMeridianField x) n - 1 / 2) := by
    rcases hmeridian with hzero | hbound
    · simp [η, hzero]
    · exact mul_nonneg hη0 (sub_nonneg.mpr hbound)
  have h₂ : 0 ≤ (1 - η - ηInf) * (inner ℝ (normalExtension x) n - 1 / 2) := by
    rcases hmiddle with hzero | hbound
    · simp [η, ηInf, hzero]
    · exact mul_nonneg hmiddle0 (sub_nonneg.mpr hbound)
  have h₃ : 0 ≤ ηInf * (inner ℝ (costaArticleEndVelocity varsigma x) n - 1 / 2) := by
    rcases hend with hzero | hbound
    · simp [ηInf, hzero]
    · exact mul_nonneg hηInf0 (sub_nonneg.mpr hbound)
  have hweightHalf : (η + (1 - η - ηInf) + ηInf) * (1 / 2 : ℝ) = 1 / 2 := by
    rw [hweights]
    ring
  have hmargin :
      η * inner ℝ (costaSphericalMeridianField x) n +
        (1 - η - ηInf) * inner ℝ (normalExtension x) n +
        ηInf * inner ℝ (costaArticleEndVelocity varsigma x) n - 1 / 2 =
      η * (inner ℝ (costaSphericalMeridianField x) n - 1 / 2) +
        (1 - η - ηInf) * (inner ℝ (normalExtension x) n - 1 / 2) +
        ηInf * (inner ℝ (costaArticleEndVelocity varsigma x) n - 1 / 2) := by
    calc
      _ = η * inner ℝ (costaSphericalMeridianField x) n +
          (1 - η - ηInf) * inner ℝ (normalExtension x) n +
          ηInf * inner ℝ (costaArticleEndVelocity varsigma x) n -
            (η + (1 - η - ηInf) + ηInf) * (1 / 2 : ℝ) := by ring
      _ = _ := by rw [hweightHalf]; ring
  rw [hpair]
  have hmargin_nonneg : 0 ≤
      η * inner ℝ (costaSphericalMeridianField x) n +
        (1 - η - ηInf) * inner ℝ (normalExtension x) n +
        ηInf * inner ℝ (costaArticleEndVelocity varsigma x) n - 1 / 2 := by
    rw [hmargin]
    linarith
  linarith

/-- The actual article blend is smooth away from its meridian singularity
provided the normal extension is smooth on the punctured ambient space and
the end label is smooth. -/
theorem costaArticleCutoffField_contDiffOn
    (ρ R : ℝ) (normalExtension : CostaAmbient → CostaAmbient)
    (varsigma : CostaAmbient → ℝ)
    (hnormal : ContDiffOn ℝ ∞ normalExtension {x : CostaAmbient | x ≠ 0})
    (hvarsigma : ContDiff ℝ ∞ varsigma) :
    ContDiffOn ℝ ∞ (costaArticleCutoffField ρ R normalExtension varsigma)
      {x : CostaAmbient | x ≠ 0} := by
  let S : Set CostaAmbient := {x : CostaAmbient | x ≠ 0}
  have hη : ContDiffOn ℝ ∞ (costaArticleInnerCutoff ρ) S :=
    (costaArticleInnerCutoff_contDiff ρ).contDiffOn
  have hηInf : ContDiffOn ℝ ∞ (costaArticleOuterCutoff R) S :=
    (costaArticleOuterCutoff_contDiff R).contDiffOn
  have hmeridian : ContDiffOn ℝ ∞ costaSphericalMeridianField S := by
    simpa [S] using costaSphericalMeridianField_contDiffOn
  have hend : ContDiff ℝ ∞ (costaArticleEndVelocity varsigma) := by
    unfold costaArticleEndVelocity
    exact hvarsigma.smul contDiff_const
  change ContDiffOn ℝ ∞ (costaArticleCutoffBlend
    (costaArticleInnerCutoff ρ) (costaArticleOuterCutoff R)
    normalExtension (costaArticleEndVelocity varsigma)) S
  change ContDiffOn ℝ ∞
    (fun x ↦ costaArticleInnerCutoff ρ x • costaSphericalMeridianField x +
      (1 - costaArticleInnerCutoff ρ x - costaArticleOuterCutoff R x) •
        normalExtension x + costaArticleOuterCutoff R x •
          costaArticleEndVelocity varsigma x) S
  exact ((hη.smul hmeridian).add
      (((contDiffOn_const.sub hη).sub hηInf).smul hnormal)).add
    (hηInf.smul hend.contDiffOn)

/-- Inside the inner plateau, the constructed article field is exactly the
spherical meridian field. -/
theorem costaArticleCutoffField_eq_meridian
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (varsigma : CostaAmbient → ℝ) (x : CostaAmbient)
    (hx : ‖x‖ ≤ 2 * ρ) :
    costaArticleCutoffField ρ R normalExtension varsigma x =
      costaSphericalMeridianField x := by
  have hR : 0 < R := by linarith
  have hxR : ‖x‖ ≤ R := by linarith
  simp [costaArticleCutoffField, costaArticleCutoffBlend,
    costaArticleInnerCutoff_eq_one_of_norm_le ρ hρ x hx,
    costaArticleOuterCutoff_eq_zero_of_norm_le R hR x hxR,
    costaArticleEndVelocity]


/-- Beyond the end plateau, the constructed article field is exactly the
signed vertical velocity. -/
theorem costaArticleCutoffField_eq_endVelocity
    (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (varsigma : CostaAmbient → ℝ) (x : CostaAmbient)
    (hx : 2 * R ≤ ‖x‖) :
    costaArticleCutoffField ρ R normalExtension varsigma x =
      costaArticleEndVelocity varsigma x := by
  have hinner : 3 * ρ ≤ ‖x‖ := by nlinarith
  simp [costaArticleCutoffField, costaArticleCutoffBlend,
    costaArticleInnerCutoff_eq_zero_of_three_mul_le_norm ρ hρ x hinner,
    costaArticleOuterCutoff_eq_one_of_two_mul_le_norm R hR x hx]

/-- For the constructed radial cutoffs, covariance of the article formula
reduces only to covariance of the normal extension and invariance of the end
label. -/
theorem costaArticleCutoffField_equivariant
    (e : costaArticleSymmetryGroup) (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (varsigma : CostaAmbient → ℝ)
    (hvarsigma : ∀ x, varsigma (e.val x) = varsigma x)
    (hnormal : ∀ x, normalExtension (e.val x) =
      costaArticleCharacter e • e.val (normalExtension x))
    (x : CostaAmbient) :
    costaArticleCutoffField ρ R normalExtension varsigma (e.val x) =
      costaArticleCharacter e • e.val (costaArticleCutoffField ρ R normalExtension varsigma x) := by
  change costaArticleCutoffBlend (costaArticleInnerCutoff ρ)
      (costaArticleOuterCutoff R) normalExtension
      (costaArticleEndVelocity varsigma) (e.val x) =
    costaArticleCharacter e • e.val
      (costaArticleCutoffBlend (costaArticleInnerCutoff ρ)
        (costaArticleOuterCutoff R) normalExtension (costaArticleEndVelocity varsigma) x)
  rw [costaArticleInnerCutoff_radial, costaArticleOuterCutoff_radial]
  exact costaArticleRadialCutoffBlend_equivariant e
    (costaArticleInnerCutoffProfile ρ) (costaArticleOuterCutoffProfile R)
    normalExtension varsigma hvarsigma hnormal x

end SteklovLean.Costa
