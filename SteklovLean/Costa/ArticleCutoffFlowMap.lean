module

public import SteklovLean.Costa.ArticleCutoffGlobalFlow

@[expose] public section

/-! The global trajectory theorem for the smooth regularization can be
canonicalized into an actual flow map. -/
noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff Topology
open Set

/-- A chosen all-time trajectory of the smooth regularization, with the
initial point and parameters kept explicit. -/
def costaArticleCutoffRegularizedFlow (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (t : ℝ) : CostaAmbient :=
  (Classical.choose
    (costaArticleCutoffFieldRegularization_exists_global_solution
      ρ R hρ hgap normalExtension hF x)) t

theorem costaArticleCutoffRegularizedFlow_zero (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x : CostaAmbient) :
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x 0 = x := by
  exact (Classical.choose_spec
    (costaArticleCutoffFieldRegularization_exists_global_solution
      ρ R hρ hgap normalExtension hF x)).1

theorem costaArticleCutoffRegularizedFlow_hasDerivAt (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (t : ℝ) :
    HasDerivAt
      (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x)
      (costaArticleCutoffFieldRegularization ρ R normalExtension
        (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x t)) t := by
  exact (Classical.choose_spec
    (costaArticleCutoffFieldRegularization_exists_global_solution
      ρ R hρ hgap normalExtension hF x)).2 t

/-- The smooth regularization retains the article's symmetry when the normal
extension is equivariant. The constant field used at the saddle transforms by
the same character as the vertical end direction. -/
theorem costaArticleCutoffFieldRegularization_equivariant
    (e : costaArticleSymmetryGroup) (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hnormal : ∀ x, normalExtension (e.val x) =
      costaArticleCharacter e • e.val (normalExtension x))
    (x : CostaAmbient) :
    costaArticleCutoffFieldRegularization ρ R normalExtension (e.val x) =
      costaArticleCharacter e • e.val
        (costaArticleCutoffFieldRegularization ρ R normalExtension x) := by
  let χ := costaArticleCharacter e
  let c := costaArticleInnerCutoff (2 * ρ / 3)
  have hc : c (e.val x) = c x := by
    dsimp [c]
    rw [costaArticleInnerCutoff_radial,
      costaRadialCutoff_invariant e (costaArticleInnerCutoffProfile (2 * ρ / 3))]
  have hfield := costaArticleCutoffField_endLabel_equivariant
    e ρ R normalExtension hnormal x
  have hvertical := costaArticleSymmetryGroup_verticalUnit e
  change (1 - c (e.val x)) •
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel (e.val x) +
        c (e.val x) • costaVerticalUnitDirection =
    χ • e.val ((1 - c x) •
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel x +
        c x • costaVerticalUnitDirection)
  rw [hc, hfield, map_add, e.val.map_smul, e.val.map_smul, hvertical]
  have hχmul : χ * χ = 1 := by
    dsimp [χ]
    nlinarith [costaArticleCharacter_sq e]
  simp only [smul_add, smul_smul]
  rw [show (1 - c x) * χ = χ * (1 - c x) by ring]
  rw [show χ * (c x * χ) = c x by
    calc
      χ * (c x * χ) = c x * (χ * χ) := by ring
      _ = c x := by rw [hχmul]; ring]

/-- The regularized trajectories compose in time. ODE uniqueness applies
because this smooth field is globally Lipschitz on the whole ambient space. -/
theorem costaArticleCutoffRegularizedFlow_add (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (s t : ℝ) :
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF
        (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x s) t =
      costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x (s + t) := by
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  obtain ⟨K, hK⟩ := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  have hLip : ∀ u : ℝ, LipschitzOnWith K (fun y : CostaAmbient ↦ G y)
      (Set.univ : Set CostaAmbient) := by
    intro u
    simpa [G] using hK.lipschitzOnWith (s := Set.univ)
  let f : ℝ → CostaAmbient := fun u ↦
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF
      (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x s) u
  let g : ℝ → CostaAmbient := fun u ↦
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x (s + u)
  have hf (u : ℝ) : HasDerivAt f (G (f u)) u ∧ f u ∈ Set.univ := by
    have hderiv := costaArticleCutoffRegularizedFlow_hasDerivAt ρ R hρ hgap
      normalExtension hF
      (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x s) u
    exact ⟨by simpa [f, G] using hderiv, Set.mem_univ _⟩
  have hg (u : ℝ) : HasDerivAt g (G (g u)) u ∧ g u ∈ Set.univ := by
    have hshift :=
      (costaArticleCutoffRegularizedFlow_hasDerivAt ρ R hρ hgap normalExtension hF
        x (s + u)).comp_const_add s u
    exact ⟨by simpa [g, G, add_assoc] using hshift, Set.mem_univ _⟩
  have hstart : f 0 = g 0 := by
    dsimp [f, g]
    rw [costaArticleCutoffRegularizedFlow_zero ρ R hρ hgap normalExtension hF,
      show s + 0 = s by ring]
  have heq := ODE_solution_unique_univ (K := K)
    (v := fun _ : ℝ ↦ fun y : CostaAmbient ↦ G y)
    (s := fun _ : ℝ ↦ (Set.univ : Set CostaAmbient))
    (f := f) (g := g) (t₀ := 0) hLip hf hg hstart
  have h := congrFun heq t
  simpa [f, g] using h

/-- The canonical regularized flow retains the article symmetry, with time
reversed exactly when the vertical character is negative. -/
theorem costaArticleCutoffRegularizedFlow_equivariant
    (e : costaArticleSymmetryGroup) (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hnormal : ∀ x, normalExtension (e.val x) =
      costaArticleCharacter e • e.val (normalExtension x))
    (x : CostaAmbient) (t : ℝ) :
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF (e.val x) t =
      e.val (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x
        (costaArticleCharacter e * t)) := by
  let χ := costaArticleCharacter e
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  obtain ⟨K, hK⟩ := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  have hLip : ∀ u : ℝ, LipschitzOnWith K (fun y : CostaAmbient ↦ G y)
      (Set.univ : Set CostaAmbient) := by
    intro u
    simpa [G] using hK.lipschitzOnWith (s := Set.univ)
  let f : ℝ → CostaAmbient := fun u ↦
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF (e.val x) u
  let g : ℝ → CostaAmbient := fun u ↦
    e.val (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x (χ * u))
  have hf (u : ℝ) : HasDerivAt f (G (f u)) u ∧ f u ∈ Set.univ := by
    have hderiv := costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF (e.val x) u
    exact ⟨by simpa [f, G] using hderiv, Set.mem_univ _⟩
  have hg (u : ℝ) : HasDerivAt g (G (g u)) u ∧ g u ∈ Set.univ := by
    have htime : HasDerivAt (fun v : ℝ ↦ χ * v) χ u := by
      simpa [mul_comm] using (hasDerivAt_id u).const_mul χ
    have hpath := costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF x (χ * u)
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) u hpath htime
    have hlin := e.val.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hcomp
    have hcov := costaArticleCutoffFieldRegularization_equivariant
      e ρ R normalExtension hnormal
      (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x (χ * u))
    have hderiv : HasDerivAt g (G (g u)) u := by
      change HasDerivAt g
        (costaArticleCutoffFieldRegularization ρ R normalExtension
          (e.val (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x
            (χ * u)))) u
      rw [hcov]
      simpa [g, G, Function.comp_def, map_smul] using hlin
    exact ⟨hderiv, Set.mem_univ _⟩
  have hstart : f 0 = g 0 := by
    simp [f, g, costaArticleCutoffRegularizedFlow_zero, χ]
  have heq := ODE_solution_unique_univ (K := K)
    (v := fun _ : ℝ ↦ fun y : CostaAmbient ↦ G y)
    (s := fun _ : ℝ ↦ (Set.univ : Set CostaAmbient))
    (f := f) (g := g) (t₀ := 0) hLip hf hg hstart
  simpa [f, g, χ] using congrFun heq t

/-- A regularized trajectory started strictly outside the inner sphere remains
strictly outside for every positive or negative time. -/
theorem costaArticleCutoffRegularizedFlow_stays_outside_inner_sphere
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x : CostaAmbient)
    (houter : 2 * ρ < ‖x‖) (t : ℝ) :
    2 * ρ < ‖costaArticleCutoffRegularizedFlow ρ R hρ hgap
      normalExtension hF x t‖ := by
  let γ := costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x
  have hγ₀ : γ 0 = x := by
    exact costaArticleCutoffRegularizedFlow_zero ρ R hρ hgap normalExtension hF x
  have hγ : ∀ u : ℝ, HasDerivAt γ
      (costaArticleCutoffFieldRegularization ρ R normalExtension (γ u)) u := by
    intro u
    exact costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF x u
  have hnever := costaArticleCutoffFieldRegularization_solution_never_touches_inner_sphere
    ρ R hρ hgap normalExtension hF γ x hγ₀ hγ houter
  have hcurve : Continuous γ :=
    continuous_iff_continuousAt.mpr (fun u ↦ (hγ u).continuousAt)
  let f : ℝ → ℝ := fun u ↦ ‖γ u‖
  have hf : Continuous f := continuous_norm.comp hcurve
  have hstart : 2 * ρ < f 0 := by
    dsimp [f]
    rw [hγ₀]
    exact houter
  by_contra hnot
  have hle : ‖γ t‖ ≤ 2 * ρ := le_of_not_gt hnot
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact (hnever t heq).elim
  · by_cases ht : 0 ≤ t
    · have hbetween : 2 * ρ ∈ Icc (f t) (f 0) :=
        ⟨by simpa [f] using hlt.le, hstart.le⟩
      obtain ⟨u, hu, hroot⟩ := intermediate_value_Icc' ht hf.continuousOn hbetween
      exact (hnever u (by simpa [f] using hroot)).elim
    · have ht0 : t ≤ 0 := le_of_not_ge ht
      have hbetween : 2 * ρ ∈ Icc (f t) (f 0) :=
        ⟨by simpa [f] using hlt.le, hstart.le⟩
      obtain ⟨u, hu, hroot⟩ := intermediate_value_Icc ht0 hf.continuousOn hbetween
      exact (hnever u (by simpa [f] using hroot)).elim

/-- The actual article cutoff flow on the punctured ambient space. The inner
branch is the exact sphere-preserving meridian flow; the outer branch is the
canonical smooth regularized flow, which never enters the regularized region. -/
def costaArticleCutoffFlow (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (_hx : x ≠ 0) (t : ℝ) : CostaAmbient :=
  if hinner : ‖x‖ ≤ 2 * ρ then costaSphericalMeridianPath x t
  else costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x t

theorem costaArticleCutoffFlow_zero (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (hx : x ≠ 0) :
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx 0 = x := by
  by_cases hinner : ‖x‖ ≤ 2 * ρ
  · simp [costaArticleCutoffFlow, hinner,
      costaSphericalMeridianPath_zero x hx]
  · simp [costaArticleCutoffFlow, hinner,
      costaArticleCutoffRegularizedFlow_zero ρ R hρ hgap normalExtension hF x]

theorem costaArticleCutoffFlow_hasDerivAt (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx)
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx t)) t := by
  by_cases hinner : ‖x‖ ≤ 2 * ρ
  · have hglobal := costaArticleCutoffField_meridianPath_isGlobalSolution
      ρ R hρ hgap normalExtension x hx hinner
    have hflow : costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx =
        costaSphericalMeridianPath x := by
      funext u
      simp [costaArticleCutoffFlow, hinner]
    simpa [hflow] using hglobal.2 t
  · have houter : 2 * ρ < ‖x‖ := lt_of_not_ge hinner
    have hstay := costaArticleCutoffRegularizedFlow_stays_outside_inner_sphere
      ρ R hρ hgap normalExtension hF x houter t
    have hfield := costaArticleCutoffFieldRegularization_eq_cutoffField
      ρ R hρ normalExtension
      (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x t)
      hstay.le
    have hderiv := costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF x t
    rw [hfield] at hderiv
    have hflow : costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx =
        costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x := by
      funext u
      simp [costaArticleCutoffFlow, hinner]
    simpa [hflow] using hderiv


theorem costaArticleCutoffFlow_ne_zero (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (hx : x ≠ 0) (t : ℝ) :
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx t ≠ 0 := by
  by_cases hinner : ‖x‖ ≤ 2 * ρ
  · have hnormsq := costaSphericalMeridianPath_norm_sq x t hx
    have hnorm : ‖costaSphericalMeridianPath x t‖ = ‖x‖ := by
      nlinarith [hnormsq, norm_nonneg (costaSphericalMeridianPath x t),
        norm_nonneg x]
    have hpathne : costaSphericalMeridianPath x t ≠ 0 := by
      intro hzero
      have hnormzero : ‖costaSphericalMeridianPath x t‖ = 0 := norm_eq_zero.mpr hzero
      rw [hnorm] at hnormzero
      exact hx (norm_eq_zero.mp hnormzero)
    simpa [costaArticleCutoffFlow, hinner] using hpathne
  · have houter : 2 * ρ < ‖x‖ := lt_of_not_ge hinner
    have hstay := costaArticleCutoffRegularizedFlow_stays_outside_inner_sphere
      ρ R hρ hgap normalExtension hF x houter t
    have hnormpos : 0 < ‖costaArticleCutoffRegularizedFlow ρ R hρ hgap
        normalExtension hF x t‖ := by linarith
    have hflowne := norm_pos_iff.mp hnormpos
    simpa [costaArticleCutoffFlow, hinner] using hflowne

/-- The actual cutoff flow obeys the group law at every nonzero starting
point, including trajectories that cross the interface between its exact
meridian and regularized descriptions. -/
theorem costaArticleCutoffFlow_add (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (x : CostaAmbient) (hx : x ≠ 0) (s t : ℝ) :
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF
        (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx s)
        (costaArticleCutoffFlow_ne_zero ρ R hρ hgap normalExtension hF x hx s) t =
      costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx (s + t) := by
  by_cases hinner : ‖x‖ ≤ 2 * ρ
  · have hnormsq := costaSphericalMeridianPath_norm_sq x s hx
    have hnorm : ‖costaSphericalMeridianPath x s‖ = ‖x‖ := by
      nlinarith [hnormsq, norm_nonneg (costaSphericalMeridianPath x s), norm_nonneg x]
    have hnext : ‖costaSphericalMeridianPath x s‖ ≤ 2 * ρ := by
      rw [hnorm]
      exact hinner
    have hadd := costaSphericalMeridianPath_add x hx s t
    simpa [costaArticleCutoffFlow, hinner, hnext] using hadd
  · have houter : 2 * ρ < ‖x‖ := lt_of_not_ge hinner
    have hstay := costaArticleCutoffRegularizedFlow_stays_outside_inner_sphere
      ρ R hρ hgap normalExtension hF x houter s
    have hnext : ¬ ‖costaArticleCutoffRegularizedFlow ρ R hρ hgap
        normalExtension hF x s‖ ≤ 2 * ρ := not_le_of_gt hstay
    have hadd := costaArticleCutoffRegularizedFlow_add
      ρ R hρ hgap normalExtension hF x s t
    simpa [costaArticleCutoffFlow, hinner, hnext] using hadd

/-- The actual punctured-space article flow is equivariant under the Costa
symmetry group, with the prescribed character acting on time. -/
theorem costaArticleCutoffFlow_equivariant
    (e : costaArticleSymmetryGroup) (ρ R : ℝ)
    (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hnormal : ∀ x, normalExtension (e.val x) =
      costaArticleCharacter e • e.val (normalExtension x))
    (x : CostaAmbient) (hx : x ≠ 0) (t : ℝ) :
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF (e.val x)
        (by
          intro hzero
          apply hx
          have hnorm : ‖x‖ = 0 := by
            rw [← e.val.norm_map x, hzero]
            simp
          exact norm_eq_zero.mp hnorm) t =
      e.val (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx
        (costaArticleCharacter e * t)) := by
  let χ := costaArticleCharacter e
  have hxE : e.val x ≠ 0 := by
    intro hzero
    apply hx
    have hnorm : ‖x‖ = 0 := by
      rw [← e.val.norm_map x, hzero]
      simp
    exact norm_eq_zero.mp hnorm
  have hnormE : ‖e.val x‖ = ‖x‖ := e.val.norm_map x
  by_cases hinner : ‖x‖ ≤ 2 * ρ
  · have hinnerE : ‖e.val x‖ ≤ 2 * ρ := by rw [hnormE]; exact hinner
    have hmeridian := costaSphericalMeridianPath_equivariant e x hx t
    simpa [costaArticleCutoffFlow, hinner, hinnerE, χ] using hmeridian
  · have houterE : ¬ ‖e.val x‖ ≤ 2 * ρ := by
      intro hle
      apply hinner
      rwa [hnormE] at hle
    have hregularized := costaArticleCutoffRegularizedFlow_equivariant
      e ρ R hρ hgap normalExtension hF hnormal x t
    simpa [costaArticleCutoffFlow, hinner, houterE, χ] using hregularized


end SteklovLean.Costa
