module

public import SteklovLean.Costa.ArticleCutoffFlowHomeomorph
public import SteklovLean.Costa.ArticleEndAmbientFlow

@[expose] public section

/-! Identify the canonical article flow with the scalar vertical flow on the
outer horizontal plateau containing the actual Costa ends. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff

@[simp] theorem costaArticleAmbientHorizontalPosition_endGraphPoint
    (f : CostaEndPlane → ℝ) (x : CostaEndPlane) :
    costaArticleAmbientHorizontalPosition (costaEndGraphPoint f x) =
      costaEndPlaneCoordinate x := by
  apply Complex.ext <;>
    simp [costaArticleAmbientHorizontalPosition, costaEndGraphPoint,
      costaEndPlaneCoordinate]

/-- Above the article's outer horizontal threshold, the globally selected
regularized trajectory is exactly the vertical lift of the scalar end-speed
ODE. The horizontal coordinate stays fixed, so the trajectory remains in the
outer plateau for all real times. -/
theorem costaArticleCutoffRegularizedFlow_eq_endSpeedLift_of_outer_horizontal
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (p : CostaAmbient)
    (houter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition p‖) :
    ∃ z : ℝ → ℝ, z 0 = p 2 ∧
      (∀ t : ℝ, HasDerivAt z (costaArticleEndSpeed (z t)) t) ∧
      ∀ t : ℝ,
        costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF p t =
          costaArticleEndSpeedLift p (z t) := by
  obtain ⟨z, hz0, hz⟩ := costaArticleEndSpeed_exists_global_solution (p 2)
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  let φ : ℝ → CostaAmbient :=
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF p
  let Γ : ℝ → CostaAmbient := fun t ↦ costaArticleEndSpeedLift p (z t)
  have hR : 0 < R := by linarith
  have hK := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  obtain ⟨K, hKG⟩ := hK
  have hLip (s : ℝ) : LipschitzOnWith K (fun y : CostaAmbient ↦ G y)
      (Set.univ : Set CostaAmbient) := by
    simpa [G] using hKG.lipschitzOnWith (s := Set.univ)
  have hφ (t : ℝ) : HasDerivAt φ (G (φ t)) t := by
    exact costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF p t
  have hΓ (t : ℝ) : HasDerivAt Γ (G (Γ t)) t := by
    have hderiv := costaArticleEndSpeedLift_hasDerivAt p (hz t)
    have hhorizontal : costaArticleAmbientHorizontalPosition (Γ t) =
        costaArticleAmbientHorizontalPosition p := by
      exact costaArticleEndSpeedLift_horizontalPosition p (z t)
    have hnorm : 2 * R ≤ ‖Γ t‖ := by
      have hle := costaArticleAmbientHorizontalPosition_norm_le (Γ t)
      rw [hhorizontal] at hle
      exact houter.trans hle
    have hregularization := costaArticleCutoffFieldRegularization_eq_cutoffField
      ρ R hρ normalExtension (Γ t) (by nlinarith [hgap, hρ, hnorm])
    have hcutoff := costaArticleCutoffField_eq_endVelocity
      ρ R hρ hR hgap normalExtension costaArticleEndLabel (Γ t) hnorm
    have hG : G (Γ t) = costaArticleEndSpeed (z t) • costaVerticalUnitDirection := by
      calc
        G (Γ t) = costaArticleCutoffField ρ R normalExtension
            costaArticleEndLabel (Γ t) := hregularization
        _ = costaArticleEndVelocity costaArticleEndLabel (Γ t) := hcutoff
        _ = costaArticleEndSpeed (z t) • costaVerticalUnitDirection := by
          change costaArticleEndLabel (Γ t) • costaVerticalUnitDirection = _
          rw [← costaArticleEndSpeed_eq_label (Γ t)]
          simp [Γ, costaArticleEndSpeedLift_apply_two]
    rw [hG]
    simpa [Γ] using hderiv
  have hstart : φ 0 = Γ 0 := by
    simp [φ, Γ, hz0, costaArticleCutoffRegularizedFlow_zero,
      costaArticleEndSpeedLift]
  have heq := ODE_solution_unique_univ (K := K)
    (v := fun _ : ℝ ↦ fun y : CostaAmbient ↦ G y)
    (s := fun _ : ℝ ↦ (Set.univ : Set CostaAmbient))
    (f := φ) (g := Γ) (t₀ := 0) hLip
    (fun t ↦ ⟨hφ t, Set.mem_univ _⟩)
    (fun t ↦ ⟨hΓ t, Set.mem_univ _⟩) hstart
  refine ⟨z, hz0, hz, ?_⟩
  intro t
  exact congrFun heq t

/-- On the same outer horizontal plateau, the article's actual piecewise
flow agrees for all times with the scalar vertical end flow. -/
theorem costaArticleCutoffFlow_eq_endSpeedLift_of_outer_horizontal
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (p : CostaAmbient)
    (hp : p ≠ 0)
    (houter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition p‖) :
    ∃ z : ℝ → ℝ, z 0 = p 2 ∧
      (∀ t : ℝ, HasDerivAt z (costaArticleEndSpeed (z t)) t) ∧
      ∀ t : ℝ,
        costaArticleCutoffFlow ρ R hρ hgap normalExtension hF p hp t =
          costaArticleEndSpeedLift p (z t) := by
  obtain ⟨z, hz0, hz, hflow⟩ :=
    costaArticleCutoffRegularizedFlow_eq_endSpeedLift_of_outer_horizontal
      ρ R hρ hgap normalExtension hF p houter
  have hR : 0 < R := by linarith
  have hnorm : 2 * R ≤ ‖p‖ :=
    houter.trans (costaArticleAmbientHorizontalPosition_norm_le p)
  have hlarge : 2 * ρ < 2 * R := by nlinarith [hgap, hρ]
  have houterFlow : ¬ ‖p‖ ≤ 2 * ρ := by
    intro h
    exact (not_le_of_gt hlarge) (hnorm.trans h)
  refine ⟨z, hz0, hz, ?_⟩
  intro t
  rw [show costaArticleCutoffFlow ρ R hρ hgap normalExtension hF p hp t =
      costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF p t by
        simp [costaArticleCutoffFlow, houterFlow]]
  exact hflow t

/-- On the planar height plateau, the canonical cutoff flow is the exact
vertical translation of the initial point. -/
theorem costaArticleCutoffFlow_eq_verticalPath_of_small_height
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (p : CostaAmbient)
    (hp : p ≠ 0)
    (houter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition p‖)
    (hheight : |p 2| < 1 / 2) {t : ℝ} (ht : |t| < 1 / 3) :
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF p hp t =
      costaArticleVerticalPath p (-1) t := by
  obtain ⟨z, hz₀, hz, hflow⟩ :=
    costaArticleCutoffFlow_eq_endSpeedLift_of_outer_horizontal
      ρ R hρ hgap normalExtension hF p hp houter
  have hlinear := costaArticleEndSpeed_solution_eq_sub_of_abs_lt_half
    hheight hz₀ hz ht
  rw [hflow t, hlinear]
  ext j
  fin_cases j <;>
    simp [costaArticleEndSpeedLift, costaArticleVerticalPath,
      costaVerticalUnitDirection, costaAmbientCoordinates]

/-- On either catenoidal height plateau, the canonical cutoff flow is the
exact vertical translation of the initial point. -/
theorem costaArticleCutoffFlow_eq_verticalPath_of_two_le_abs_height
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (p : CostaAmbient)
    (hp : p ≠ 0)
    (houter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition p‖)
    (hheight : 2 ≤ |p 2|) {t : ℝ} (ht : |t| < 1 / 3) :
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF p hp t =
      costaArticleVerticalPath p 1 t := by
  obtain ⟨z, hz₀, hz, hflow⟩ :=
    costaArticleCutoffFlow_eq_endSpeedLift_of_outer_horizontal
      ρ R hρ hgap normalExtension hF p hp houter
  have hlinear := costaArticleEndSpeed_solution_eq_add_of_two_le_abs
    hheight hz₀ hz ht
  rw [hflow t, hlinear]
  ext j
  fin_cases j <;>
    simp [costaArticleEndSpeedLift, costaArticleVerticalPath,
      costaVerticalUnitDirection, costaAmbientCoordinates]

/-- Uniqueness for the globally regularized field identifies its canonical
flow with any explicit cutoff-field path on the article's closed time window. -/
theorem costaArticleCutoffFlow_eq_verticalPath_of_field_path
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (p : CostaAmbient)
    (hp : p ≠ 0) (houter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition p‖)
    (s : ℝ)
    (hpath : ∀ r : ℝ, |r| ≤ 1 / 4 →
      HasDerivAt (costaArticleVerticalPath p s) (s • costaVerticalUnitDirection) r ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath p s r) = s • costaVerticalUnitDirection)
    {t : ℝ} (ht : |t| ≤ 1 / 4) :
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF p hp t =
      costaArticleVerticalPath p s t := by
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  let φ : ℝ → CostaAmbient :=
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF p
  let γ : ℝ → CostaAmbient := costaArticleVerticalPath p s
  obtain ⟨K, hKG⟩ := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  have hLip (r : ℝ) (_ : r ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
      LipschitzOnWith K (fun y : CostaAmbient => G y) Set.univ := by
    simpa [G] using hKG.lipschitzOnWith (s := Set.univ)
  have hφ (r : ℝ) : HasDerivAt φ (G (φ r)) r := by
    exact costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF p r
  have hγ (r : ℝ) (hr : r ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
      HasDerivAt γ (G (γ r)) r ∧ γ r ∈ Set.univ := by
    have hrabs : |r| ≤ 1 / 4 := by
      rw [abs_le]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨hderiv, hfield⟩ := hpath r hrabs
    have hnorm : 2 * R ≤ ‖γ r‖ := by
      have hh := costaArticleAmbientHorizontalPosition_norm_le (γ r)
      have hhorizontal : costaArticleAmbientHorizontalPosition (γ r) =
          costaArticleAmbientHorizontalPosition p := by
        simp [γ, costaArticleAmbientHorizontalPosition, costaArticleVerticalPath,
          costaVerticalUnitDirection, costaAmbientCoordinates]
      rw [hhorizontal] at hh
      exact houter.trans hh
    have hregularization := costaArticleCutoffFieldRegularization_eq_cutoffField
      ρ R hρ normalExtension (γ r) (by nlinarith [hgap, hρ, hnorm])
    have hG : G (γ r) = s • costaVerticalUnitDirection := by
      calc
        G (γ r) = costaArticleCutoffField ρ R normalExtension
            costaArticleEndLabel (γ r) := hregularization
        _ = s • costaVerticalUnitDirection := hfield
    rw [hG]
    exact ⟨hderiv, Set.mem_univ _⟩
  have hstart : φ 0 = γ 0 := by
    simp [φ, γ, costaArticleCutoffRegularizedFlow_zero,
      costaArticleVerticalPath]
  have hφcont : ContinuousOn φ (Icc (-(1 / 4 : ℝ)) (1 / 4)) :=
    HasDerivAt.continuousOn fun r _ => hφ r
  have hγcont : ContinuousOn γ (Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
    exact HasDerivAt.continuousOn fun r _ =>
      hasDerivAt_costaArticleVerticalPath p s r
  have hunique := ODE_solution_unique_of_mem_Icc
    (a := -(1 / 4 : ℝ)) (b := 1 / 4) (t₀ := 0)
    (v := fun _ : ℝ => fun y : CostaAmbient => G y)
    (s := fun _ : ℝ => Set.univ) (f := φ) (g := γ) hLip
    (by constructor <;> norm_num) hφcont
    (fun r hr => hφ r) (fun _ _ => Set.mem_univ _)
    hγcont (fun r hr => (hγ r hr).1)
    (fun r hr => (hγ r hr).2) hstart
  have htIcc : t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := by
    rw [abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnorm : 2 * R ≤ ‖p‖ :=
    houter.trans (costaArticleAmbientHorizontalPosition_norm_le p)
  have hlarge : 2 * ρ < 2 * R := by nlinarith [hgap, hρ]
  have houterFlow : ¬ ‖p‖ ≤ 2 * ρ := by
    intro h
    exact (not_le_of_gt hlarge) (hnorm.trans h)
  rw [show costaArticleCutoffFlow ρ R hρ hgap normalExtension hF p hp t =
      costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF p t by
        simp [costaArticleCutoffFlow, houterFlow]]
  exact hunique htIcc

/-- On a common tail of all three actual Costa ends, the canonical cutoff
flow is exactly the article's three vertical graph translations, and each
translated graph retains the full regular-end data. -/
theorem exists_costaArticleCutoffFlow_regular_end_translations
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∃ T : ℝ, 0 < T ∧ ∀ u : ℂ, T ≤ ‖u‖ → ∀ t : ℝ, |t| ≤ 1 / 4 →
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
        (costaEuclideanCover (costaPlanarGraphParameter u))
        = costaEndGraphPoint (fun x => costaPlanarEndHeight x - t)
          (costaEndPlaneCoordinate.symm u) ∧
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u))
        = costaEndGraphPoint (fun x => costaLowerEndHeight x + t)
          (costaEndPlaneCoordinate.symm u) ∧
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
        (costaEuclideanCover (costaUpperGraphParameter u))
        = costaEndGraphPoint (fun x => costaUpperEndHeight x + t)
          (costaEndPlaneCoordinate.symm u) ∧
      IsMazetMendesRegularEndGraph (fun x => costaPlanarEndHeight x - t) 0 (-t) ∧
      IsMazetMendesRegularEndGraph
        (fun x => costaLowerEndHeight x + t)
        (-costaCatenoidLogCoefficient) (costaHalfRadialConstant + t) ∧
      IsMazetMendesRegularEndGraph
        (fun x => costaUpperEndHeight x + t)
        costaCatenoidLogCoefficient (-costaHalfRadialConstant + t) := by
  obtain ⟨T₀, hT₀, htranslations⟩ :=
    exists_costaArticleCutoffField_regular_end_translations ρ R hρ hgap
      normalExtension
  have hR : 0 < R := by linarith [hρ, hgap]
  let T := max T₀ (2 * R)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro u hu t ht
  have hu₀ : T₀ ≤ ‖u‖ := (le_max_left _ _).trans (by simpa [T] using hu)
  have huR : 2 * R ≤ ‖u‖ := (le_max_right _ _).trans (by simpa [T] using hu)
  have hdata₀ := htranslations u hu₀ 0 (by norm_num)
  obtain ⟨_, _, hPlanarStart, _, _, hLowerStart, _, _, hUpperStart,
    _, _, _⟩ := hdata₀
  have hPlanarStart' : costaEuclideanCover (costaPlanarGraphParameter u) =
      costaEndGraphPoint costaPlanarEndHeight (costaEndPlaneCoordinate.symm u) := by
    simpa [costaArticleVerticalPath] using hPlanarStart
  have hLowerStart' : costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) =
      costaEndGraphPoint costaLowerEndHeight (costaEndPlaneCoordinate.symm u) := by
    simpa [costaArticleVerticalPath] using hLowerStart
  have hUpperStart' : costaEuclideanCover (costaUpperGraphParameter u) =
      costaEndGraphPoint costaUpperEndHeight (costaEndPlaneCoordinate.symm u) := by
    simpa [costaArticleVerticalPath] using hUpperStart
  have hPlanarHoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaPlanarGraphParameter u)) = u := by
    rw [hPlanarStart']
    simp
  have hLowerHoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) = u := by
    rw [hLowerStart']
    simp
  have hUpperHoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaUpperGraphParameter u)) = u := by
    rw [hUpperStart']
    simp
  have hPlanarOuter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaPlanarGraphParameter u))‖ := by
    rw [hPlanarHoriz]
    exact huR
  have hLowerOuter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u))‖ := by
    rw [hLowerHoriz]
    exact huR
  have hUpperOuter : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaUpperGraphParameter u))‖ := by
    rw [hUpperHoriz]
    exact huR
  have huNe : u ≠ 0 := by
    intro huEq
    rw [huEq] at huR
    simp at huR
    linarith [hR]
  have hPlanarNe : costaEuclideanCover (costaPlanarGraphParameter u) ≠ 0 := by
    intro h
    have hz := congrArg (fun p : CostaAmbient =>
      costaArticleAmbientHorizontalPosition p) h
    rw [hPlanarHoriz] at hz
    exact huNe (by simpa [costaArticleAmbientHorizontalPosition] using hz)
  have hLowerNe : costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) ≠ 0 := by
    intro h
    have hz := congrArg (fun p : CostaAmbient =>
      costaArticleAmbientHorizontalPosition p) h
    rw [hLowerHoriz] at hz
    exact huNe (by simpa [costaArticleAmbientHorizontalPosition] using hz)
  have hUpperNe : costaEuclideanCover (costaUpperGraphParameter u) ≠ 0 := by
    intro h
    have hz := congrArg (fun p : CostaAmbient =>
      costaArticleAmbientHorizontalPosition p) h
    rw [hUpperHoriz] at hz
    exact huNe (by simpa [costaArticleAmbientHorizontalPosition] using hz)
  have hpaths := htranslations u hu₀ t ht
  obtain ⟨hPlanarDeriv, hPlanarField, hPlanarGraph, hLowerDeriv,
    hLowerField, hLowerGraph, hUpperDeriv, hUpperField, hUpperGraph,
    hPlanarRegular, hLowerRegular, hUpperRegular⟩ := hpaths
  have hPlanarPath : ∀ r : ℝ, |r| ≤ 1 / 4 →
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (costaPlanarGraphParameter u)) (-1))
          ((-1 : ℝ) • costaVerticalUnitDirection) r ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) r) =
          (-1 : ℝ) • costaVerticalUnitDirection := by
    intro r hr
    obtain ⟨hD, hF', _, _, _, _, _, _, _, _, _, _⟩ :=
      htranslations u hu₀ r hr
    exact ⟨hD, hF'⟩
  have hLowerPath : ∀ r : ℝ, |r| ≤ 1 / 4 →
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1)
          costaVerticalUnitDirection r ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 r) =
          costaVerticalUnitDirection := by
    intro r hr
    obtain ⟨_, _, _, hD, hF', _, _, _, _, _, _, _⟩ :=
      htranslations u hu₀ r hr
    exact ⟨hD, hF'⟩
  have hUpperPath : ∀ r : ℝ, |r| ≤ 1 / 4 →
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (costaUpperGraphParameter u)) 1)
          costaVerticalUnitDirection r ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (costaUpperGraphParameter u)) 1 r) =
          costaVerticalUnitDirection := by
    intro r hr
    obtain ⟨_, _, _, _, _, _, hD, hF', _, _, _, _⟩ :=
      htranslations u hu₀ r hr
    exact ⟨hD, hF'⟩
  have hLowerPath' : ∀ r : ℝ, |r| ≤ 1 / 4 →
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1)
          ((1 : ℝ) • costaVerticalUnitDirection) r ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 r) =
          (1 : ℝ) • costaVerticalUnitDirection := by
    intro r hr
    simpa only [one_smul] using hLowerPath r hr
  have hUpperPath' : ∀ r : ℝ, |r| ≤ 1 / 4 →
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (costaUpperGraphParameter u)) 1)
          ((1 : ℝ) • costaVerticalUnitDirection) r ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (costaUpperGraphParameter u)) 1 r) =
          (1 : ℝ) • costaVerticalUnitDirection := by
    intro r hr
    simpa only [one_smul] using hUpperPath r hr
  refine ⟨?_, ?_, ?_, hPlanarRegular, hLowerRegular, hUpperRegular⟩
  · calc
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
          (costaEuclideanCover (costaPlanarGraphParameter u)) =
          costaArticleCutoffFlow ρ R hρ hgap normalExtension hF
            (costaEuclideanCover (costaPlanarGraphParameter u)) hPlanarNe t := by
        by_cases hp0 : costaEuclideanCover (costaPlanarGraphParameter u) = 0
        · exact (hPlanarNe hp0).elim
        · change (if hx : costaEuclideanCover (costaPlanarGraphParameter u) ≠ 0 then
              costaArticleCutoffFlow ρ R hρ hgap normalExtension hF
                (costaEuclideanCover (costaPlanarGraphParameter u)) hx t else 0) = _
          rw [dite_eq_left hPlanarNe]
      _ = costaArticleVerticalPath
            (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t :=
        costaArticleCutoffFlow_eq_verticalPath_of_field_path
          ρ R hρ hgap normalExtension hF _ hPlanarNe hPlanarOuter (-1)
          hPlanarPath ht
      _ = costaEndGraphPoint (fun x => costaPlanarEndHeight x - t)
          (costaEndPlaneCoordinate.symm u) := hPlanarGraph
  · calc
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) =
          costaArticleCutoffFlow ρ R hρ hgap normalExtension hF
            (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) hLowerNe t := by
        by_cases hp0 : costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) = 0
        · exact (hLowerNe hp0).elim
        · change (if hx : costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) ≠ 0 then
              costaArticleCutoffFlow ρ R hρ hgap normalExtension hF
                (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) hx t else 0) = _
          rw [dite_eq_left hLowerNe]
      _ = costaArticleVerticalPath
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t :=
        costaArticleCutoffFlow_eq_verticalPath_of_field_path
          ρ R hρ hgap normalExtension hF _ hLowerNe hLowerOuter 1
          hLowerPath' ht
      _ = costaEndGraphPoint (fun x => costaLowerEndHeight x + t)
          (costaEndPlaneCoordinate.symm u) := hLowerGraph
  · calc
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
          (costaEuclideanCover (costaUpperGraphParameter u)) =
          costaArticleCutoffFlow ρ R hρ hgap normalExtension hF
            (costaEuclideanCover (costaUpperGraphParameter u)) hUpperNe t := by
        by_cases hp0 : costaEuclideanCover (costaUpperGraphParameter u) = 0
        · exact (hUpperNe hp0).elim
        · change (if hx : costaEuclideanCover (costaUpperGraphParameter u) ≠ 0 then
              costaArticleCutoffFlow ρ R hρ hgap normalExtension hF
                (costaEuclideanCover (costaUpperGraphParameter u)) hx t else 0) = _
          rw [dite_eq_left hUpperNe]
      _ = costaArticleVerticalPath
          (costaEuclideanCover (costaUpperGraphParameter u)) 1 t :=
        costaArticleCutoffFlow_eq_verticalPath_of_field_path
          ρ R hρ hgap normalExtension hF _ hUpperNe hUpperOuter 1
          hUpperPath' ht
      _ = costaEndGraphPoint (fun x => costaUpperEndHeight x + t)
          (costaEndPlaneCoordinate.symm u) := hUpperGraph

/-- A prescribed common tail is enough to separate all three perturbed Costa
end graphs. The output cutoff is the explicit maximum of the geometric slab
radius and the supplied displacement-control radius, so it can be chosen
uniformly over families of displacements. -/
theorem costaArticlePerturbedEndGraphs_pairwise_disjoint_of_common_tail
    (vPlanar vLower vUpper : CostaEndPlane → ℝ)
    (Rs Rv : ℝ) (hRs : 0 < Rs)
    (hslabPlanarLower : Disjoint
      (costaArticleEndVerticalSlab Rs (1 / 2) costaPlanarEndHeight)
      (costaArticleEndVerticalSlab Rs (1 / 2) costaLowerEndHeight))
    (hslabPlanarUpper : Disjoint
      (costaArticleEndVerticalSlab Rs (1 / 2) costaPlanarEndHeight)
      (costaArticleEndVerticalSlab Rs (1 / 2) costaUpperEndHeight))
    (hslabLowerUpper : Disjoint
      (costaArticleEndVerticalSlab Rs (1 / 2) costaLowerEndHeight)
      (costaArticleEndVerticalSlab Rs (1 / 2) costaUpperEndHeight))
    (hsmall : ∀ x : CostaEndPlane, Rv ≤ ‖x‖ →
      |vPlanar x| < 1 / 2 ∧ |vLower x| < 1 / 2 ∧ |vUpper x| < 1 / 2) :
    0 < max Rs Rv ∧
      Disjoint
        (costaEndGraphPoint (fun x => costaPlanarEndHeight x + vPlanar x) ''
          {x : CostaEndPlane | max Rs Rv ≤ ‖x‖})
        (costaEndGraphPoint (fun x => costaLowerEndHeight x + vLower x) ''
          {x : CostaEndPlane | max Rs Rv ≤ ‖x‖}) ∧
      Disjoint
        (costaEndGraphPoint (fun x => costaPlanarEndHeight x + vPlanar x) ''
          {x : CostaEndPlane | max Rs Rv ≤ ‖x‖})
        (costaEndGraphPoint (fun x => costaUpperEndHeight x + vUpper x) ''
          {x : CostaEndPlane | max Rs Rv ≤ ‖x‖}) ∧
      Disjoint
        (costaEndGraphPoint (fun x => costaLowerEndHeight x + vLower x) ''
          {x : CostaEndPlane | max Rs Rv ≤ ‖x‖})
        (costaEndGraphPoint (fun x => costaUpperEndHeight x + vUpper x) ''
          {x : CostaEndPlane | max Rs Rv ≤ ‖x‖}) := by
  let R := max Rs Rv
  let U : Set CostaEndPlane := {x | R ≤ ‖x‖}
  have hR : 0 < R := by dsimp [R]; positivity
  have hRsR : Rs ≤ R := le_max_left _ _
  have hRvR : Rv ≤ R := le_max_right _ _
  have hshift (x : CostaEndPlane) (hx : x ∈ U) :
      |vPlanar x| < 1 / 2 ∧ |vLower x| < 1 / 2 ∧ |vUpper x| < 1 / 2 :=
    hsmall x (hRvR.trans hx)
  have hgraphSlab (f v : CostaEndPlane → ℝ)
      (hv : ∀ x : CostaEndPlane, x ∈ U → |v x| < 1 / 2) :
      ∀ x : CostaEndPlane, x ∈ U →
        costaEndGraphPoint (fun y => f y + v y) x ∈
          costaArticleEndVerticalSlab Rs (1 / 2) f := by
    intro x hx
    refine ⟨x, hRsR.trans hx, ?_, ?_, ?_⟩
    · simp [costaEndGraphPoint]
    · simp [costaEndGraphPoint]
    · have hcoordinate :
        costaEndGraphPoint (fun y => f y + v y) x 2 - f x = v x := by
        simp [costaEndGraphPoint]
      rw [hcoordinate]
      exact hv x hx
  have hpair (f g v w : CostaEndPlane → ℝ)
      (hf : ∀ x : CostaEndPlane, x ∈ U →
        costaEndGraphPoint (fun y => f y + v y) x ∈
          costaArticleEndVerticalSlab Rs (1 / 2) f)
      (hg : ∀ x : CostaEndPlane, x ∈ U →
        costaEndGraphPoint (fun y => g y + w y) x ∈
          costaArticleEndVerticalSlab Rs (1 / 2) g)
      (hslab : Disjoint (costaArticleEndVerticalSlab Rs (1 / 2) f)
        (costaArticleEndVerticalSlab Rs (1 / 2) g)) :
      Disjoint
        (costaEndGraphPoint (fun x => f x + v x) '' U)
        (costaEndGraphPoint (fun x => g x + w x) '' U) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, heq⟩ := hq
    have hpslab := hf x hx
    have hqslab := hg y hy
    rw [heq] at hqslab
    exact (Set.disjoint_left.mp hslab) hpslab hqslab
  have hPlanarSlab : ∀ x : CostaEndPlane, x ∈ U →
      costaEndGraphPoint (fun y => costaPlanarEndHeight y + vPlanar y) x ∈
        costaArticleEndVerticalSlab Rs (1 / 2) costaPlanarEndHeight := by
    intro x hx
    exact hgraphSlab costaPlanarEndHeight vPlanar
      (fun y hy => (hshift y hy).1) x hx
  have hLowerSlab : ∀ x : CostaEndPlane, x ∈ U →
      costaEndGraphPoint (fun y => costaLowerEndHeight y + vLower y) x ∈
        costaArticleEndVerticalSlab Rs (1 / 2) costaLowerEndHeight := by
    intro x hx
    exact hgraphSlab costaLowerEndHeight vLower
      (fun y hy => (hshift y hy).2.1) x hx
  have hUpperSlab : ∀ x : CostaEndPlane, x ∈ U →
      costaEndGraphPoint (fun y => costaUpperEndHeight y + vUpper y) x ∈
        costaArticleEndVerticalSlab Rs (1 / 2) costaUpperEndHeight := by
    intro x hx
    exact hgraphSlab costaUpperEndHeight vUpper
      (fun y hy => (hshift y hy).2.2) x hx
  refine ⟨hR, ?_, ?_, ?_⟩
  · simpa [R, U] using hpair costaPlanarEndHeight costaLowerEndHeight
      vPlanar vLower hPlanarSlab hLowerSlab hslabPlanarLower
  · simpa [R, U] using hpair costaPlanarEndHeight costaUpperEndHeight
      vPlanar vUpper hPlanarSlab hUpperSlab hslabPlanarUpper
  · simpa [R, U] using hpair costaLowerEndHeight costaUpperEndHeight
      vLower vUpper hLowerSlab hUpperSlab hslabLowerUpper


end SteklovLean.Costa
