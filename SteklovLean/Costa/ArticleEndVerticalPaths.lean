module

public import SteklovLean.Costa.ArticleEndCutoffTheta

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Explicit vertical integral paths for the article cutoff field on the three
actual Costa graph ends. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Bornology
open scoped Topology

/-- The ambient horizontal coordinate, which is unchanged by vertical motion. -/
def costaArticleAmbientHorizontalPosition (p : CostaAmbient) : ℂ :=
  (p 0 : ℂ) + Complex.I * (p 1 : ℂ)

lemma costaArticleAmbientHorizontalPosition_norm_le (p : CostaAmbient) :
    ‖costaArticleAmbientHorizontalPosition p‖ ≤ ‖p‖ := by
  have hh : ‖costaArticleAmbientHorizontalPosition p‖ ^ 2 =
      p 0 ^ 2 + p 1 ^ 2 := by
    simp [costaArticleAmbientHorizontalPosition, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hp := EuclideanSpace.real_norm_sq_eq p
  simp only [Fin.sum_univ_three] at hp
  nlinarith [norm_nonneg (costaArticleAmbientHorizontalPosition p),
    norm_nonneg p, sq_nonneg (p 2)]

/-- The straight vertical path with prescribed signed unit speed. -/
def costaArticleVerticalPath (p : CostaAmbient) (s t : ℝ) : CostaAmbient :=
  p + t • (s • costaVerticalUnitDirection)

lemma hasDerivAt_costaArticleVerticalPath (p : CostaAmbient) (s t : ℝ) :
    HasDerivAt (costaArticleVerticalPath p s) (s • costaVerticalUnitDirection) t := by
  change HasDerivAt (fun x : ℝ => p + x • (s • costaVerticalUnitDirection))
    (s • costaVerticalUnitDirection) t
  simpa only [one_smul, id_eq] using HasDerivAt.const_add p
    ((hasDerivAt_id t).smul_const (s • costaVerticalUnitDirection))

/-- Vertical motion of a graph point is exactly the graph of the vertically
translated height function, with unchanged horizontal parameter. -/
theorem costaArticleVerticalPath_graphPoint (f : CostaEndPlane → ℝ)
    (x : CostaEndPlane) (s t : ℝ) :
    costaArticleVerticalPath (costaEndGraphPoint f x) s t =
      costaEndGraphPoint (fun y => f y + t * s) x := by
  ext j
  fin_cases j <;>
    simp [costaArticleVerticalPath, costaEndGraphPoint,
      costaVerticalUnitDirection, costaAmbientCoordinates, smul_eq_mul]

/-- Exact logarithmic regular-end data are stable under vertical translation:
the logarithmic growth and remainder constant stay fixed while the vertical
constant changes by the translation amount. -/
theorem isRegularEndGraph_verticalTranslate {f : CostaEndPlane → ℝ}
    {μ ζ c : ℝ} (hf : IsRegularEndGraph f μ ζ) :
    IsRegularEndGraph (fun x => f x + c) μ (ζ + c) := by
  rcases hf with ⟨R, C, hR, hC, hsmooth, hexp⟩
  refine ⟨R, C, hR, hC, ?_, ?_⟩
  · exact hsmooth.add contDiffOn_const
  · intro x hx
    have htranslate :
        f x + c - (μ * Real.log ‖x‖ + (ζ + c)) =
          f x - (μ * Real.log ‖x‖ + ζ) := by ring
    rw [htranslate]
    exact hexp x hx

/-- The bounded-gradient clause is invariant under vertical translation. -/
theorem hasBoundedGraphGradient_verticalTranslate {f : CostaEndPlane → ℝ}
    {c : ℝ} (hf : HasBoundedGraphGradient f) :
    HasBoundedGraphGradient (fun x => f x + c) := by
  rcases hf with ⟨R, K, hR, hK, hgrad⟩
  refine ⟨R, K, hR, hK, ?_⟩
  intro x hx
  simpa using hgrad x hx

/-- A vertical translation preserves the exact dipole and its remainder
bound, shifting only the vertical constant. -/
theorem hasPlanarDipoleExpansion_verticalTranslate {f : CostaEndPlane → ℝ}
    {μ ζ c : ℝ} (hf : HasPlanarDipoleExpansion f μ ζ) :
    HasPlanarDipoleExpansion (fun x => f x + c) μ (ζ + c) := by
  rcases hf with ⟨R, C, d, hR, hC, hexp⟩
  refine ⟨R, C, d, hR, hC, ?_⟩
  intro x hx
  have htranslate :
      f x + c - (μ * Real.log ‖x‖ + (ζ + c) + inner ℝ d x / ‖x‖ ^ 2) =
        f x - (μ * Real.log ‖x‖ + ζ + inner ℝ d x / ‖x‖ ^ 2) := by ring
  rw [htranslate]
  exact hexp x hx

/-- The surface-case Mazet--Mendes regular-end conditions, including the
bounded gradient and dipole expansion, are preserved by vertical translation. -/
theorem isMazetMendesRegularEndGraph_verticalTranslate
    {f : CostaEndPlane → ℝ} {μ ζ c : ℝ}
    (hf : IsMazetMendesRegularEndGraph f μ ζ) :
    IsMazetMendesRegularEndGraph (fun x => f x + c) μ (ζ + c) := by
  exact ⟨isRegularEndGraph_verticalTranslate hf.1,
    hasBoundedGraphGradient_verticalTranslate hf.2.1,
    hasPlanarDipoleExpansion_verticalTranslate hf.2.2⟩


/-- The actual planar Costa end keeps its full surface-case regularity after
any vertical translation. -/
theorem costaPlanarEndHeight_verticalTranslate_isMazetMendesRegular
    (c : ℝ) :
    IsMazetMendesRegularEndGraph (fun x => costaPlanarEndHeight x + c) 0 c :=
  by
    simpa using (isMazetMendesRegularEndGraph_verticalTranslate (c := c)
      costaPlanarEndHeight_isMazetMendesRegularEndGraph)

/-- The lower Costa end keeps its exact catenoidal type and dipole expansion
after vertical translation. -/
theorem costaLowerEndHeight_verticalTranslate_isMazetMendesRegular
    (c : ℝ) :
    IsMazetMendesRegularEndGraph
      (fun x => costaLowerEndHeight x + c)
      (-costaCatenoidLogCoefficient) (costaHalfRadialConstant + c) :=
  isMazetMendesRegularEndGraph_verticalTranslate
    costaLowerEndHeight_isMazetMendesRegularEndGraph

/-- The upper Costa end keeps its exact catenoidal type and dipole expansion
after vertical translation. -/
theorem costaUpperEndHeight_verticalTranslate_isMazetMendesRegular
    (c : ℝ) :
    IsMazetMendesRegularEndGraph
      (fun x => costaUpperEndHeight x + c)
      costaCatenoidLogCoefficient (-costaHalfRadialConstant + c) :=
  isMazetMendesRegularEndGraph_verticalTranslate
    costaUpperEndHeight_isMazetMendesRegularEndGraph

/-- If a Costa parameter represents a graph point, its explicit article path
is exactly the graph with translated height. This is the bridge from the ODE
paths to preservation of the article's end class. -/
theorem costaArticleVerticalPath_graph_of_position
    {z u : ℂ} {f : CostaEndPlane → ℝ} {h s t : ℝ}
    (hposition : costaEuclideanCover z = WithLp.toLp 2 ![u.re, u.im, h])
    (hheight : f (costaEndPlaneCoordinate.symm u) = h) :
    costaArticleVerticalPath (costaEuclideanCover z) s t =
      costaEndGraphPoint (fun x => f x + t * s) (costaEndPlaneCoordinate.symm u) := by
  have hgraph : WithLp.toLp 2 ![u.re, u.im, h] =
      costaEndGraphPoint f (costaEndPlaneCoordinate.symm u) := by
    ext j
    fin_cases j
    · have hre : (costaEndPlaneCoordinate.symm u) 0 = u.re := by
        change (WithLp.toLp 2 ![u.re, u.im] : CostaEndPlane) 0 = u.re
        simp
      simp [costaEndGraphPoint, hre]
    · have him : (costaEndPlaneCoordinate.symm u) 1 = u.im := by
        change (WithLp.toLp 2 ![u.re, u.im] : CostaEndPlane) 1 = u.im
        simp
      simp [costaEndGraphPoint, him]
    · simp [costaEndGraphPoint, hheight]
  rw [hposition, hgraph]
  exact costaArticleVerticalPath_graphPoint f (costaEndPlaneCoordinate.symm u) s t

private lemma costaHorizontalPosition_eq_of_graph_position
    {z u : ℂ} {h : ℝ}
    (hposition : costaEuclideanCover z = WithLp.toLp 2 ![u.re, u.im, h]) :
    costaHorizontalPosition z = u := by
  have h0 := congrArg (fun p : CostaAmbient => p 0) hposition
  have h1 := congrArg (fun p : CostaAmbient => p 1) hposition
  have hz0 : costaGlobalParametrization z 0 = u.re := by
    simpa [costaEuclideanCover_apply] using h0
  have hz1 : costaGlobalParametrization z 1 = u.im := by
    simpa [costaEuclideanCover_apply] using h1
  apply Complex.ext <;> simp [costaHorizontalPosition, hz0, hz1]

lemma costaVerticalCoordinate_eq_of_graph_position
    {z u : ℂ} {h : ℝ}
    (hposition : costaEuclideanCover z = WithLp.toLp 2 ![u.re, u.im, h]) :
    costaEuclideanCover z 2 = h := by
  have h2 := congrArg (fun p : CostaAmbient => p 2) hposition
  simpa [costaEuclideanCover_apply] using h2

lemma costaArticleAmbientHorizontalPosition_cover (z : ℂ) :
    costaArticleAmbientHorizontalPosition (costaEuclideanCover z) =
      costaHorizontalPosition z := by
  simp [costaArticleAmbientHorizontalPosition, costaHorizontalPosition,
    costaEuclideanCover_apply]

lemma costaArticleAmbientHorizontalPosition_verticalPath
    (p : CostaAmbient) (s t : ℝ) :
    costaArticleAmbientHorizontalPosition (costaArticleVerticalPath p s t) =
      costaArticleAmbientHorizontalPosition p := by
  have h0 : costaVerticalUnitDirection 0 = 0 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  have h1 : costaVerticalUnitDirection 1 = 0 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  simp [costaArticleVerticalPath, costaArticleAmbientHorizontalPosition, h0, h1]

lemma costaArticleVerticalPath_coordinate_two
    (p : CostaAmbient) (s t h : ℝ) (hp : p 2 = h) :
    costaArticleVerticalPath p s t 2 = h + t * s := by
  have h2 : costaVerticalUnitDirection 2 = 1 := by
    simp [costaVerticalUnitDirection, costaAmbientCoordinates]
  simp [costaArticleVerticalPath, hp, h2, smul_eq_mul]

/-- On a common tail, the cutoff field is the constant signed vertical field
along each explicit vertical path for time at most `1/4`. Each path therefore
satisfies the vector-field ODE on that interval. It remains over the same
horizontal point and inside the actual end's label region. -/
theorem exists_costaArticleCutoffField_vertical_paths
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient) :
    ∃ T : ℝ, 0 < T ∧ ∀ u : ℂ, T ≤ ‖u‖ →
      costaPlanarGraphParameter u ∈ costaRegularParameters ∧
      costaEuclideanCover (costaPlanarGraphParameter u) =
        WithLp.toLp 2 ![u.re, u.im, costaPlanarGraphHeight u] ∧
      1 / 2 + costaHalfGraphDisplacement u ∈ costaRegularParameters ∧
      costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) =
        WithLp.toLp 2 ![u.re, u.im, costaHalfGraphHeight u] ∧
      costaUpperGraphParameter u ∈ costaRegularParameters ∧
      costaEuclideanCover (costaUpperGraphParameter u) =
        WithLp.toLp 2 ![u.re, u.im, costaUpperGraphHeight u] ∧
      ∀ t : ℝ, |t| ≤ 1 / 4 →
        HasDerivAt (costaArticleVerticalPath
          (costaEuclideanCover (costaPlanarGraphParameter u)) (-1))
            ((-1 : ℝ) • costaVerticalUnitDirection) t ∧
        costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaArticleVerticalPath
            (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t) =
            (-1 : ℝ) • costaVerticalUnitDirection ∧
        HasDerivAt (costaArticleVerticalPath
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1)
            costaVerticalUnitDirection t ∧
        costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaArticleVerticalPath
            (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t) =
            costaVerticalUnitDirection ∧
        HasDerivAt (costaArticleVerticalPath
          (costaEuclideanCover (costaUpperGraphParameter u)) 1)
            costaVerticalUnitDirection t ∧
        costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaArticleVerticalPath
            (costaEuclideanCover (costaUpperGraphParameter u)) 1 t) =
            costaVerticalUnitDirection := by
  obtain ⟨Tfield, hTfield, hTcutoff, hfield⟩ :=
    exists_costaArticleCutoffField_theta_on_actual_end_graphs
      ρ R hρ hgap normalExtension
  have hplanar : ∀ᶠ u in cobounded ℂ,
      |costaPlanarGraphHeight u| < (1 / 2 : ℝ) :=
    tendsto_costaPlanarGraphHeight.norm.eventually
      (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < (1 / 2 : ℝ)))
  have hlower : ∀ᶠ u in cobounded ℂ,
      costaHalfGraphHeight u < -2 := by
    filter_upwards [tendsto_atBot.1 tendsto_costaHalfGraphHeight (-3)] with u hu
    linarith
  have hupper : ∀ᶠ u in cobounded ℂ,
      2 < costaUpperGraphHeight u := by
    filter_upwards [tendsto_atTop.1 tendsto_costaUpperGraphHeight 3] with u hu
    linarith
  obtain ⟨r, _, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp
    (hplanar.and (hlower.and hupper))
  let T := max Tfield (max r 1)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro u hu
  have hu' : max Tfield (max r 1) ≤ ‖u‖ := by simpa [T] using hu
  have huField : Tfield ≤ ‖u‖ := (le_max_left _ _).trans hu'
  have hur : r ≤ ‖u‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hu')
  have huCutoff : 2 * R ≤ ‖u‖ := hTcutoff.trans huField
  have hheights := hr hur
  obtain ⟨hPlanar, hLower, hUpper⟩ := hheights
  obtain ⟨_, hPlanarReg, hPlanarPos, _, _, hLowerReg, hLowerPos, _,
    _, hUpperReg, hUpperPos, _⟩ :=
    hfield u huField
  refine ⟨hPlanarReg, hPlanarPos, hLowerReg, hLowerPos, hUpperReg, hUpperPos, ?_⟩
  intro t ht
  have ht' : |t| ≤ (1 / 4 : ℝ) := ht

  have hplanarHoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaPlanarGraphParameter u)) = u := by
    rw [costaArticleAmbientHorizontalPosition_cover,
      costaHorizontalPosition_eq_of_graph_position hPlanarPos]
  have hlowerHoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) = u := by
    rw [costaArticleAmbientHorizontalPosition_cover,
      costaHorizontalPosition_eq_of_graph_position hLowerPos]
  have hupperHoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaUpperGraphParameter u)) = u := by
    rw [costaArticleAmbientHorizontalPosition_cover,
      costaHorizontalPosition_eq_of_graph_position hUpperPos]

  have hplanarBase : costaEuclideanCover (costaPlanarGraphParameter u) 2 =
      costaPlanarGraphHeight u := costaVerticalCoordinate_eq_of_graph_position hPlanarPos
  have hlowerBase : costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) 2 =
      costaHalfGraphHeight u := costaVerticalCoordinate_eq_of_graph_position hLowerPos
  have hupperBase : costaEuclideanCover (costaUpperGraphParameter u) 2 =
      costaUpperGraphHeight u := costaVerticalCoordinate_eq_of_graph_position hUpperPos

  have hplanarLabel : costaArticleEndLabel
      (costaArticleVerticalPath (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t) = -1 := by
    have hcoord := costaArticleVerticalPath_coordinate_two
      (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t
      (costaPlanarGraphHeight u) hplanarBase
    have habs : |costaArticleVerticalPath
        (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t 2| < 1 := by
      rw [hcoord]
      calc
        |costaPlanarGraphHeight u + t * (-1)| ≤
            |costaPlanarGraphHeight u| + |t * (-1)| := abs_add_le _ _
        _ = |costaPlanarGraphHeight u| + |t| := by simp
        _ < 1 := by linarith
    exact costaArticleEndLabel_eq_neg_one_of_abs_le_one _ habs.le
  have hlowerLabel : costaArticleEndLabel
      (costaArticleVerticalPath
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t) = 1 := by
    have hcoord := costaArticleVerticalPath_coordinate_two
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t
      (costaHalfGraphHeight u) hlowerBase
    have hbelow : costaArticleVerticalPath
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t 2 <
          -(3 / 2 : ℝ) := by
      rw [hcoord]
      have htupper : t ≤ 1 / 4 := (abs_le.mp ht').2
      linarith
    have habs : (3 / 2 : ℝ) ≤ |costaArticleVerticalPath
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t 2| := by
      rw [abs_of_neg (by linarith :
        costaArticleVerticalPath
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t 2 < 0)]
      linarith
    exact costaArticleEndLabel_eq_one_of_three_halves_le_abs _ habs
  have hupperLabel : costaArticleEndLabel
      (costaArticleVerticalPath (costaEuclideanCover (costaUpperGraphParameter u)) 1 t) = 1 := by
    have hcoord := costaArticleVerticalPath_coordinate_two
      (costaEuclideanCover (costaUpperGraphParameter u)) 1 t
      (costaUpperGraphHeight u) hupperBase
    have habove : (3 / 2 : ℝ) < costaArticleVerticalPath
        (costaEuclideanCover (costaUpperGraphParameter u)) 1 t 2 := by
      rw [hcoord]
      have htlower : -(1 / 4 : ℝ) ≤ t := (abs_le.mp ht').1
      linarith
    have habs : (3 / 2 : ℝ) ≤ |costaArticleVerticalPath
        (costaEuclideanCover (costaUpperGraphParameter u)) 1 t 2| := by
      rw [abs_of_pos (by linarith : 0 < costaArticleVerticalPath
        (costaEuclideanCover (costaUpperGraphParameter u)) 1 t 2)]
      linarith
    exact costaArticleEndLabel_eq_one_of_three_halves_le_abs _ habs

  have hplanarPlateau : 2 * R ≤ ‖costaArticleVerticalPath
      (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t‖ := by
    have hh : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition
        (costaArticleVerticalPath
          (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t)‖ := by
      rw [costaArticleAmbientHorizontalPosition_verticalPath, hplanarHoriz]
      exact huCutoff
    exact hh.trans (costaArticleAmbientHorizontalPosition_norm_le _)
  have hlowerPlateau : 2 * R ≤ ‖costaArticleVerticalPath
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t‖ := by
    have hh : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition
        (costaArticleVerticalPath
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t)‖ := by
      rw [costaArticleAmbientHorizontalPosition_verticalPath, hlowerHoriz]
      exact huCutoff
    exact hh.trans (costaArticleAmbientHorizontalPosition_norm_le _)
  have hupperPlateau : 2 * R ≤ ‖costaArticleVerticalPath
      (costaEuclideanCover (costaUpperGraphParameter u)) 1 t‖ := by
    have hh : 2 * R ≤ ‖costaArticleAmbientHorizontalPosition
        (costaArticleVerticalPath
          (costaEuclideanCover (costaUpperGraphParameter u)) 1 t)‖ := by
      rw [costaArticleAmbientHorizontalPosition_verticalPath, hupperHoriz]
      exact huCutoff
    exact hh.trans (costaArticleAmbientHorizontalPosition_norm_le _)

  have hpfield := costaArticleCutoffField_eq_endVelocity ρ R hρ
    (by linarith [hgap, hρ]) hgap normalExtension costaArticleEndLabel _ hplanarPlateau
  have hlfield := costaArticleCutoffField_eq_endVelocity ρ R hρ
    (by linarith [hgap, hρ]) hgap normalExtension costaArticleEndLabel _ hlowerPlateau
  have hufield := costaArticleCutoffField_eq_endVelocity ρ R hρ
    (by linarith [hgap, hρ]) hgap normalExtension costaArticleEndLabel _ hupperPlateau
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_costaArticleVerticalPath
      (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t
  · calc
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaArticleVerticalPath
            (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t) =
          costaArticleEndVelocity costaArticleEndLabel
            (costaArticleVerticalPath
              (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t) := hpfield
      _ = (-1 : ℝ) • costaVerticalUnitDirection := by
          rw [costaArticleEndVelocity, hplanarLabel]
  · simpa only [one_smul] using hasDerivAt_costaArticleVerticalPath
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t
  · calc
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaArticleVerticalPath
            (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t) =
          costaArticleEndVelocity costaArticleEndLabel
            (costaArticleVerticalPath
              (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t) := hlfield
      _ = costaVerticalUnitDirection := by
          rw [costaArticleEndVelocity, hlowerLabel, one_smul]
  · simpa only [one_smul] using hasDerivAt_costaArticleVerticalPath
      (costaEuclideanCover (costaUpperGraphParameter u)) 1 t
  · calc
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaArticleVerticalPath
            (costaEuclideanCover (costaUpperGraphParameter u)) 1 t) =
          costaArticleEndVelocity costaArticleEndLabel
            (costaArticleVerticalPath
              (costaEuclideanCover (costaUpperGraphParameter u)) 1 t) := hufield
      _ = costaVerticalUnitDirection := by
          rw [costaArticleEndVelocity, hupperLabel, one_smul]

/-- On all three actual Costa ends, the local article-field paths are exactly
vertical translations of their graph heights. The translated planar and
catenoidal graphs retain the complete surface-case Mazet--Mendes regular-end
data, including the dipole expansion and bounded gradient. -/
theorem exists_costaArticleCutoffField_regular_end_translations
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient) :
    ∃ T : ℝ, 0 < T ∧ ∀ u : ℂ, T ≤ ‖u‖ → ∀ t : ℝ, |t| ≤ 1 / 4 →
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (costaPlanarGraphParameter u)) (-1))
          ((-1 : ℝ) • costaVerticalUnitDirection) t ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t) =
          (-1 : ℝ) • costaVerticalUnitDirection ∧
      costaArticleVerticalPath
        (costaEuclideanCover (costaPlanarGraphParameter u)) (-1) t =
          costaEndGraphPoint (fun x => costaPlanarEndHeight x - t)
            (costaEndPlaneCoordinate.symm u) ∧
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1)
          costaVerticalUnitDirection t ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t) =
          costaVerticalUnitDirection ∧
      costaArticleVerticalPath
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) 1 t =
          costaEndGraphPoint (fun x => costaLowerEndHeight x + t)
            (costaEndPlaneCoordinate.symm u) ∧
      HasDerivAt (costaArticleVerticalPath
        (costaEuclideanCover (costaUpperGraphParameter u)) 1)
          costaVerticalUnitDirection t ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleVerticalPath
          (costaEuclideanCover (costaUpperGraphParameter u)) 1 t) =
          costaVerticalUnitDirection ∧
      costaArticleVerticalPath
        (costaEuclideanCover (costaUpperGraphParameter u)) 1 t =
          costaEndGraphPoint (fun x => costaUpperEndHeight x + t)
            (costaEndPlaneCoordinate.symm u) ∧
      IsMazetMendesRegularEndGraph (fun x => costaPlanarEndHeight x - t) 0 (-t) ∧
      IsMazetMendesRegularEndGraph
        (fun x => costaLowerEndHeight x + t)
        (-costaCatenoidLogCoefficient) (costaHalfRadialConstant + t) ∧
      IsMazetMendesRegularEndGraph
        (fun x => costaUpperEndHeight x + t)
        costaCatenoidLogCoefficient (-costaHalfRadialConstant + t) := by
  obtain ⟨T, hT, hgraphs⟩ :=
    exists_costaArticleCutoffField_vertical_paths ρ R hρ hgap normalExtension
  refine ⟨T, hT, ?_⟩
  intro u hu t ht
  obtain ⟨_, hPlanarPosition, _, hLowerPosition, _, hUpperPosition, hpaths⟩ :=
    hgraphs u hu
  have hPlanarHeight : costaPlanarEndHeight (costaEndPlaneCoordinate.symm u) =
      costaPlanarGraphHeight u := by
    simp [costaPlanarEndHeight]
  have hLowerHeight : costaLowerEndHeight (costaEndPlaneCoordinate.symm u) =
      costaHalfGraphHeight u := by
    simp [costaLowerEndHeight]
  have hUpperHeight : costaUpperEndHeight (costaEndPlaneCoordinate.symm u) =
      costaUpperGraphHeight u := by
    simp [costaUpperEndHeight]
  have hpathData := hpaths t ht
  refine ⟨hpathData.1, hpathData.2.1, ?_, hpathData.2.2.1,
    hpathData.2.2.2.1, ?_, hpathData.2.2.2.2.1,
    hpathData.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · simpa [mul_neg_one, sub_eq_add_neg] using
      (costaArticleVerticalPath_graph_of_position hPlanarPosition hPlanarHeight
        (s := -1) (t := t))
  · simpa using costaArticleVerticalPath_graph_of_position hLowerPosition hLowerHeight
      (s := 1) (t := t)
  · simpa using costaArticleVerticalPath_graph_of_position hUpperPosition hUpperHeight
      (s := 1) (t := t)
  · simpa [sub_eq_add_neg] using
      costaPlanarEndHeight_verticalTranslate_isMazetMendesRegular (-t)
  · exact costaLowerEndHeight_verticalTranslate_isMazetMendesRegular t
  · exact costaUpperEndHeight_verticalTranslate_isMazetMendesRegular t

end SteklovLean.Costa
