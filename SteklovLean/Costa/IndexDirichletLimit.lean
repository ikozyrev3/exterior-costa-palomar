module

public import SteklovLean.Costa.IndexIntrinsicDensity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set
open scoped Topology RealInnerProductSpace

/-- The adjugate entries use indices 2, 1, 0 with the mixed entry negated. -/
def costaDirichletRatio (i : Fin 6) (r : Fin 6 → ℝ) :=
  r i / Real.sqrt |indexMetricDet (r 0) (r 1) (r 2)|

def costaDirichletDensity (r : Fin 6 → ℝ) (x y : ℝ) :=
  costaDirichletRatio 2 r * x^2 - 2 * costaDirichletRatio 1 r * x * y +
    costaDirichletRatio 0 r * y^2

variable (D : CostaChallenge.CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (hl : D.SmoothLimit u)
    (K : Set ℂ) (hk : IsCompact K)
    (hw : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle})

include ha in
theorem costaDirichletDensity_position (z : ℂ) (hz : z ∈ costaRegularParameters)
    (x y : ℝ) :
    costaDirichletDensity (costaBackgroundPositionCurvatureCoefficients D z) x y =
      x^2 + y^2 := by
  have he : costaBackgroundPositionCoverMap D =ᶠ[𝓝 z] costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with w h
    unfold costaBackgroundPositionCoverMap
    rw [ha.1]
    exact costaChallenge_position_lift h
  let m := dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1)
  have hp : 0 < m := costaRealDifferential_length_pos hz
  simp only [costaDirichletDensity, costaDirichletRatio, costaBackgroundPositionCurvatureCoefficients,
    he.fderiv_eq (𝕜 := ℝ), costaEuclideanCover_conformal_metric hz, indexMetricDet,
    ← show m = dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1) from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [← sq, hp.le, hp.ne', abs_of_pos hp]

include ha hl hk hw in
theorem costaDirichletDensity_uniform (M η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ K, ∀ x y : ℝ, |x| ≤ M → |y| ≤ M →
      |costaDirichletDensity (costaArticleBackgroundCurvatureCoefficients D u ε z) x y -
        (x^2 + y^2)| < η := by
  let δ := η / (4*M^2 + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have h (i : Fin 6) := costaBackground_smoothLimit_observable D ha u hl K hk hw
    (costaDirichletRatio i) (by
      intro r hr
      have hn := (Real.sqrt_pos.mpr (abs_pos.mpr hr)).ne'
      unfold costaDirichletRatio
      apply ContinuousAt.div
      · exact (continuous_apply i).continuousAt
      · unfold indexMetricDet
        fun_prop
      · exact hn) δ hd
  filter_upwards [h 0,h 1,h 2] with ε h0 h1 h2
  intro z hz x y hx hy
  have hr := (hw hz).1
  rw [costaChallenge_regular, costaChallenge_projection] at hr
  rw [← costaDirichletDensity_position D ha z ((mem_costaRegularTorusDomain z).mp hr) x y]
  let r := costaArticleBackgroundCurvatureCoefficients D u ε z
  let b := costaBackgroundPositionCurvatureCoefficients D z
  let d := fun i => costaDirichletRatio i r - costaDirichletRatio i b
  have he : costaDirichletDensity r x y - costaDirichletDensity b x y =
      d 2*x^2 - 2*d 1*x*y + d 0*y^2 := by unfold d costaDirichletDensity; ring
  rw [he]
  have hm := (abs_nonneg x).trans hx
  have ha0 : |d 0| ≤ δ := (h0 z hz).le
  have ha1 : |d 1| ≤ δ := (h1 z hz).le
  have ha2 : |d 2| ≤ δ := (h2 z hz).le
  refine (abs_add_le _ _).trans_lt ?_
  refine (add_le_add (abs_sub _ _) (le_refl _)).trans_lt ?_
  simp only [abs_mul, abs_pow, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ δ*M^2 + 2*δ*M*M + δ*M^2 := by gcongr
    _ < η := by
      have hδ : δ * (4*M^2 + 1) = η := div_mul_cancel₀ _ (by positivity)
      linarith

include ha hl hk hw in
theorem costaJacobiDensity_uniform (M η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ K, ∀ x y v : ℝ, |x| ≤ M → |y| ≤ M → |v| ≤ M →
      |(costaDirichletDensity (costaArticleBackgroundCurvatureCoefficients D u ε z) x y -
        costaArticleBackgroundAreaWeightedCurvatureDensity D u ε z * v^2) -
        (x^2 + y^2 - costaCompactifiedPotential (costaTorusProjection z) * v^2)| < η := by
  have hp : 0 < M^2 + 1 := by positivity
  filter_upwards [costaDirichletDensity_uniform D ha u hl K hk hw M _ (half_pos hη),
    costaBackground_smoothLimit_areaWeightedCurvatureDensity_uniformly_tendsto
      D ha u hl K hk hw _ (div_pos (half_pos hη) hp)] with ε hg hc
  intro z hz x y v hx hy hv
  have hr := (hw hz).1
  rw [costaChallenge_regular, costaChallenge_projection] at hr
  let q : costaRegularTorusOpen := ⟨costaTorusProjection z, hr⟩
  have he := (costaBackgroundPositionDensity_eq_intrinsic D ha z
    ((mem_costaRegularTorusDomain z).mp hr) (hw hz).2 q rfl).trans
    (costaCompactifiedPotential_eq_geometric q).symm
  change costaBackgroundPositionAreaWeightedCurvatureDensity D z =
    costaCompactifiedPotential (costaTorusProjection z) at he
  rw [← he, sub_sub_sub_comm, ← sub_mul]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_pow]
  have hb : |v|^2 ≤ M^2 + 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans (by linarith)
  exact (add_lt_add (hg z hz x y hx hy)
    ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt
      ((lt_div_iff₀ hp).mp (hc z hz)))).trans_eq (add_halves η)

end SteklovLean.Costa
