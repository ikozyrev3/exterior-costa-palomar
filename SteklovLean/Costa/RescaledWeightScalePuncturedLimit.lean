module

public import SteklovLean.Costa.RescaledWeightScaleHarmonicLimit

@[expose] public section

/-! An independent-scale annular exhaustion whose union is the whole
punctured plane. -/
noncomputable section

namespace SteklovLean.Costa

open Filter Topology InnerProductSpace Laplacian
open scoped NNReal BoundedContinuousFunction Laplacian

/-- Article covariance holds at every positive observation scale, not only at
the physical hole scale. The conversion to the physical-scale readout uses
the same actual source and the dilation between the two observation charts. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_article_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale)
    (e : costaArticleSymmetryGroup) (y : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hAy : omega + (scale / Real.pi) • costaPhysicalHolePlaneIsometry e y ∈
      costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale
        (costaPhysicalHolePlaneIsometry e y) =
      costaArticleCharacter e *
        costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale y := by
  let c : ℝ := scale / ε
  let A := costaPhysicalHolePlaneIsometry e
  have hc : ε / Real.pi * c = scale / Real.pi := by
    dsimp [c]
    field_simp [ne_of_gt hε]
  have hsmul (z : ℂ) : (ε / Real.pi) • (c • z) = (scale / Real.pi) • z := by
    rw [smul_smul, hc]
  have hAmap : A (c • y) = c • A y := map_smul A c y
  have hyε : omega + (ε / Real.pi) • (c • y) ∈
      costaPhysicalHoleInteriorLift ε := by
    rw [hsmul]
    exact hy
  have hAyε : omega + (ε / Real.pi) • A (c • y) ∈
      costaPhysicalHoleInteriorLift ε := by
    rw [hAmap, hsmul]
    exact hAy
  have hphysical := costaPhysicalHoleRescaledJacobiReadout_article_action
    hHM ε hε α u hu e (c • y) hyε hAyε
  rw [hAmap] at hphysical
  have hscaleReadout (z : ℂ) :
      costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale z =
        (ε / scale) *
          costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (c • z) := by
    simp only [costaPhysicalHoleWeightScaleJacobiReadout,
      costaPhysicalHoleRescaledJacobiReadout]
    rw [hsmul z]
    field_simp [ne_of_gt hε, ne_of_gt hscale]
  calc
    costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale (A y) =
        (ε / scale) *
          costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (c • A y) :=
      hscaleReadout (A y)
    _ = (ε / scale) * (costaArticleCharacter e *
        costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (c • y)) := by
      rw [hphysical]
    _ = costaArticleCharacter e *
        ((ε / scale) * costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u (c • y)) := by
      ring
    _ = costaArticleCharacter e *
        costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale y := by
      rw [← hscaleReadout y]

/-- A uniform annular jet limit inherits the actual Costa character at an
independent observation scale. The source covariance is used only on the
eventual tail on which both points lie in the true moving domain. -/
theorem costaWeightScaleAnnularLimit_article_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (α : ℝ≥0)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM (ε n) (hε n) α)
    (F : ℕ → CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet)
    (L : CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => F (φ n)) atTop (𝓝 L))
    (hactual : ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus a b,
      F (φ n) y = costaWeightScaleActualJetField hHM α
        (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val) :
    ∀ e y, (L (costaRescaledAnnulusArticleAction e y)).1 =
      costaArticleCharacter e * (L y).1 := by
  obtain ⟨N, hvalid⟩ := costaWeightScaleHessian_actual_sequence_eventually_datum
    hHM a b ha hab ε scale hscalePos hscale hratio
  have htail : ∀ᶠ n in atTop, N ≤ φ n :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop N)
  have hlimAt (y : CostaRescaledAnnulus a b) :
      Tendsto (fun n => (F (φ n) y).1) atTop (𝓝 (L y).1) := by
    exact continuous_fst.continuousAt.tendsto.comp
      ((continuous_eval_const y).continuousAt.tendsto.comp hlim)
  intro e y
  let yA : CostaRescaledAnnulus a b := costaRescaledAnnulusArticleAction e y
  have hsourceCov : ∀ᶠ n in atTop,
      (F (φ n) yA).1 = costaArticleCharacter e * (F (φ n) y).1 := by
    filter_upwards [hactual, htail] with n hnActual hnTail
    have hdata := hvalid (φ n) hnTail
    have hinside := hdata.2.2 y
    have hinsideA := hdata.2.2 yA
    have hcov := costaPhysicalHoleWeightScaleJacobiReadout_article_action
      hHM (ε (φ n)) (hε (φ n)) α (u (φ n)) (hequiv (φ n))
      (scale (φ n)) (hscalePos (φ n)) e y.val hinside
      (by simpa [yA, costaRescaledAnnulusArticleAction] using hinsideA)
    rw [hnActual yA, hnActual y]
    change costaPhysicalHoleWeightScaleJacobiReadout hHM (ε (φ n))
      (hε (φ n)) α (u (φ n)) (scale (φ n))
      (costaPhysicalHolePlaneIsometry e y.val) = _
    exact hcov
  have hleft := hlimAt yA
  have hright : Tendsto (fun n => costaArticleCharacter e * (F (φ n) y).1)
      atTop (𝓝 (costaArticleCharacter e * (L y).1)) :=
    tendsto_const_nhds.mul (hlimAt y)
  exact tendsto_nhds_unique (hleft.congr' hsourceCov) hright

/-- Inner radii decreasing to zero for an exhaustion of the punctured plane. -/
def costaRescaledPuncturedAnnulusInner (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 2)

/-- Outer radii increasing to infinity for an exhaustion of the punctured
plane. -/
def costaRescaledPuncturedAnnulusOuter (m : ℕ) : ℝ := (m : ℝ) + 2

theorem costaRescaledPuncturedAnnulusInner_pos (m : ℕ) :
    0 < costaRescaledPuncturedAnnulusInner m := by
  dsimp [costaRescaledPuncturedAnnulusInner]
  positivity

theorem costaRescaledPuncturedAnnulusInner_le_outer (m : ℕ) :
    costaRescaledPuncturedAnnulusInner m ≤ costaRescaledPuncturedAnnulusOuter m := by
  dsimp [costaRescaledPuncturedAnnulusInner, costaRescaledPuncturedAnnulusOuter]
  have hm : 0 < (m : ℝ) + 2 := by positivity
  have hinv : 1 / ((m : ℝ) + 2) ≤ 1 := by
    apply (div_le_iff₀ hm).2
    have hmnonneg : 0 ≤ (m : ℝ) := by positivity
    linarith
  linarith

theorem costaRescaledPuncturedAnnulusInner_antitone {i j : ℕ} (hij : i ≤ j) :
    costaRescaledPuncturedAnnulusInner j ≤ costaRescaledPuncturedAnnulusInner i := by
  rw [costaRescaledPuncturedAnnulusInner, costaRescaledPuncturedAnnulusInner]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 2)
    (by positivity : (0 : ℝ) < (i : ℝ) + 2)).2
  have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith

theorem costaRescaledPuncturedAnnulusOuter_monotone {i j : ℕ} (hij : i ≤ j) :
    costaRescaledPuncturedAnnulusOuter i ≤ costaRescaledPuncturedAnnulusOuter j := by
  dsimp [costaRescaledPuncturedAnnulusOuter]
  have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith


/-- Every nonzero point lies in the open interior of one ring of the
punctured-plane exhaustion. -/
theorem costaRescaledPuncturedAnnuli_cover_open (z : ℂ) (hz : z ≠ 0) :
    ∃ m : ℕ,
      costaRescaledPuncturedAnnulusInner m < ‖z‖ ∧
        ‖z‖ < costaRescaledPuncturedAnnulusOuter m := by
  let r : ℝ := ‖z‖
  have hr : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr hz
  obtain ⟨m, hm⟩ := exists_nat_gt (max r (1 / r))
  have hmr : r < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hmrecip : 1 / r < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hproduct : 1 < ((m : ℝ) + 2) * r := by
    have hproduct' : 1 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hmrecip
    nlinarith [hr, hproduct']
  have hdenom : 0 < (m : ℝ) + 2 := by positivity
  refine ⟨m, ?_, ?_⟩
  · dsimp [r, costaRescaledPuncturedAnnulusInner]
    exact (div_lt_iff₀ hdenom).2 (by nlinarith [hproduct])
  · dsimp [r, costaRescaledPuncturedAnnulusOuter]
    linarith

/-- A chosen ring index containing a given nonzero point. -/
noncomputable def costaRescaledPuncturedAnnulusIndex
    (z : {z : ℂ // z ≠ 0}) : ℕ :=
  Classical.choose (costaRescaledPuncturedAnnuli_cover_open z.1 z.2)

/-- The chosen punctured-plane ring contains the point in its open interior. -/
theorem costaRescaledPuncturedAnnulusIndex_bounds
    (z : {z : ℂ // z ≠ 0}) :
    costaRescaledPuncturedAnnulusInner (costaRescaledPuncturedAnnulusIndex z) < ‖z.1‖ ∧
      ‖z.1‖ < costaRescaledPuncturedAnnulusOuter
        (costaRescaledPuncturedAnnulusIndex z) :=
  Classical.choose_spec (costaRescaledPuncturedAnnuli_cover_open z.1 z.2)

/-- The compatible annular value limits define one value at each point of the
punctured plane. -/
noncomputable def costaWeightScalePuncturedLimitValue
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (z : {z : ℂ // z ≠ 0}) : ℝ :=
  (L (costaRescaledPuncturedAnnulusIndex z)
    ⟨z.1, ⟨le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).2⟩⟩).1

/-- The compatible annular jet limits define their gradient on the punctured
plane. -/
noncomputable def costaWeightScalePuncturedLimitGradient
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (z : {z : ℂ // z ≠ 0}) : CostaRescaledGradientCLM :=
  (L (costaRescaledPuncturedAnnulusIndex z)
    ⟨z.1, ⟨le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).2⟩⟩).2.1

/-- The compatible annular jet limits define their Hessian on the punctured
plane. -/
noncomputable def costaWeightScalePuncturedLimitHessian
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (z : {z : ℂ // z ≠ 0}) : CostaRescaledHessianCLM :=
  (L (costaRescaledPuncturedAnnulusIndex z)
    ⟨z.1, ⟨le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).2⟩⟩).2.2

/-- Nested annular limits agree at points shared by their carriers. -/
theorem costaWeightScalePuncturedAnnularJetValues_agree
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y))
    {i j : ℕ} (yi : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i))
    (yj : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner j)
      (costaRescaledPuncturedAnnulusOuter j))
    (hval : yi.1 = yj.1) : (L i yi).1 = (L j yj).1 := by
  rcases le_total i j with hij | hji
  · have h := congrArg (fun q : CostaWeightScaleJet => q.1) (hcompat i j hij yi)
    have hinc : costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) yi = yj :=
      Subtype.ext hval
    rw [hinc] at h
    exact h
  · have h := congrArg (fun q : CostaWeightScaleJet => q.1) (hcompat j i hji yj)
    have hinc : costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hji)
        (costaRescaledPuncturedAnnulusOuter_monotone hji) yj = yi :=
      Subtype.ext hval.symm
    rw [hinc] at h
    exact h.symm

/-- Nested annular limits agree as full value-gradient-Hessian jets at shared
points. -/
theorem costaWeightScalePuncturedAnnularJets_agree
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y))
    {i j : ℕ} (yi : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i))
    (yj : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner j)
      (costaRescaledPuncturedAnnulusOuter j))
    (hval : yi.1 = yj.1) : L i yi = L j yj := by
  rcases le_total i j with hij | hji
  · have h := hcompat i j hij yi
    have hinc : costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) yi = yj :=
      Subtype.ext hval
    rw [hinc] at h
    exact h
  · have h := hcompat j i hji yj
    have hinc : costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hji)
        (costaRescaledPuncturedAnnulusOuter_monotone hji) yj = yi :=
      Subtype.ext hval.symm
    rw [hinc] at h
    exact h.symm

/-- On every open ring, the glued value is exactly the corresponding local
annular limit. This is independent of which covering ring was selected. -/
theorem costaWeightScalePuncturedLimitValue_eq_on_annulus
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y))
    (i : ℕ) (z : {z : ℂ // z ≠ 0})
    (hinner : costaRescaledPuncturedAnnulusInner i < ‖z.1‖)
    (houter : ‖z.1‖ < costaRescaledPuncturedAnnulusOuter i) :
    costaWeightScalePuncturedLimitValue L z =
      (L i ⟨z.1, ⟨le_of_lt hinner, le_of_lt houter⟩⟩).1 := by
  let k := costaRescaledPuncturedAnnulusIndex z
  let yk : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner k)
      (costaRescaledPuncturedAnnulusOuter k) :=
    ⟨z.1, ⟨le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).2⟩⟩
  let yi : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hinner, le_of_lt houter⟩⟩
  change (L k yk).1 = (L i yi).1
  exact costaWeightScalePuncturedAnnularJetValues_agree L hcompat yk yi rfl

/-- Ringwise article covariance passes through the compatible punctured-plane
gluing. The same ring contains a point and its orthogonal article image. -/
theorem costaWeightScalePuncturedLimitValue_article_action
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y))
    (hannular : ∀ i e y,
      (L i (costaRescaledAnnulusArticleAction e y)).1 =
        costaArticleCharacter e * (L i y).1) :
    ∀ e (z : {z : ℂ // z ≠ 0}),
      costaWeightScalePuncturedLimitValue L
        ⟨costaPhysicalHolePlaneIsometry e z.1, by
          intro hz
          apply z.2
          apply (costaPhysicalHolePlaneIsometry e).injective
          simpa using hz⟩ =
      costaArticleCharacter e * costaWeightScalePuncturedLimitValue L z := by
  intro e z
  let i := costaRescaledPuncturedAnnulusIndex z
  let hz := costaRescaledPuncturedAnnulusIndex_bounds z
  let Az := costaPhysicalHolePlaneIsometry e z.1
  have hAzBounds :
      costaRescaledPuncturedAnnulusInner i < ‖Az‖ ∧
        ‖Az‖ < costaRescaledPuncturedAnnulusOuter i := by
    simpa only [Az, (costaPhysicalHolePlaneIsometry e).norm_map] using hz
  have hAzne : Az ≠ 0 := by
    intro hzero
    apply z.2
    apply (costaPhysicalHolePlaneIsometry e).injective
    change costaPhysicalHolePlaneIsometry e z.1 = 0 at hzero
    simpa using hzero
  let y : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hz.1, le_of_lt hz.2⟩⟩
  let yA : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) :=
    ⟨Az, ⟨le_of_lt hAzBounds.1, le_of_lt hAzBounds.2⟩⟩
  have hlocal : (L i yA).1 = costaArticleCharacter e * (L i y).1 := by
    have h := hannular i e y
    have hsub : costaRescaledAnnulusArticleAction e y = yA := by
      apply Subtype.ext
      rfl
    simpa [hsub] using h
  have hglueA := costaWeightScalePuncturedLimitValue_eq_on_annulus
    L hcompat i ⟨Az, hAzne⟩ hAzBounds.1 hAzBounds.2
  have hglue := costaWeightScalePuncturedLimitValue_eq_on_annulus
    L hcompat i z hz.1 hz.2
  calc
    costaWeightScalePuncturedLimitValue L
        ⟨costaPhysicalHolePlaneIsometry e z.1, by
          intro hz
          apply z.2
          apply (costaPhysicalHolePlaneIsometry e).injective
          simpa using hz⟩ = (L i yA).1 := by
        simpa [Az, yA] using hglueA
    _ = costaArticleCharacter e * (L i y).1 := hlocal
    _ = costaArticleCharacter e * costaWeightScalePuncturedLimitValue L z := by
        rw [← hglue]

/-- The glued gradient is exactly the local annular gradient on every open
ring. -/
theorem costaWeightScalePuncturedLimitGradient_eq_on_annulus
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y))
    (i : ℕ) (z : {z : ℂ // z ≠ 0})
    (hinner : costaRescaledPuncturedAnnulusInner i < ‖z.1‖)
    (houter : ‖z.1‖ < costaRescaledPuncturedAnnulusOuter i) :
    costaWeightScalePuncturedLimitGradient L z =
      (L i ⟨z.1, ⟨le_of_lt hinner, le_of_lt houter⟩⟩).2.1 := by
  let k := costaRescaledPuncturedAnnulusIndex z
  let yk : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner k)
      (costaRescaledPuncturedAnnulusOuter k) :=
    ⟨z.1, ⟨le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).2⟩⟩
  let yi : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hinner, le_of_lt houter⟩⟩
  change (L k yk).2.1 = (L i yi).2.1
  exact congrArg (fun q : CostaWeightScaleJet => q.2.1)
    (costaWeightScalePuncturedAnnularJets_agree L hcompat yk yi rfl)

/-- The glued Hessian is exactly the local annular Hessian on every open
ring. -/
theorem costaWeightScalePuncturedLimitHessian_eq_on_annulus
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y))
    (i : ℕ) (z : {z : ℂ // z ≠ 0})
    (hinner : costaRescaledPuncturedAnnulusInner i < ‖z.1‖)
    (houter : ‖z.1‖ < costaRescaledPuncturedAnnulusOuter i) :
    costaWeightScalePuncturedLimitHessian L z =
      (L i ⟨z.1, ⟨le_of_lt hinner, le_of_lt houter⟩⟩).2.2 := by
  let k := costaRescaledPuncturedAnnulusIndex z
  let yk : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner k)
      (costaRescaledPuncturedAnnulusOuter k) :=
    ⟨z.1, ⟨le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledPuncturedAnnulusIndex_bounds z).2⟩⟩
  let yi : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hinner, le_of_lt houter⟩⟩
  change (L k yk).2.2 = (L i yi).2.2
  exact congrArg (fun q : CostaWeightScaleJet => q.2.2)
    (costaWeightScalePuncturedAnnularJets_agree L hcompat yk yi rfl)

/-- The compatible punctured-plane value limits are harmonic once their local
annular value-gradient-Hessian identities and local Laplacian equations hold.
This is a gluing theorem: all differential hypotheses remain on open rings
where the actual-source diagonal supplied them. -/
theorem costaWeightScalePuncturedLimitValue_harmonicOnNhd
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y))
    (hvalueDerivative : ∀ i x,
      costaRescaledPuncturedAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
      HasFDerivAt
        (costaWeightScaleJetLimitValue
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i))
        (costaWeightScaleJetLimitGradient
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i) x) x)
    (hgradientDerivative : ∀ i x,
      costaRescaledPuncturedAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
      HasFDerivAt
        (costaWeightScaleJetLimitGradient
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i))
        (costaWeightScaleJetLimitHessian
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i) x) x)
    (hlaplacian : ∀ i x,
      costaRescaledPuncturedAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
      Δ (costaWeightScaleJetLimitValue
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) (L i)) x = 0) :
    HarmonicOnNhd
      (fun w : ℂ => if hw : w ≠ 0 then
        costaWeightScalePuncturedLimitValue L ⟨w, hw⟩ else 0)
      ({0}ᶜ : Set ℂ) := by
  intro x hx
  have hx0 : x ≠ 0 := by simpa using hx
  let f : ℂ → ℝ := fun w => if hw : w ≠ 0 then
    costaWeightScalePuncturedLimitValue L ⟨w, hw⟩ else 0
  let g : ℂ → CostaRescaledGradientCLM := fun w => if hw : w ≠ 0 then
    costaWeightScalePuncturedLimitGradient L ⟨w, hw⟩ else 0
  let H : ℂ → CostaRescaledHessianCLM := fun w => if hw : w ≠ 0 then
    costaWeightScalePuncturedLimitHessian L ⟨w, hw⟩ else 0
  let xpunctured : {z : ℂ // z ≠ 0} := ⟨x, hx0⟩
  let i := costaRescaledPuncturedAnnulusIndex xpunctured
  let a := costaRescaledPuncturedAnnulusInner i
  let b := costaRescaledPuncturedAnnulusOuter i
  let U : Set ℂ := {w | a < ‖w‖ ∧ ‖w‖ < b}
  have hindex := costaRescaledPuncturedAnnulusIndex_bounds xpunctured
  have hxU : x ∈ U := hindex
  have ha : 0 < a := by
    dsimp [a, i]
    exact costaRescaledPuncturedAnnulusInner_pos _
  have hUopen : IsOpen U := by
    dsimp [U]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let ψ : U → CostaRescaledAnnulus a b := fun w =>
    ⟨w.val, ⟨le_of_lt w.property.1, le_of_lt w.property.2⟩⟩
  have hψ : Continuous ψ := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  have hlocalValue (w : U) :
      f w.val = costaWeightScaleJetLimitValue a b (L i) w.val := by
    have hw0 : w.val ≠ 0 := norm_pos_iff.mp (lt_trans ha w.property.1)
    have hglue := costaWeightScalePuncturedLimitValue_eq_on_annulus
      L hcompat i ⟨w.val, hw0⟩ w.property.1 w.property.2
    have hlocal : costaWeightScaleJetLimitValue a b (L i) w.val =
        (L i (ψ w)).1 := by
      simp [costaWeightScaleJetLimitValue, ψ, a, b, w.property.1.le,
        w.property.2.le]
    calc
      f w.val = costaWeightScalePuncturedLimitValue L ⟨w.val, hw0⟩ := by
        simp [f, hw0]
      _ = (L i (ψ w)).1 := by simpa [ψ] using hglue
      _ = costaWeightScaleJetLimitValue a b (L i) w.val := hlocal.symm
  have hlocalGradient (w : U) :
      g w.val = costaWeightScaleJetLimitGradient a b (L i) w.val := by
    have hw0 : w.val ≠ 0 := norm_pos_iff.mp (lt_trans ha w.property.1)
    have hglue := costaWeightScalePuncturedLimitGradient_eq_on_annulus
      L hcompat i ⟨w.val, hw0⟩ w.property.1 w.property.2
    have hlocal : costaWeightScaleJetLimitGradient a b (L i) w.val =
        (L i (ψ w)).2.1 := by
      simp [costaWeightScaleJetLimitGradient, ψ, a, b, w.property.1.le,
        w.property.2.le]
    calc
      g w.val = costaWeightScalePuncturedLimitGradient L ⟨w.val, hw0⟩ := by
        simp [g, hw0]
      _ = (L i (ψ w)).2.1 := by simpa [ψ] using hglue
      _ = costaWeightScaleJetLimitGradient a b (L i) w.val := hlocal.symm
  have hlocalHessian (w : U) :
      H w.val = costaWeightScaleJetLimitHessian a b (L i) w.val := by
    have hw0 : w.val ≠ 0 := norm_pos_iff.mp (lt_trans ha w.property.1)
    have hglue := costaWeightScalePuncturedLimitHessian_eq_on_annulus
      L hcompat i ⟨w.val, hw0⟩ w.property.1 w.property.2
    have hlocal : costaWeightScaleJetLimitHessian a b (L i) w.val =
        (L i (ψ w)).2.2 := by
      simp [costaWeightScaleJetLimitHessian, ψ, a, b, w.property.1.le,
        w.property.2.le]
    calc
      H w.val = costaWeightScalePuncturedLimitHessian L ⟨w.val, hw0⟩ := by
        simp [H, hw0]
      _ = (L i (ψ w)).2.2 := by simpa [ψ] using hglue
      _ = costaWeightScaleJetLimitHessian a b (L i) w.val := hlocal.symm
  have hHcontinuousOn : ContinuousOn H U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun w : U => (L i (ψ w)).2.2) := by
      fun_prop
    apply hcont.congr
    intro w
    have hlocal : costaWeightScaleJetLimitHessian a b (L i) w.val =
        (L i (ψ w)).2.2 := by
      simp [costaWeightScaleJetLimitHessian, ψ, a, b, w.property.1.le,
        w.property.2.le]
    calc
      (L i (ψ w)).2.2 = costaWeightScaleJetLimitHessian a b (L i) w.val :=
        hlocal.symm
      _ = H w.val := (hlocalHessian w).symm
  have hgradC1 : ContDiffAt ℝ 1 g x := by
    rw [contDiffAt_one_iff]
    refine ⟨H, U, hUopen.mem_nhds hxU, hHcontinuousOn, ?_⟩
    intro w hw
    have hlocalD := hgradientDerivative i w hw.1 hw.2
    have hevent : g =ᶠ[𝓝 w] fun y =>
        costaWeightScaleJetLimitGradient a b (L i) y := by
      filter_upwards [hUopen.mem_nhds hw] with y hy
      exact hlocalGradient ⟨y, hy⟩
    have hD := hlocalD.congr_of_eventuallyEq hevent
    rw [hlocalHessian ⟨w, hw⟩]
    exact hD
  have hfC2 : ContDiffAt ℝ 2 f x := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
    refine ⟨g, ?_, hgradC1⟩
    refine ⟨U, hUopen.mem_nhds hxU, ?_⟩
    intro w hw
    have hlocalD := hvalueDerivative i w hw.1 hw.2
    have hevent : f =ᶠ[𝓝 w] fun y =>
        costaWeightScaleJetLimitValue a b (L i) y := by
      filter_upwards [hUopen.mem_nhds hw] with y hy
      exact hlocalValue ⟨y, hy⟩
    have hD := hlocalD.congr_of_eventuallyEq hevent
    rw [hlocalGradient ⟨w, hw⟩]
    exact hD
  have hEq : f =ᶠ[𝓝 x] fun w => costaWeightScaleJetLimitValue a b (L i) w := by
    filter_upwards [hUopen.mem_nhds hxU] with w hw
    exact hlocalValue ⟨w, hw⟩
  have hlocalΔ : (fun w => Δ (costaWeightScaleJetLimitValue a b (L i)) w) =ᶠ[𝓝 x]
      fun _ => 0 := by
    filter_upwards [hUopen.mem_nhds hxU] with w hw
    exact hlaplacian i w hw.1 hw.2
  have hΔ : Δ f =ᶠ[𝓝 x] 0 :=
    (laplacian_congr_nhds hEq).trans hlocalΔ
  exact ⟨hfC2, hΔ⟩

/-- The glued punctured-plane value inherits the linear-growth estimate of
the actual normalized sources. On each fixed ring, eventual moving-domain
inclusion and the actual saddle-weight bound control the rescaled source; the
uniform annular limit passes that bound to the glued field. -/
theorem costaWeightScalePuncturedLimitValue_norm_le_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (F : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hlim : ∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (L i)))
    (hactual : ∀ i, ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i),
      F i (φ n) y = costaWeightScaleActualJetField hHM α
        (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledPuncturedAnnulusInner_antitone hij)
        (costaRescaledPuncturedAnnulusOuter_monotone hij) y)) :
    ∀ z : {z : ℂ // z ≠ 0},
      |costaWeightScalePuncturedLimitValue L z| ≤ (3 / 2 : ℝ) * ‖z.1‖ := by
  intro z
  let i := costaRescaledPuncturedAnnulusIndex z
  have hi := costaRescaledPuncturedAnnulusIndex_bounds z
  let y : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩
  obtain ⟨Ndomain, hvalid⟩ :=
    costaWeightScaleHessian_actual_sequence_eventually_datum hHM
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i)
      (costaRescaledPuncturedAnnulusInner_pos i)
      (costaRescaledPuncturedAnnulusInner_le_outer i)
      ε scale hscalePos hscale hratio
  have hφdomain : ∀ᶠ n in atTop, Ndomain ≤ φ n :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop Ndomain)
  have hfamilyBound : ∀ᶠ n in atTop,
      |(F i (φ n) y).1| ≤ (3 / 2 : ℝ) * ‖z.1‖ := by
    filter_upwards [hφdomain, hactual i] with n hnDomain hnActual
    have hdatum := hvalid (φ n) hnDomain
    have hinside := hdatum.2.2 y
    have hscaleLocal : scale (φ n) * ‖z.1‖ ≤ costaArticleScaleRadius hHM := by
      calc
        scale (φ n) * ‖z.1‖ ≤ scale (φ n) * costaRescaledPuncturedAnnulusOuter i :=
          mul_le_mul_of_nonneg_left y.property.2 (hscalePos (φ n)).le
        _ ≤ costaArticleScaleRadius hHM := hdatum.2.1
    have hsource := costaPhysicalHoleWeightScaleJacobiReadout_norm_le_local
      hHM (ε (φ n)) (hε (φ n)) α (u (φ n)) (scale (φ n))
      (hscalePos (φ n)) z.1 hinside hscaleLocal
    have hsourceAbs :
        |costaPhysicalHoleWeightScaleJacobiReadout hHM
            (ε (φ n)) (hε (φ n)) α (u (φ n)) (scale (φ n)) z.1| ≤
          (3 / 2 : ℝ) * ‖z.1‖ := by
      calc
        |costaPhysicalHoleWeightScaleJacobiReadout hHM
            (ε (φ n)) (hε (φ n)) α (u (φ n)) (scale (φ n)) z.1| =
              ‖costaPhysicalHoleWeightScaleJacobiReadout hHM
                (ε (φ n)) (hε (φ n)) α (u (φ n)) (scale (φ n)) z.1‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ (3 / 2 : ℝ) * ‖z.1‖ * ‖u (φ n)‖ := hsource
        _ ≤ (3 / 2 : ℝ) * ‖z.1‖ * 1 :=
          mul_le_mul_of_nonneg_left (hu (φ n)) (by positivity)
        _ = (3 / 2 : ℝ) * ‖z.1‖ := by ring
    calc
      |(F i (φ n) y).1| =
          |(costaWeightScaleActualJetField hHM α
            (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) z.1).1| := by
              rw [hnActual y]
      _ = |costaPhysicalHoleWeightScaleJacobiReadout hHM
            (ε (φ n)) (hε (φ n)) α (u (φ n)) (scale (φ n)) z.1| := by
              rfl
      _ ≤ (3 / 2 : ℝ) * ‖z.1‖ := hsourceAbs
  have hpointJet : Tendsto (fun n => F i (φ n) y) atTop (𝓝 (L i y)) :=
    (continuous_eval_const y).continuousAt.tendsto.comp (hlim i)
  have hpoint : Tendsto (fun n => (F i (φ n) y).1) atTop (𝓝 ((L i y).1)) :=
    continuous_fst.continuousAt.tendsto.comp hpointJet
  have habs : Tendsto (fun n => |(F i (φ n) y).1|) atTop (𝓝 |(L i y).1|) :=
    continuous_abs.continuousAt.tendsto.comp hpoint
  have hlimitBound := isClosed_Iic.mem_of_tendsto habs hfamilyBound
  rw [costaWeightScalePuncturedLimitValue_eq_on_annulus L hcompat i z hi.1 hi.2]
  change |(L i y).1| ≤ (3 / 2 : ℝ) * ‖z.1‖
  exact hlimitBound

/-- The normalized actual-source sequence admits one synchronized
value-gradient-Hessian diagonal on every ring of the punctured-plane
exhaustion. The scale, hole radius, chart, and moving-domain hypotheses remain
those of the actual Costa sources. -/
theorem costaWeightScalePuncturedJet_exists_diagonal_subsequence
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ))
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ F : ∀ i, ℕ → CostaRescaledAnnulus
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet,
      ∃ L : ∀ i, CostaRescaledAnnulus
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet,
        (∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (L i))) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i),
          F i (φ n) y = costaWeightScaleActualJetField hHM α
            (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val) ∧
        (∀ i x, costaRescaledPuncturedAnnulusInner i < ‖x‖ →
          ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
          HasFDerivAt
            (costaWeightScaleJetLimitValue
              (costaRescaledPuncturedAnnulusInner i)
              (costaRescaledPuncturedAnnulusOuter i) (L i))
            (costaWeightScaleJetLimitGradient
              (costaRescaledPuncturedAnnulusInner i)
              (costaRescaledPuncturedAnnulusOuter i) (L i) x) x) ∧
        (∀ i x, costaRescaledPuncturedAnnulusInner i < ‖x‖ →
          ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
          HasFDerivAt
            (costaWeightScaleJetLimitGradient
              (costaRescaledPuncturedAnnulusInner i)
              (costaRescaledPuncturedAnnulusOuter i) (L i))
            (costaWeightScaleJetLimitHessian
              (costaRescaledPuncturedAnnulusInner i)
              (costaRescaledPuncturedAnnulusOuter i) (L i) x) x) ∧
        (∀ i j (hij : i ≤ j) y,
          L i y = L j (costaRescaledAnnulusInclusion
            (costaRescaledPuncturedAnnulusInner_antitone hij)
            (costaRescaledPuncturedAnnulusOuter_monotone hij) y)) := by
  let a := costaRescaledPuncturedAnnulusInner
  let b := costaRescaledPuncturedAnnulusOuter
  have ha (i : ℕ) : 0 < a i := by
    simpa [a] using costaRescaledPuncturedAnnulusInner_pos i
  have hab (i : ℕ) : a i ≤ b i := by
    simpa [a, b] using costaRescaledPuncturedAnnulusInner_le_outer i
  have hinner (i j : ℕ) (hij : i ≤ j) : a j ≤ a i := by
    simpa [a] using costaRescaledPuncturedAnnulusInner_antitone hij
  have houter (i j : ℕ) (hij : i ≤ j) : b i ≤ b j := by
    simpa [b] using costaRescaledPuncturedAnnulusOuter_monotone hij
  simpa [a, b] using
    costaWeightScaleJet_exists_diagonal_subsequence_on_nested_annuli
      hHM a b ha hab hinner houter α hα ε scale hε hscalePos hscale hratio u hu

/-- If the actual weighted Jacobi residual tends to zero, the compatible
punctured-plane diagonal has harmonic value limits on every open ring of the
punctured exhaustion. -/
theorem costaWeightScalePuncturedJet_limits_harmonic_on_annuli
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : α ≤ 1)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscalePos : ∀ n, 0 < scale n)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (u n)‖)
      atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (F : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hlim : ∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (L i)))
    (hactual : ∀ i, ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i),
      F i (φ n) y = costaWeightScaleActualJetField hHM α
        (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val)
    (hvalueDerivative : ∀ i x,
      costaRescaledPuncturedAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
      HasFDerivAt
        (costaWeightScaleJetLimitValue
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i))
        (costaWeightScaleJetLimitGradient
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i) x) x)
    (hgradientDerivative : ∀ i x,
      costaRescaledPuncturedAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
      HasFDerivAt
        (costaWeightScaleJetLimitGradient
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i))
        (costaWeightScaleJetLimitHessian
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i) (L i) x) x) :
    ∀ i x, costaRescaledPuncturedAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledPuncturedAnnulusOuter i →
      Δ (costaWeightScaleJetLimitValue
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) (L i)) x = 0 := by
  intro i x hxa hxb
  let a := costaRescaledPuncturedAnnulusInner i
  let b := costaRescaledPuncturedAnnulusOuter i
  have ha : 0 < a := by
    simpa [a] using costaRescaledPuncturedAnnulusInner_pos i
  have hab : a ≤ b := by
    simpa [a, b] using costaRescaledPuncturedAnnulusInner_le_outer i
  obtain ⟨Ndomain, hvalid⟩ :=
    costaWeightScaleHessian_actual_sequence_eventually_datum
      hHM a b ha hab ε scale hscalePos hscale hratio
  obtain ⟨Nactual, hactualTail⟩ := Filter.eventually_atTop.mp (hactual i)
  have hφdomain : ∀ᶠ k in atTop, Ndomain ≤ φ k :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop Ndomain)
  obtain ⟨Kdomain, hKdomain⟩ := Filter.eventually_atTop.mp hφdomain
  let K := max Kdomain Nactual
  have hadd : Tendsto (fun n : ℕ => n + K) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  have hφshift : Tendsto (fun n : ℕ => φ (n + K)) atTop atTop :=
    hφ.tendsto_atTop.comp hadd
  let ε' : ℕ → ℝ := fun n => ε (φ (n + K))
  let scale' : ℕ → ℝ := fun n => scale (φ (n + K))
  let u' : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε' n)
      (hε (φ (n + K))) α := fun n => u (φ (n + K))
  let F' : ℕ → CostaRescaledAnnulus a b →ᵇ CostaWeightScaleJet :=
    fun n => F i (φ (n + K))
  have hε' (n : ℕ) : 0 < ε' n := hε (φ (n + K))
  have hscalePos' (n : ℕ) : 0 < scale' n := hscalePos (φ (n + K))
  have hερ' (n : ℕ) : ε' n < costaWeightedSourceValueHolderRadius hHM :=
    hερ (φ (n + K))
  have hscale' : Tendsto scale' atTop (𝓝 0) := by
    change Tendsto (fun n => scale (φ (n + K))) atTop (𝓝 0)
    exact hscale.comp hφshift
  have hY' : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε' n) (hε' n) (hερ' n) α hα (u' n)‖)
      atTop (𝓝 0) := by
    change Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε (φ (n + K)))
        (hε (φ (n + K))) (hερ (φ (n + K))) α hα (u (φ (n + K)))‖)
      atTop (𝓝 0)
    exact hY.comp hφshift
  have hlim' : Tendsto F' atTop (𝓝 (L i)) := by
    change Tendsto (fun n => F i (φ (n + K))) atTop (𝓝 (L i))
    exact (hlim i).comp hadd
  have hactual' : ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus a b,
      F' n y = costaWeightScaleActualJetField hHM α
        (ε' n) (hε' n) (u' n) (scale' n) y.val := by
    filter_upwards [] with n
    intro y
    have hn : Nactual ≤ n + K := le_trans (le_max_right Kdomain Nactual) (by omega)
    simpa [F', ε', u', scale'] using hactualTail (n + K) hn y
  have hvalid' (n : ℕ) : Ndomain ≤ φ (n + K) :=
    hKdomain (n + K) (by omega)
  have hchart' (n : ℕ) : scale' n * b ≤ costaArticleScaleRadius hHM :=
    (hvalid (φ (n + K)) (hvalid' n)).2.1
  have hmoving' (n : ℕ) (y : CostaRescaledAnnulus a b) :
      omega + (scale' n / Real.pi) • y.val ∈ costaPhysicalHoleInteriorLift (ε' n) := by
    simpa [scale', ε'] using (hvalid (φ (n + K)) (hvalid' n)).2.2 y
  have hharmonic := costaWeightScaleJet_limit_harmonic_on_open_annulus
    hHM a b ha α hα ε' scale' hε' hscalePos' hερ' hscale' u' F' (L i)
    hlim' hactual' hmoving' hchart' hY'
    (fun z hza hzb => hvalueDerivative i z (by simpa [a] using hza)
      (by simpa [b] using hzb))
    (fun z hza hzb => hgradientDerivative i z (by simpa [a] using hza)
      (by simpa [b] using hzb))
  exact hharmonic x (by simpa [a] using hxa) (by simpa [b] using hxb)

/-- The actual normalized Costa sources yield one punctured-plane diagonal
whose glued value is harmonic when their weighted Jacobi residual tends to
zero. The subsequence, annular source identification, and compatibility are
returned explicitly. -/
theorem costaWeightScalePuncturedJet_exists_harmonic_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (hαle : α ≤ 1)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscalePos : ∀ n, 0 < scale n)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hαle (u n)‖)
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ F : ∀ i, ℕ → CostaRescaledAnnulus
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet,
      ∃ L : ∀ i, CostaRescaledAnnulus
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet,
        (∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (L i))) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i),
          F i (φ n) y = costaWeightScaleActualJetField hHM α
            (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val) ∧
        (∀ i j (hij : i ≤ j) y,
          L i y = L j (costaRescaledAnnulusInclusion
            (costaRescaledPuncturedAnnulusInner_antitone hij)
            (costaRescaledPuncturedAnnulusOuter_monotone hij) y)) ∧
        HarmonicOnNhd
          (fun z : ℂ => if hz : z ≠ 0 then
            costaWeightScalePuncturedLimitValue L ⟨z, hz⟩ else 0)
          ({0}ᶜ : Set ℂ) ∧
        (∀ z : {z : ℂ // z ≠ 0},
          |costaWeightScalePuncturedLimitValue L z| ≤ (3 / 2 : ℝ) * ‖z.1‖) ∧
        (∀ e (z : {z : ℂ // z ≠ 0}),
          costaWeightScalePuncturedLimitValue L
            ⟨costaPhysicalHolePlaneIsometry e z.1, by
              intro hz
              apply z.2
              apply (costaPhysicalHolePlaneIsometry e).injective
              simpa using hz⟩ =
            costaArticleCharacter e * costaWeightScalePuncturedLimitValue L z) := by
  obtain ⟨φ, hφ, F, L, hlim, hactual, hvalueDerivative,
      hgradientDerivative, hcompat⟩ :=
    costaWeightScalePuncturedJet_exists_diagonal_subsequence
      hHM α hα ε scale hε hscalePos hscale hratio u hu
  have hlaplacian := costaWeightScalePuncturedJet_limits_harmonic_on_annuli
    hHM α hαle ε scale hε hscalePos hερ hscale hratio u hY
    φ hφ F L hlim hactual hvalueDerivative hgradientDerivative
  refine ⟨φ, hφ, F, L, hlim, hactual, hcompat, ?_, ?_, ?_⟩
  · exact costaWeightScalePuncturedLimitValue_harmonicOnNhd
      L hcompat hvalueDerivative hgradientDerivative hlaplacian
  · exact costaWeightScalePuncturedLimitValue_norm_le_of_diagonal
      hHM α ε scale hε hscalePos hscale hratio u hu φ hφ F L
      hlim hactual hcompat
  · apply costaWeightScalePuncturedLimitValue_article_action L hcompat
    intro i e y
    let a := costaRescaledPuncturedAnnulusInner i
    let b := costaRescaledPuncturedAnnulusOuter i
    have ha : 0 < a := by simpa [a] using costaRescaledPuncturedAnnulusInner_pos i
    have hab : a ≤ b := by
      simpa [a, b] using costaRescaledPuncturedAnnulusInner_le_outer i
    exact costaWeightScaleAnnularLimit_article_action hHM a b ha hab α
      ε scale hε hscalePos hscale hratio u hequiv (F i) (L i) φ hφ
      (hlim i) (hactual i) e y

end SteklovLean.Costa
