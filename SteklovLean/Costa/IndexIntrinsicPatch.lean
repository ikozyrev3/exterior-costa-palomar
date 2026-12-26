module

public import SteklovLean.Costa.CostaIndexChartMeasure
public import SteklovLean.Costa.CostaIndexSourceChartEnergy
public import SteklovLean.Costa.IndexDirichletLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter MeasureTheory Manifold Set
open scoped Topology ENNReal

local notation "J" => 𝓘(ℝ, ℂ)

/-- A single injective Costa chart counts each point of the compact patch once. -/
theorem costaIndex_nonneg_integral_chart (p : costaRegularTorusOpen)
    (K : Set ℂ) (hk : IsCompact K) (ht : K ⊆ (chartAt ℂ p).target)
    (F : costaRegularTorusOpen → ℝ) (hf : Continuous F) (hF : ∀ q, 0 ≤ F q)
    (G : ℂ → ℝ) (heq : ∀ z ∈ K, G z =
      costaConformalMetricFactor ((chartAt ℂ p).symm z) * F ((chartAt ℂ p).symm z)) :
    (∫ q in (chartAt ℂ p).symm '' K, F q ∂costaInducedAreaMeasure) =
      ∫ z in K, G z := by
  let e := chartAt ℂ p
  let V := e.symm '' K
  have hm : MeasurableSet V := (hk.image_of_continuousOn
    (e.symm.continuousOn.mono ht)).measurableSet
  have hv : V ⊆ e.source := image_subset_iff.mpr fun _ hz => e.symm.map_source (ht hz)
  have hc : ContinuousOn G K :=
    ((contMDiff_costaConformalMetricFactor.continuous.mul hf).comp_continuousOn
      (e.symm.continuousOn.mono ht)).congr heq
  have hnw : 0 ≤ᵐ[volume.restrict K] G := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    rw [heq z hz]
    exact mul_nonneg (costaConformalMetricFactor_pos _).le (hF _)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hF)
    hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnw (hc.aestronglyMeasurable hk.measurableSet)]
  congr 1
  let f := fun q => ENNReal.ofReal (F q)
  have h := costaInducedAreaMeasure_lintegral_chart p hm hv f
    (ENNReal.measurable_ofReal.comp hf.measurable)
  have hh : (Module.Basis.addHaar Complex.basisOneI : Measure ℂ) = volume := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  rw [hh] at h
  refine h.trans ?_
  let g := fun z => ENNReal.ofReal (G z)
  have ht' : K ⊆ (extChartAt J p).target := by simpa using ht
  have hi : (∫⁻ z in (extChartAt J p).target, K.indicator g z) = ∫⁻ z in K, g z := by
    rw [lintegral_indicator hk.measurableSet, Measure.restrict_restrict hk.measurableSet,
      inter_eq_left.mpr ht']
  refine Eq.trans ?_ hi
  apply setLIntegral_congr_fun (SteklovLean.measurableSet_extChartAt_target (I := J) p)
  intro z hz
  have he : z ∈ e.target := by simpa [e] using hz
  have hmem : e.symm z ∈ V ↔ z ∈ K := by
    constructor
    · rintro ⟨y, hy, hyz⟩
      exact e.symm.injOn (ht hy) he hyz ▸ hy
    · exact fun h => ⟨z,h,rfl⟩
  have hd := costaIndex_preferredChartDensity p (e.symm z) (e.symm.map_source he)
  have hr : extChartAt J p (e.symm z) = z := e.right_inv he
  rw [hr] at hd
  dsimp only
  rw [hd]
  change V.indicator f (e.symm z) * _ = _
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem (hmem.mpr hzK), indicator_of_mem hzK]
    unfold f g
    rw [heq z hzK, ENNReal.ofReal_mul (costaConformalMetricFactor_pos _).le, mul_comm]
  · rw [indicator_of_notMem (mt hmem.mp hzK), indicator_of_notMem hzK, zero_mul]

/-- A single injective Costa chart counts each point of the compact patch once. -/
theorem costaIndex_potential_weighted_integral_chart (p : costaRegularTorusOpen)
    (K : Set ℂ) (hk : IsCompact K) (ht : K ⊆ (chartAt ℂ p).target)
    (v : costaRegularTorusOpen → ℝ) (hvcont : Continuous v) :
    (∫ q in (chartAt ℂ p).symm '' K, costaSquaredSecondFundamentalForm q * v q ^ 2
      ∂costaInducedAreaMeasure) =
    ∫ z in K, costaCompactifiedPotential (costaTorusProjection z) * v ((chartAt ℂ p).symm z) ^ 2 := by
  apply costaIndex_nonneg_integral_chart p K hk ht _
    (continuous_costaSquaredSecondFundamentalForm.mul (hvcont.pow 2))
    (fun q => mul_nonneg (costaSquaredSecondFundamentalForm_nonneg q) (sq_nonneg (v q)))
  intro z hz
  rw [← costa_source_chart_inverse_projection p (ht hz),
    costaCompactifiedPotential_eq_geometric, mul_assoc]
  rfl

open Bundle
local instance localInstance_77adf336_1 : RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle
local instance localInstance_77adf336_2 : IsContinuousRiemannianBundle ℂ
    (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicContinuousRiemannianBundle

theorem costaIndex_dirichlet_integral_chart (p : costaRegularTorusOpen)
    (K : Set ℂ) (hk : IsCompact K) (ht : K ⊆ (chartAt ℂ p).target)
    (v : costaRegularTorusOpen → ℝ) (hv : ContMDiff J 𝓘(ℝ, ℝ) 1 v) :
    (∫ q in (chartAt ℂ p).symm '' K, SteklovLean.Pointwise.dfNorm J v q ^ 2
      ∂costaInducedAreaMeasure) =
    ∫ z in K, ‖fderiv ℝ (v ∘ (chartAt ℂ p).symm) z‖ ^ 2 := by
  apply costaIndex_nonneg_integral_chart p K hk ht _
    ((SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hv).pow 2)
    (fun _ => sq_nonneg _)
  intro z hz
  have h := costaIndex_grad_energy_density_eq_sourceChart p _
    ((chartAt ℂ p).symm.map_source (ht hz)) v hv
  rw [(chartAt ℂ p).right_inv (ht hz), SteklovLean.ContGrad.norm_grad, mul_comm] at h
  exact h.symm

theorem costaIndex_covector_components (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1)^2 + (L Complex.I)^2 := by
  have h := Complex.orthonormalBasisOneI.sum_sq_norm_inner_left
    ((InnerProductSpace.toDual ℝ ℂ).symm L)
  simpa [Fin.sum_univ_two, InnerProductSpace.toDual_symm_apply,
    Complex.orthonormalBasisOneI, Real.norm_eq_abs] using h.symm

theorem costaIndex_jacobi_integral_chart (p : costaRegularTorusOpen)
    (K : Set ℂ) (hk : IsCompact K) (ht : K ⊆ (chartAt ℂ p).target)
    (v : costaRegularTorusOpen → ℝ) (hv : ContMDiff J 𝓘(ℝ, ℝ) 1 v) :
    (∫ q in (chartAt ℂ p).symm '' K, costaSecondVariationDensity v q
      ∂costaInducedAreaMeasure) =
    ∫ z in K, ((fderiv ℝ (v ∘ (chartAt ℂ p).symm) z 1)^2 +
      (fderiv ℝ (v ∘ (chartAt ℂ p).symm) z Complex.I)^2 -
      costaCompactifiedPotential (costaTorusProjection z) * v ((chartAt ℂ p).symm z)^2) := by
  let := isFiniteMeasureOnCompacts_costaInducedAreaMeasure
  have hc := hk.image_of_continuousOn ((chartAt ℂ p).symm.continuousOn.mono ht)
  have hd : Continuous (fun q => SteklovLean.Pointwise.dfNorm J v q ^ 2) :=
    (SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hv).pow 2
  have hf : Continuous (fun q => costaSquaredSecondFundamentalForm q * v q^2) :=
    continuous_costaSquaredSecondFundamentalForm.mul (hv.continuous.pow 2)
  have hg : ContinuousOn (fun z => ‖fderiv ℝ (v ∘ (chartAt ℂ p).symm) z‖ ^ 2) K := by
    have h : ContDiffOn ℝ 1 (v ∘ (chartAt ℂ p).symm) (chartAt ℂ p).target :=
      contMDiffOn_iff_contDiffOn.mp (hv.comp_contMDiffOn
        ((contMDiffOn_costa_source_chart_symm p).of_le (by norm_num)))
    exact (((h.continuousOn_fderiv_of_isOpen (chartAt ℂ p).open_target
      (by norm_num)).mono ht).norm).pow 2
  have hw : ContinuousOn (fun z => costaCompactifiedPotential (costaTorusProjection z) *
      v ((chartAt ℂ p).symm z)^2) K :=
    (continuous_costaCompactifiedPotential.comp
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)).continuousOn.mul
      ((hv.continuous.comp_continuousOn ((chartAt ℂ p).symm.continuousOn.mono ht)).pow 2)
  unfold costaSecondVariationDensity
  rw [integral_sub (hd.continuousOn.integrableOn_compact hc)
    (hf.continuousOn.integrableOn_compact hc), costaIndex_dirichlet_integral_chart p K hk ht v hv,
    costaIndex_potential_weighted_integral_chart p K hk ht v hv.continuous,
    ← integral_sub (hg.integrableOn_compact hk) (hw.integrableOn_compact hk)]
  simp_rw [costaIndex_covector_components]

theorem costaIndex_jacobi_uniform_integrals
    (D : CostaChallenge.CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (hl : D.SmoothLimit u)
    (p : costaRegularTorusOpen) (K : Set ℂ) (hk : IsCompact K)
    (ht : K ⊆ (chartAt ℂ p).target)
    (hs : ∀ z ∈ K, CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle)
    (M η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ v : costaRegularTorusOpen → ℝ,
      ContMDiff J 𝓘(ℝ, ℝ) 1 v →
      (∀ z ∈ K, |v ((chartAt ℂ p).symm z)| ≤ M ∧
        ‖fderiv ℝ (v ∘ (chartAt ℂ p).symm) z‖ ≤ M) →
      |(∫ z in K, costaDirichletDensity (costaArticleBackgroundCurvatureCoefficients D u ε z)
        (fderiv ℝ (v ∘ (chartAt ℂ p).symm) z 1)
        (fderiv ℝ (v ∘ (chartAt ℂ p).symm) z Complex.I) -
        costaArticleBackgroundAreaWeightedCurvatureDensity D u ε z *
          v ((chartAt ℂ p).symm z)^2) -
        (∫ q in (chartAt ℂ p).symm '' K, costaSecondVariationDensity v q
          ∂costaInducedAreaMeasure)| < η := by
  have hw : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle} := by
    intro z hz
    refine ⟨?_, hs z hz⟩
    rw [costaChallenge_regular, costaChallenge_projection,
      ← costa_source_chart_inverse_projection p (ht hz)]
    exact ((chartAt ℂ p).symm z).property
  obtain ⟨κ,hκ,hi⟩ := costaBackground_smoothLimit_deformedTangentCross_norm_lower_bound
    D ha u hl K hk hw
  let δ := η / (volume.real K + 1)
  have hp : 0 < δ := by unfold δ; positivity
  filter_upwards [hi, costaBackground_smoothLimit_C2_eventually D u hl K hk hw 1
    (by norm_num), (costaBackground_smoothLimit_areaWeightedCurvatureDensity_continuousOn
      D ha u hl K hk hw).2, costaJacobiDensity_uniform D ha u hl K hk hw M δ hp]
    with ε hi' hsm hc he
  let r := costaArticleBackgroundCurvatureCoefficients D u ε
  have hn (z) (hz : z ∈ K) := (hκ.trans_le (hi' z hz)).ne'
  have hr : ContinuousOn r K :=
    costaArticleBackgroundCurvatureCoefficients_continuousOn_of_smooth D u ε K
      (fun z hz => (hsm.1 z hz).of_le (by norm_num))
      (fun z hz => norm_ne_zero_iff.mp (hn z hz))
  have hratio (i : Fin 6) : ContinuousOn (fun z => costaDirichletRatio i (r z)) K := by
    have h (j : Fin 6) := (continuous_apply j).comp_continuousOn hr
    unfold costaDirichletRatio indexMetricDet
    apply ContinuousOn.div (h i)
    · exact (((h 0).mul (h 2) |>.sub ((h 1).pow 2)).abs).sqrt
    intro z hz
    apply (Real.sqrt_pos.mpr (abs_pos.mpr _)).ne'
    change indexMetricDet (r z 0) (r z 1) (r z 2) ≠ 0
    have hg := costaIndexCross_gramDet (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1)
      (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I)
    have hne := ne_of_eq_of_ne hg (show ‖costaIndexCross (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1)
      (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I)‖ ^ 2 ≠ 0 from pow_ne_zero 2 (hn z hz))
    simpa [r, costaArticleBackgroundCurvatureCoefficients] using hne
  intro v hv hM
  rw [costaIndex_jacobi_integral_chart p K hk ht v hv]
  have h : ContDiffOn ℝ 1 (v ∘ (chartAt ℂ p).symm) (chartAt ℂ p).target :=
    contMDiffOn_iff_contDiffOn.mp (hv.comp_contMDiffOn
      ((contMDiffOn_costa_source_chart_symm p).of_le (by norm_num)))
  have hd := (h.continuousOn_fderiv_of_isOpen (chartAt ℂ p).open_target (by norm_num)).mono ht
  have hx := hd.clm_apply (continuousOn_const (c := (1 : ℂ)))
  have hy := hd.clm_apply (continuousOn_const (c := Complex.I))
  have hv2 := ((h.continuousOn.mono ht).pow 2)
  have hb := (continuous_costaCompactifiedPotential.comp
    (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)).continuousOn (s := K)
  have hf := ((((hratio 2).mul (hx.pow 2)).sub
    ((((continuousOn_const (c := (2 : ℝ))).mul (hratio 1)).mul hx).mul hy)).add
      ((hratio 0).mul (hy.pow 2))).sub (hc.mul hv2)
  have hg := ((hx.pow 2).add (hy.pow 2)).sub (hb.mul hv2)
  erw [← integral_sub (hf.integrableOn_compact hk) (hg.integrableOn_compact hk),
    ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const
    (C := δ) hk.measure_lt_top ?_) ?_
  · intro z hz
    rw [Real.norm_eq_abs]
    have hb' (a : ℂ) (ha' : ‖a‖ = 1) :
        |fderiv ℝ (v ∘ (chartAt ℂ p).symm) z a| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [ha', mul_one]; exact (hM z hz).2)
    exact (he z hz _ _ _ (hb' 1 norm_one) (hb' _ Complex.norm_I) (hM z hz).1).le
  · have heq : δ * (volume.real K + 1) = η := div_mul_cancel₀ _ (by positivity)
    linarith


end SteklovLean.Costa
