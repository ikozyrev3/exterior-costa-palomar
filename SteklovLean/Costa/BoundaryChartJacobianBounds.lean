module

public import SteklovLean.Costa.ArticleLocalChartMeasure
public import SteklovLean.Costa.BoundaryChartBiLipschitz

@[expose] public section

/-! Shrink an actual smooth Costa boundary chart until its real Jacobian is
bounded above and away from zero on a one-sided coordinate box. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa

open Filter Set Manifold MeasureTheory
open scoped NNReal ENNReal ContDiff Manifold Topology

/-- A smooth inverse lift whose differential is nondegenerate at the boundary
center has a positive, finite Jacobian on a smaller one-sided coordinate box.
The Jacobian is computed after the canonical real-linear identification
ℂ ≃ ℝ × ℝ, so its domain and codomain are the same real two-dimensional
space. The same box lies in the original box and maps into one genuine
quarter-ball of the torus covering chart. -/
theorem costaBoundaryCoordinateBox_exists_jacobian_bounds
    (ε r₀ : ℝ) (hr₀ : 0 < r₀)
    (V : Set (ℝ × ℝ)) (hV : IsOpen V) (hcenter : (ε, 0) ∈ V)
    (ψ : (ℝ × ℝ) → ℂ)
    (hψ : ContDiffOn ℝ ∞ ψ V)
    (c : ℝ) (hc : 0 < c)
    (hcenterLower : ∀ v : ℝ × ℝ,
      c * ‖v‖ ≤ ‖fderiv ℝ ψ (ε, 0) v‖) :
    ∃ r j₀ j₁ : ℝ,
      0 < r ∧ r ≤ r₀ ∧
      MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
        (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)) ∧
      0 < j₀ ∧ 0 < j₁ ∧
      ∀ y ∈ costaBoundaryCoordinateBox ε r,
        j₀ ≤ |(fderiv ℝ (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
          (Complex.equivRealProdCLM.symm y)).det| ∧
        |(fderiv ℝ (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
          (Complex.equivRealProdCLM.symm y)).det| ≤ j₁ := by
  let E : ℂ ≃L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM
  let φ : ℂ → ℂ := ψ ∘ E
  let jac : (ℝ × ℝ) → ℝ := fun y => |(fderiv ℝ φ (E.symm y)).det|
  let p : ℝ × ℝ := (ε, 0)
  let z₀ : ℂ := E.symm p
  have hEp : E z₀ = p := E.apply_symm_apply p
  have hpV : E z₀ ∈ V := hEp ▸ hcenter
  have hV' : IsOpen (E ⁻¹' V) := hV.preimage E.continuous
  have hφ : ContDiffOn ℝ ∞ φ (E ⁻¹' V) := by
    exact hψ.comp_continuousLinearMap (E : ℂ →L[ℝ] (ℝ × ℝ))
  have hφderiv : ContinuousOn (fderiv ℝ φ) (E ⁻¹' V) :=
    hφ.continuousOn_fderiv_of_isOpen hV' (by norm_num)
  have hjacComplex : ContinuousOn (fun z : ℂ => |(fderiv ℝ φ z).det|)
      (E ⁻¹' V) := by
    have hdet : Continuous (fun A : ℂ →L[ℝ] ℂ => |A.det|) :=
      continuous_abs.comp ContinuousLinearMap.continuous_det
    exact hdet.continuousOn.comp hφderiv (by intro z hz; exact Set.mem_univ _)
  have hjac : ContinuousOn jac V := by
    dsimp [jac]
    exact hjacComplex.comp E.symm.continuous.continuousOn
      (by intro y hy; simpa using hy)
  have hjacAt : ContinuousAt jac p := hjac.continuousAt (hV.mem_nhds hcenter)
  have hψAt : ContinuousAt ψ p :=
    hψ.continuousOn.continuousAt (hV.mem_nhds hcenter)
  have hψnear : ∀ᶠ y in 𝓝 p,
      ψ y ∈ Metric.ball (ψ p) (1 / 4 : ℝ) := by
    have hball : Metric.ball (ψ p) (1 / 4 : ℝ) ∈ 𝓝 (ψ p) :=
      Metric.isOpen_ball.mem_nhds (by norm_num)
    exact hψAt hball
  have hψdiff : DifferentiableAt ℝ ψ p :=
    ((hψ.differentiableOn (by norm_num) p hcenter).differentiableAt
      (hV.mem_nhds hcenter))
  have hφderivAt : HasFDerivAt φ
      ((fderiv ℝ ψ p).comp (E : ℂ →L[ℝ] (ℝ × ℝ))) z₀ := by
    have hψat : HasFDerivAt ψ (fderiv ℝ ψ p) (E z₀) := by
      simpa [hEp] using hψdiff.hasFDerivAt
    simpa [φ] using hψat.comp z₀ (E : ℂ →L[ℝ] (ℝ × ℝ)).hasFDerivAt
  have hderivEq : fderiv ℝ φ z₀ =
      (fderiv ℝ ψ p).comp (E : ℂ →L[ℝ] (ℝ × ℝ)) :=
    hφderivAt.fderiv
  have hlinj : Function.Injective ((fderiv ℝ φ z₀ : ℂ →L[ℝ] ℂ) : ℂ → ℂ) := by
    intro z w hzw
    have hzero : fderiv ℝ ψ p (E (z - w)) = 0 := by
      calc
        fderiv ℝ ψ p (E (z - w)) =
            ((fderiv ℝ ψ p).comp (E : ℂ →L[ℝ] (ℝ × ℝ))) (z - w) := by
          simp [ContinuousLinearMap.comp_apply]
        _ = (fderiv ℝ φ z₀) z - (fderiv ℝ φ z₀) w := by
          rw [hderivEq]
          simp [ContinuousLinearMap.comp_apply, map_sub]
        _ = 0 := by rw [hzw]; simp
    have hlow := hcenterLower (E (z - w))
    rw [hzero] at hlow
    have hnorm : ‖E (z - w)‖ = 0 := by
      apply le_antisymm
      · by_contra hn
        have hnpos : 0 < ‖E (z - w)‖ := lt_of_not_ge hn
        have hprod := mul_pos hc hnpos
        have hlow' : c * ‖E (z - w)‖ ≤ 0 := by simpa using hlow
        exact (not_lt_of_ge hlow') hprod
      · exact norm_nonneg _
    have hEq : z - w = 0 := E.injective (norm_eq_zero.mp hnorm)
    exact sub_eq_zero.mp hEq
  have hker : LinearMap.ker (fderiv ℝ φ z₀).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hlinj
  have hdetNe : (fderiv ℝ φ z₀).det ≠ 0 := by
    intro hdet
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) hker
  have hjacPos : 0 < jac p := by
    have hval : jac p = |(fderiv ℝ φ z₀).det| := by simp [jac, z₀]
    rw [hval]
    exact abs_pos.mpr hdetNe
  let J₀ := jac p
  have hJ₀ : 0 < J₀ := hjacPos
  have hballJ : Metric.ball J₀ (J₀ / 2) ∈ 𝓝 J₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hJ₀))
  have hclose : ∀ᶠ y in 𝓝 p, |jac y - J₀| < J₀ / 2 := by
    filter_upwards [hjacAt hballJ] with y hy
    simpa [J₀, Metric.mem_ball, Real.dist_eq] using hy
  have hsmall :
      (V ∩ {y | |jac y - J₀| < J₀ / 2}) ∩
        {y | ψ y ∈ Metric.ball (ψ p) (1 / 4 : ℝ)} ∈ 𝓝 p := by
    have hVsource : V ∈ 𝓝 p := hV.mem_nhds hcenter
    exact Filter.inter_mem (Filter.inter_mem hVsource hclose) hψnear
  obtain ⟨O, hOsub, hOopen, hOcenter⟩ := _root_.mem_nhds_iff.mp hsmall
  obtain ⟨r₁, hr₁, hrO⟩ := costaBoundaryCoordinateBox_exists_in_open ε O hOopen
    (by simpa [p] using hOcenter)
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hrle : r ≤ r₀ := min_le_left r₀ r₁
  have hrle₁ : r ≤ r₁ := min_le_right r₀ r₁
  have hboxO : closure (costaBoundaryCoordinateBox ε r) ⊆ O :=
    (costaBoundaryCoordinateBox_closure_mono ε hr hr₁ hrle₁).trans hrO
  have hboxψ : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
      (Metric.ball (ψ p) (1 / 4 : ℝ)) := by
    intro y hy
    exact (hOsub (hboxO hy)).2
  refine ⟨r, J₀ / 2, 3 * J₀ / 2, hr, hrle, ?_, by positivity [hJ₀], by positivity [hJ₀], ?_⟩
  · simpa [p] using hboxψ
  · intro y hy
    have hnearJ := (hOsub (hboxO (subset_closure hy))).1.2
    change |jac y - J₀| < J₀ / 2 at hnearJ
    have hJlo : J₀ / 2 ≤ jac y := by
      rcases abs_lt.mp hnearJ with ⟨hleft, hright⟩
      linarith
    have hJhi : jac y ≤ 3 * J₀ / 2 := by
      rcases abs_lt.mp hnearJ with ⟨hleft, hright⟩
      linarith
    constructor
    · simpa [jac, φ, E, J₀] using hJlo
    · simpa [jac, φ, E, J₀] using hJhi

/-- The normalized flat torus area of an actual boundary-chart image is the
integral of the real Jacobian of its genuine inverse lift. The coordinate box
lies in the partial chart target, the lift agrees with the chart inverse after
quotient projection, and its lower two-point bound supplies the injectivity
needed by the Euclidean change-of-variables theorem. -/
theorem costaBoundaryCoordinateBox_torusArea_eq_jacobian_lintegral
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c : ℝ) (hc : 0 < c)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ ∞ ψ V)
    (hprojection : ∀ y ∈ V,
      costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ))) :
    IsOpen (d.symm '' costaBoundaryCoordinateBox ε r) ∧
    costaTorusHaarProbability
        (d.symm '' costaBoundaryCoordinateBox ε r) =
      ∫⁻ y in costaBoundaryCoordinateBox ε r,
        ENNReal.ofReal |(fderiv ℝ
          (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
          (Complex.equivRealProdCLM.symm y)).det|
          ∂(volume : Measure (ℝ × ℝ)) := by
  let E : ℂ ≃L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM
  let φ : ℂ → ℂ := ψ ∘ E
  let B : Set (ℝ × ℝ) := costaBoundaryCoordinateBox ε r
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹' B
  have hBopen : IsOpen B := by
    dsimp [B]
    exact costaBoundaryCoordinateBox_isOpen ε r
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hSmeas : MeasurableSet S := by
    exact hBmeas.preimage E.continuous.measurable
  have hSsub : S ⊆ E ⁻¹' V := by
    intro z hz
    have hzB : (E z) ∈ B := by
      simpa [E, S, Complex.measurableEquivRealProd] using hz
    exact hboxV hzB
  have hφsmooth : ContDiffOn ℝ ∞ φ (E ⁻¹' V) := by
    exact hψ.comp_continuousLinearMap
      (E : ℂ →L[ℝ] (ℝ × ℝ))
  have hφwithin : ∀ z ∈ S, HasFDerivWithinAt φ (fderiv ℝ φ z) S z := by
    intro z hz
    have hzV : z ∈ E ⁻¹' V := hSsub hz
    have hdiffAt : DifferentiableAt ℝ φ z :=
      (hφsmooth.differentiableOn (by norm_num) z hzV).differentiableAt
        ((hVopen.preimage E.continuous).mem_nhds hzV)
    exact hdiffAt.hasFDerivAt.hasFDerivWithinAt
  have hφinj : InjOn φ S := by
    intro z hz w hw hzw
    have hzB : E z ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hz
    have hwB : E w ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hw
    have hdist := hbilip (E z) hzB (E w) hwB
    change ψ (E z) = ψ (E w) at hzw
    have himageZero : ‖ψ (E z) - ψ (E w)‖ = 0 := by rw [hzw]; simp
    have hnorm : ‖E z - E w‖ = 0 := by
      apply le_antisymm
      · have hle : (c / 2) * ‖E z - E w‖ ≤ 0 := by
          simpa [himageZero] using hdist
        nlinarith [norm_nonneg (E z - E w), hc]
      · exact norm_nonneg _
    exact E.injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  have hφimageMeas : MeasurableSet (φ '' S) :=
    MeasureTheory.measurable_image_of_fderivWithin hSmeas hφwithin hφinj
  have hφimageBall : φ '' S ⊆ Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) := by
    rintro z ⟨w, hw, rfl⟩
    have hwB : E w ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hw
    have := hψball hwB
    simpa [φ, E, B] using this
  have himage : costaTorusProjection '' (φ '' S) = d.symm '' B := by
    ext q
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      have hwB : E w ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hw
      refine ⟨E w, hwB, ?_⟩
      have hwV : E w ∈ V := hboxV hwB
      simpa [φ] using (hprojection (E w) hwV).symm
    · rintro ⟨y, hyB, rfl⟩
      let z := E.symm y
      have hzS : z ∈ S := by
        change Complex.measurableEquivRealProd z ∈ B
        change Complex.measurableEquivRealProd (E.symm y) ∈ B
        have hcoord : Complex.measurableEquivRealProd (E.symm y) = y := by
          change E (E.symm y) = y
          exact E.apply_symm_apply y
        rw [hcoord]
        exact hyB
      refine ⟨φ z, ⟨z, hzS, rfl⟩, ?_⟩
      have hyV : y ∈ V := hboxV hyB
      simpa [φ, z] using hprojection y hyV
  have hchange := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    (μ := (volume : Measure ℂ)) hSmeas hφwithin hφinj
  have hcoordinates :
      (∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ φ z).det|
        ∂(volume : Measure ℂ)) =
      ∫⁻ y in B,
        ENNReal.ofReal |(fderiv ℝ φ (E.symm y)).det|
          ∂(volume : Measure (ℝ × ℝ)) := by
    have hraw := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun y : ℝ × ℝ =>
          ENNReal.ofReal |(fderiv ℝ φ (E.symm y)).det|) B
    have hleft :
        (∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ φ z).det|
          ∂(volume : Measure ℂ)) =
        ∫⁻ z in S,
          ENNReal.ofReal |(fderiv ℝ φ
            (E.symm (Complex.measurableEquivRealProd z))).det|
            ∂(volume : Measure ℂ) := by
      apply setLIntegral_congr_fun hSmeas
      intro z hz
      have hcoord : E.symm (Complex.measurableEquivRealProd z) = z := by
        change E.symm (E z) = z
        exact E.symm_apply_apply z
      simp only [hcoord]
    exact hleft.trans (by simpa [S] using hraw)
  constructor
  · exact d.isOpen_image_symm_of_subset_target hBopen (hboxV.trans hVtarget)
  · calc
      costaTorusHaarProbability (d.symm '' B) =
          costaTorusHaarProbability (costaTorusProjection '' (φ '' S)) := by
            rw [himage]
      _ = volume (φ '' S) :=
        costaTorusProjection_measure_image_of_subset_quarter_ball
          (ψ (ε, 0)) hφimageBall hφimageMeas
      _ = ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ φ z).det|
            ∂(volume : Measure ℂ) := hchange.symm
      _ = ∫⁻ y in B,
            ENNReal.ofReal |(fderiv ℝ φ (E.symm y)).det|
              ∂(volume : Measure (ℝ × ℝ)) := hcoordinates
      _ = _ := by rfl

/-- Weighted change of variables on the same actual boundary half-box. For
every function that is AEMeasurable for Haar measure restricted to the chart
image, integration over the partial-chart image equals integration of its
pullback against the genuine real Jacobian. This is the measure identity
needed to estimate L² pullbacks of completed values and gradient readings. -/
theorem costaBoundaryCoordinateBox_torus_lintegral_eq_jacobian
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (ε r : ℝ) (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (c : ℝ) (hc : 0 < c)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVopen : IsOpen V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ ∞ ψ V)
    (hprojection : ∀ y ∈ V,
      costaTorusProjection (ψ y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖)
    (hψball : MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)))
    (g : CostaParameterTorus → ℝ≥0∞)
    (hg : AEMeasurable g
      (costaTorusHaarProbability.restrict
        (d.symm '' costaBoundaryCoordinateBox ε r))) :
    ∫⁻ q in d.symm '' costaBoundaryCoordinateBox ε r, g q
        ∂costaTorusHaarProbability =
      ∫⁻ y in costaBoundaryCoordinateBox ε r,
        ENNReal.ofReal |(fderiv ℝ
          (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
          (Complex.equivRealProdCLM.symm y)).det| * g (d.symm y)
          ∂(volume : Measure (ℝ × ℝ)) := by
  let E : ℂ ≃L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM
  let φ : ℂ → ℂ := ψ ∘ E
  let B : Set (ℝ × ℝ) := costaBoundaryCoordinateBox ε r
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹' B
  let U : Set CostaParameterTorus := d.symm '' B
  have hBopen : IsOpen B := by
    dsimp [B]
    exact costaBoundaryCoordinateBox_isOpen ε r
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hUopen : IsOpen U := by
    dsimp [U, B]
    exact d.isOpen_image_symm_of_subset_target hBopen (hboxV.trans hVtarget)
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hSmeas : MeasurableSet S :=
    hBmeas.preimage E.continuous.measurable
  have hSsub : S ⊆ E ⁻¹' V := by
    intro z hz
    have hzB : E z ∈ B := by
      simpa [E, S, Complex.measurableEquivRealProd] using hz
    exact hboxV hzB
  have hφsmooth : ContDiffOn ℝ ∞ φ (E ⁻¹' V) :=
    hψ.comp_continuousLinearMap (E : ℂ →L[ℝ] (ℝ × ℝ))
  have hφwithin : ∀ z ∈ S, HasFDerivWithinAt φ (fderiv ℝ φ z) S z := by
    intro z hz
    have hzV : z ∈ E ⁻¹' V := hSsub hz
    have hdiffAt : DifferentiableAt ℝ φ z :=
      (hφsmooth.differentiableOn (by norm_num) z hzV).differentiableAt
        ((hVopen.preimage E.continuous).mem_nhds hzV)
    exact hdiffAt.hasFDerivAt.hasFDerivWithinAt
  have hφinj : InjOn φ S := by
    intro z hz w hw hzw
    have hzB : E z ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hz
    have hwB : E w ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hw
    have hdist := hbilip (E z) hzB (E w) hwB
    change ψ (E z) = ψ (E w) at hzw
    have himageZero : ‖ψ (E z) - ψ (E w)‖ = 0 := by rw [hzw]; simp
    have hnorm : ‖E z - E w‖ = 0 := by
      apply le_antisymm
      · have hle : (c / 2) * ‖E z - E w‖ ≤ 0 := by
          simpa [himageZero] using hdist
        nlinarith [norm_nonneg (E z - E w), hc]
      · exact norm_nonneg _
    exact E.injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  have hφimageMeas : MeasurableSet (φ '' S) :=
    MeasureTheory.measurable_image_of_fderivWithin hSmeas hφwithin hφinj
  have hφimageBall : φ '' S ⊆ Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) := by
    rintro z ⟨w, hw, rfl⟩
    have hwB : E w ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hw
    simpa [φ, E, B] using hψball hwB
  have himage : costaTorusProjection '' (φ '' S) = U := by
    ext q
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      have hwB : E w ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hw
      refine ⟨E w, hwB, ?_⟩
      simpa [φ] using (hprojection (E w) (hboxV hwB)).symm
    · rintro ⟨y, hyB, rfl⟩
      let z := E.symm y
      have hzS : z ∈ S := by
        change Complex.measurableEquivRealProd (E.symm y) ∈ B
        have hcoord : Complex.measurableEquivRealProd (E.symm y) = y := by
          change E (E.symm y) = y
          exact E.apply_symm_apply y
        rw [hcoord]
        exact hyB
      refine ⟨φ z, ⟨z, hzS, rfl⟩, ?_⟩
      simpa [φ, z] using hprojection y (hboxV hyB)
  have hφimageQuarter : φ '' S ⊆ Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) :=
    hφimageBall
  have hUquarter : U ⊆ costaTorusProjection '' Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) := by
    rintro q ⟨y, hy, rfl⟩
    refine ⟨ψ y, hψball hy, ?_⟩
    exact hprojection y (hboxV hy)
  have hsource :
      Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) ∩ costaTorusProjection ⁻¹' U = φ '' S := by
    ext z
    constructor
    · rintro ⟨hzball, hzU⟩
      have hzimage : costaTorusProjection z ∈
          costaTorusProjection '' (φ '' S) := by
        rw [himage]
        exact hzU
      obtain ⟨w, hw, hπ⟩ := hzimage
      have hwball : w ∈ Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) := hφimageQuarter hw
      have hwz : w = z :=
        costaTorusProjection_injOn_quarter_ball (ψ (ε, 0)) hwball hzball hπ
      rw [← hwz]
      exact hw
    · intro hzImage
      exact ⟨hφimageQuarter hzImage, by
        rw [← himage]
        rcases hzImage with ⟨w, hw, rfl⟩
        exact ⟨φ w, ⟨w, hw, rfl⟩, rfl⟩⟩
  have hquotient := costaTorusProjection_measurePreserving_quarter_ball_restrict
    (ψ (ε, 0)) hUmeas
  have hquotientIntegral :
      (∫⁻ z in φ '' S, g (costaTorusProjection z)
        ∂(volume : Measure ℂ)) =
      ∫⁻ q in U, g q ∂costaTorusHaarProbability := by
    have htargetSet :
        (costaTorusProjection '' Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)) ∩ U = U :=
      Set.inter_eq_right.mpr hUquarter
    have hg' : AEMeasurable g
        (costaTorusHaarProbability.restrict
          ((costaTorusProjection '' Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)) ∩ U)) := by
      rw [htargetSet]
      exact hg
    have hgMap : AEMeasurable g
        (Measure.map costaTorusProjection
          (volume.restrict
            (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) ∩ costaTorusProjection ⁻¹' U))) := by
      rw [hquotient.map_eq]
      exact hg'
    have hmap := MeasureTheory.lintegral_map' hgMap hquotient.measurable.aemeasurable
    rw [hquotient.map_eq] at hmap
    calc
      (∫⁻ z in φ '' S, g (costaTorusProjection z)
          ∂(volume : Measure ℂ)) =
        ∫⁻ z in Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ) ∩
            costaTorusProjection ⁻¹' U,
          g (costaTorusProjection z) ∂(volume : Measure ℂ) := by rw [← hsource]
      _ = ∫⁻ q in
          (costaTorusProjection '' Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)) ∩ U,
            g q ∂costaTorusHaarProbability := hmap.symm
      _ = ∫⁻ q in U, g q ∂costaTorusHaarProbability := by rw [htargetSet]
  have hchange := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) hSmeas hφwithin hφinj
    (fun z : ℂ => g (costaTorusProjection z))
  have hcoordinates :
      (∫⁻ z in S,
        ENNReal.ofReal |(fderiv ℝ φ z).det| *
          g (costaTorusProjection (φ z)) ∂(volume : Measure ℂ)) =
      ∫⁻ y in B,
        ENNReal.ofReal |(fderiv ℝ φ (E.symm y)).det| *
          g (d.symm y) ∂(volume : Measure (ℝ × ℝ)) := by
    have hraw := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun y : ℝ × ℝ =>
        ENNReal.ofReal |(fderiv ℝ φ (E.symm y)).det| * g (d.symm y)) B
    have hleft :
        (∫⁻ z in S,
          ENNReal.ofReal |(fderiv ℝ φ z).det| *
            g (costaTorusProjection (φ z)) ∂(volume : Measure ℂ)) =
        ∫⁻ z in S,
          ENNReal.ofReal |(fderiv ℝ φ
            (E.symm (Complex.measurableEquivRealProd z))).det| *
            g (d.symm (Complex.measurableEquivRealProd z))
            ∂(volume : Measure ℂ) := by
      apply setLIntegral_congr_fun hSmeas
      intro z hz
      have hzB : E z ∈ B := by simpa [E, S, Complex.measurableEquivRealProd] using hz
      have hmap : Complex.measurableEquivRealProd z = E z := rfl
      have hsymm : E.symm (Complex.measurableEquivRealProd z) = z := by
        rw [hmap]
        exact E.symm_apply_apply z
      have hprojz : costaTorusProjection (φ z) = d.symm (E z) := by
        change costaTorusProjection (ψ (E z)) = d.symm (E z)
        exact hprojection (E z) (hboxV hzB)
      simp only [hmap, E.symm_apply_apply, hprojz]
    exact hleft.trans (by simpa [S] using hraw)
  calc
    ∫⁻ q in U, g q ∂costaTorusHaarProbability =
        ∫⁻ z in φ '' S, g (costaTorusProjection z) ∂(volume : Measure ℂ) :=
      hquotientIntegral.symm
    _ = ∫⁻ z in S,
        ENNReal.ofReal |(fderiv ℝ φ z).det| *
          g (costaTorusProjection (φ z)) ∂(volume : Measure ℂ) := hchange
    _ = _ := hcoordinates

/-- Reading the image of an open chart box as a subset of the actual closed
physical-hole carrier gives exactly the restricted flat area of that torus
image. The carrier inclusion is explicit because the restricted measure has a
geometric domain. -/
theorem costaPhysicalHoleFlatAreaMeasure_preimage_eq_torusHaar
    (ε : ℝ) (B : Set CostaParameterTorus)
    (hBopen : IsOpen B)
    (hBdomain : B ⊆ costaPhysicalHoleDomain ε) :
    costaPhysicalHoleFlatAreaMeasure ε (Subtype.val ⁻¹' B) =
      costaTorusHaarProbability B := by
  let D := costaPhysicalHoleDomain ε
  let i : CostaPhysicalHoleCarrier ε → CostaParameterTorus := fun q => q.val
  have hD : MeasurableSet D := (costaPhysicalHoleDomain_isClosed ε).measurableSet
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hD
  calc
    costaPhysicalHoleFlatAreaMeasure ε (Subtype.val ⁻¹' B) =
        (costaPhysicalHoleFlatAreaMeasure ε).map i B := by
          rw [Measure.map_apply_of_aemeasurable hi.measurable.aemeasurable hBmeas]
    _ = (costaTorusHaarProbability.restrict D) B := by
          rw [costaPhysicalHoleFlatAreaMeasure_map_subtypeVal]
    _ = costaTorusHaarProbability B := by
          rw [Measure.restrict_apply hBmeas, Set.inter_eq_left.mpr hBdomain]


/-- For every sufficiently small actual Costa boundary point, one normal-form
half-box simultaneously carries the weighted article sources, bi-Lipschitz
distance control, and a positive finite Jacobian for the genuine inverse lift.
The Jacobian is expressed in complex coordinates after the canonical
identification of the coordinate plane with ℂ. -/
theorem costa_exists_weighted_source_closed_boundary_coordinates_with_jacobian_bounds
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
        ∃ r : ℝ, ∃ V W : Set (ℝ × ℝ), ∃ ψ : (ℝ × ℝ) → ℂ,
        ∃ c C j₀ j₁ : ℝ,
          0 < r ∧ q ∈ d.source ∧ d q = (ε, 0) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target ∧
          (∀ p ∈ d.source,
            p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε) ∧
          (∀ p ∈ d.source,
            p ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d p).1) ∧
          IsOpen V ∧ d q ∈ V ∧ V ⊆ d.target ∧
          closure (costaBoundaryCoordinateBox ε r) ⊆ W ∧
          IsOpen W ∧ d q ∈ W ∧ W ⊆ V ∧
          ContDiffOn ℝ ∞ ψ V ∧
          (∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y) ∧
          MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
            (costaPhysicalHoleClosedLift ε) ∧
          MapsTo ψ (costaBoundaryCoordinateBox ε r)
            (costaPhysicalHoleInteriorLift ε) ∧
          0 < c ∧ 0 < C ∧ 0 < j₀ ∧ 0 < j₁ ∧
          (∀ y ∈ closure (costaBoundaryCoordinateBox ε r), ∀ v : ℝ × ℝ,
            c * ‖v‖ ≤ ‖fderiv ℝ ψ y v‖ ∧
            ‖fderiv ℝ ψ y v‖ ≤ C * ‖v‖) ∧
          (∀ y ∈ costaBoundaryCoordinateBox ε r, ∀ z ∈ costaBoundaryCoordinateBox ε r,
            (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖ ∧
            ‖ψ y - ψ z‖ ≤ C * ‖y - z‖) ∧
          MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
            (Metric.ball (ψ (ε, 0)) (1 / 4 : ℝ)) ∧
          (∀ y ∈ costaBoundaryCoordinateBox ε r,
            j₀ ≤ |(fderiv ℝ (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
              (Complex.equivRealProdCLM.symm y)).det| ∧
            |(fderiv ℝ (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
              (Complex.equivRealProdCLM.symm y)).det| ≤ j₁) ∧
          IsOpen (d.symm '' costaBoundaryCoordinateBox ε r) ∧
          costaTorusHaarProbability
              (d.symm '' costaBoundaryCoordinateBox ε r) =
            ∫⁻ y in costaBoundaryCoordinateBox ε r,
              ENNReal.ofReal |(fderiv ℝ
                (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
                (Complex.equivRealProdCLM.symm y)).det|
                ∂(volume : Measure (ℝ × ℝ)) ∧
          costaPhysicalHoleFlatAreaMeasure ε
              (Subtype.val ⁻¹' (d.symm '' costaBoundaryCoordinateBox ε r)) =
            ∫⁻ y in costaBoundaryCoordinateBox ε r,
              ENNReal.ofReal |(fderiv ℝ
                (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
                (Complex.equivRealProdCLM.symm y)).det|
                ∂(volume : Measure (ℝ × ℝ)) ∧
          (∀ (g : CostaParameterTorus → ℝ≥0∞),
            AEMeasurable g (costaTorusHaarProbability.restrict
              (d.symm '' costaBoundaryCoordinateBox ε r)) →
            ∫⁻ q in d.symm '' costaBoundaryCoordinateBox ε r, g q
                ∂costaTorusHaarProbability =
              ∫⁻ y in costaBoundaryCoordinateBox ε r,
                ENNReal.ofReal |(fderiv ℝ
                  (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
                  (Complex.equivRealProdCLM.symm y)).det| * g (d.symm y)
                  ∂(volume : Measure (ℝ × ℝ))) ∧
          ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
            ContDiffOn ℝ 2
              (openLiftReading (costaPhysicalHoleClosedLift ε)
                (costaPhysicalHoleClosedReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) ∘ ψ)
              (closure (costaBoundaryCoordinateBox ε r)) := by
  obtain ⟨ρ, hρ, hρle, hcoordinates⟩ :=
    costa_exists_weighted_source_closed_boundary_coordinates_bilipschitz hHM
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ q hq
  obtain ⟨d, r₀, V, W, ψ, c, C, hr₀, hqs, hcenter, hd, hdi, hside, hdomainSide,
      hV, hVcenter, hVtarget, hboxW₀, hW, hWcenter, hWV, hψ, hproj, hT₀, hU₀,
      hc, hC, hbounds₀, hpair₀, hregular₀⟩ := hcoordinates ε hε hερ q hq
  have hcenterV : (ε, 0) ∈ V := by simpa [hcenter] using hVcenter
  have hcenterBox : (ε, 0) ∈ closure (costaBoundaryCoordinateBox ε r₀) :=
    costaBoundaryCoordinateBox_center_mem_closure ε r₀ hr₀
  obtain ⟨r, j₀, j₁, hr, hrle, hψball, hj₀, hj₁, hjac⟩ :=
    costaBoundaryCoordinateBox_exists_jacobian_bounds ε r₀ hr₀ V hV hcenterV
      ψ hψ c hc (fun v => (hbounds₀ (ε, 0) hcenterBox v).1)
  have hboxSub₀ : closure (costaBoundaryCoordinateBox ε r) ⊆
      closure (costaBoundaryCoordinateBox ε r₀) :=
    costaBoundaryCoordinateBox_closure_mono ε hr hr₀ hrle
  have hboxOpenSub₀ : costaBoundaryCoordinateBox ε r ⊆
      costaBoundaryCoordinateBox ε r₀ := by
    intro y hy
    rw [costaBoundaryCoordinateBox] at hy ⊢
    rcases hy with ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩
    constructor
    · constructor
      · exact hy₁
      · linarith
    · constructor <;> linarith
  have hboxW : closure (costaBoundaryCoordinateBox ε r) ⊆ W :=
    hboxSub₀.trans hboxW₀
  have hboxV : closure (costaBoundaryCoordinateBox ε r) ⊆ V := hboxW.trans hWV
  have hT : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
      (costaPhysicalHoleClosedLift ε) := fun y hy => hT₀ (hboxSub₀ hy)
  have hU : MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (costaPhysicalHoleInteriorLift ε) := fun y hy => hU₀ (hboxOpenSub₀ hy)
  have hbounds : ∀ y ∈ closure (costaBoundaryCoordinateBox ε r), ∀ v : ℝ × ℝ,
      c * ‖v‖ ≤ ‖fderiv ℝ ψ y v‖ ∧ ‖fderiv ℝ ψ y v‖ ≤ C * ‖v‖ := by
    intro y hy v
    exact hbounds₀ y (hboxSub₀ hy) v
  have hpair : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ∀ z ∈ costaBoundaryCoordinateBox ε r,
        (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖ ∧
        ‖ψ y - ψ z‖ ≤ C * ‖y - z‖ := by
    intro y hy z hz
    exact hpair₀ y (hboxOpenSub₀ hy) z (hboxOpenSub₀ hz)
  have hchartArea := costaBoundaryCoordinateBox_torusArea_eq_jacobian_lintegral
    d ε r V ψ c hc
    (fun y hy => hboxV (subset_closure hy)) hV hVtarget hψ hproj
    (fun y hy z hz => (hpair y hy z hz).1)
    (fun y hy => hψball (subset_closure hy))
  have hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε := by
    rintro q ⟨y, hy, rfl⟩
    have hUy : ψ y ∈ costaPhysicalHoleInteriorLift ε := hU hy
    change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε) at hUy
    rw [hproj y (hboxV (subset_closure hy))] at hUy
    exact interior_subset hUy
  have hcarrierArea := costaPhysicalHoleFlatAreaMeasure_preimage_eq_torusHaar
    ε (d.symm '' costaBoundaryCoordinateBox ε r) hchartArea.1 hchartDomain
  have hchartWeighted : ∀ (g : CostaParameterTorus → ℝ≥0∞),
      AEMeasurable g (costaTorusHaarProbability.restrict
        (d.symm '' costaBoundaryCoordinateBox ε r)) →
      ∫⁻ q in d.symm '' costaBoundaryCoordinateBox ε r, g q
          ∂costaTorusHaarProbability =
        ∫⁻ y in costaBoundaryCoordinateBox ε r,
          ENNReal.ofReal |(fderiv ℝ
            (ψ ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
            (Complex.equivRealProdCLM.symm y)).det| * g (d.symm y)
            ∂(volume : Measure (ℝ × ℝ)) := by
    intro g hg
    exact costaBoundaryCoordinateBox_torus_lintegral_eq_jacobian
      d ε r V ψ c hc
      (fun y hy => hboxV (subset_closure hy)) hV hVtarget hψ hproj
      (fun y hy z hz => (hpair y hy z hz).1)
      (fun y hy => hψball (subset_closure hy)) g hg
  refine ⟨d, r, V, W, ψ, c, C, j₀, j₁, hr, hqs, hcenter, hd, hdi, hside,
    hdomainSide,
    hV, hVcenter, hVtarget, hboxW, hW, hWcenter, hWV, hψ, hproj, hT, hU,
    hc, hC, hj₀, hj₁, hbounds, hpair, hψball, hjac, hchartArea.1,
    hchartArea.2, hcarrierArea.trans hchartArea.2, hchartWeighted, ?_⟩
  intro α u
  exact hregular₀ α u |>.mono hboxSub₀


end SteklovLean.Costa
