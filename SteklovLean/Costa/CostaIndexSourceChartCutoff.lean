module

public import SteklovLean.Costa.CostaIndexCutoffLocalization
public import SteklovLean.Costa.CostaIndexSourceAnnulusBound
public import SteklovLean.Costa.CostaIndexSourceChartEnergy

@[expose] public section

/-! # The Costa index cutoff in preferred quotient-source coordinates

The global cutoff has an exact germ in the ambient-radius form near the
regular saddle. This adapter expresses that germ in the actual preferred
manifold chart, retaining the covering immersion and its Euclidean readout.
-/

noncomputable section
namespace SteklovLean.Costa

open Bundle Manifold
open Filter Manifold Metric Set
open scoped ContDiff Topology

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaIndexSourceChartCutoffRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexSourceChartCutoffContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

lemma costaIndexSmoothLogCutoffProfile_nonneg
    (δ r : ℝ) :
    0 ≤ costaIndexSmoothLogCutoffProfile δ r := by
  by_cases hr : r ≤ 0
  · simp [costaIndexSmoothLogCutoffProfile, hr]
  · simp only [costaIndexSmoothLogCutoffProfile, ite_eq_right hr]
    exact Real.smoothTransition.nonneg _

lemma costaIndexSmoothLogCutoffProfile_le_one
    (δ r : ℝ) :
    costaIndexSmoothLogCutoffProfile δ r ≤ 1 := by
  by_cases hr : r ≤ 0
  · simp [costaIndexSmoothLogCutoffProfile, hr]
  · simp only [costaIndexSmoothLogCutoffProfile, ite_eq_right hr]
    exact Real.smoothTransition.le_one _

/-- The smooth logarithmic profile has zero derivative at both plateau
endpoints. This includes the two transition radii, so no exceptional level
sets are needed when integrating its actual gradient energy. -/
theorem costaIndexSmoothLogCutoffProfile_fderiv_eq_zero_at_transition_endpoints
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    fderiv ℝ (costaIndexSmoothLogCutoffProfile δ) (δ ^ 2) = 0 ∧
      fderiv ℝ (costaIndexSmoothLogCutoffProfile δ) δ = 0 := by
  have hcont := costaIndexSmoothLogCutoffProfile_contDiff δ hδ hδone
  have hinnerValue := costaIndexSmoothLogCutoffProfile_zero_of_le_inner
    δ hδ hδone (r := δ ^ 2) le_rfl
  have hinnerMin : IsLocalMin (costaIndexSmoothLogCutoffProfile δ) (δ ^ 2) := by
    change ∀ᶠ r in 𝓝 (δ ^ 2),
      costaIndexSmoothLogCutoffProfile δ (δ ^ 2) ≤
        costaIndexSmoothLogCutoffProfile δ r
    filter_upwards with r
    rw [hinnerValue]
    exact costaIndexSmoothLogCutoffProfile_nonneg δ r
  have hprofileDiff : Differentiable ℝ (costaIndexSmoothLogCutoffProfile δ) :=
    hcont.differentiable (by norm_num)
  have hinnerFDeriv := hinnerMin.hasFDerivAt_eq_zero
    (hprofileDiff (δ ^ 2)).hasFDerivAt
  have houterValue := costaIndexSmoothLogCutoffProfile_one_of_outer_le
    δ hδ hδone (r := δ) le_rfl
  have houterMax : IsLocalMax (costaIndexSmoothLogCutoffProfile δ) δ := by
    change ∀ᶠ r in 𝓝 δ,
      costaIndexSmoothLogCutoffProfile δ r ≤ costaIndexSmoothLogCutoffProfile δ δ
    filter_upwards with r
    rw [houterValue]
    exact costaIndexSmoothLogCutoffProfile_le_one δ r
  have houterFDeriv := houterMax.hasFDerivAt_eq_zero
    (hprofileDiff δ).hasFDerivAt
  exact ⟨hinnerFDeriv, houterFDeriv⟩


/-- The preferred-source-chart cutoff identity holds on one fixed saddle
neighborhood for every scale. The invariant saddle scale and the true
immersion radius have a scale-independent germ, so the same chart disk works
uniformly as δ tends to zero. -/
theorem exists_costaIndexGlobalSmoothLogCutoff_sourceChart_pullback_eq_uniform :
    ∃ r : ℝ, 0 < r ∧
      ∀ δ : ℝ, ∀ z : ℂ,
        z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
          costaIndexSaddleRegularPoint) r →
        z ∈ (chartAt ℂ costaIndexSaddleRegularPoint).target ∧
        costaIndexGlobalSmoothLogCutoff δ
            ((chartAt ℂ costaIndexSaddleRegularPoint).symm z) =
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover z‖ ∧
        fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
            ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z =
          fderiv ℝ (fun w : ℂ ↦
            costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z := by
  let p := costaIndexSaddleRegularPoint
  let χ := chartAt ℂ p
  have hsource : p ∈ χ.source := mem_chart_source ℂ p
  have htarget : χ p ∈ χ.target := χ.map_source hsource
  have hsymm : Tendsto χ.symm (𝓝 (χ p)) (𝓝 p) := by
    simpa only [χ.left_inv hsource] using (χ.continuousAt_symm htarget).tendsto
  have hscale := costaInvariantTorusSaddleScale_eq_position_germ.comp_tendsto
    (continuous_subtype_val.tendsto p)
  have hscaleChart := hscale.comp_tendsto hsymm
  have hreadout : ∀ᶠ z : ℂ in 𝓝 (χ p),
      costaEuclideanTorusMap (χ.symm z) = costaEuclideanCover z := by
    filter_upwards [χ.open_target.mem_nhds htarget] with z hz
    exact costa_source_chart_readout p hz
  have hradius :
      (fun z : ℂ ↦ costaInvariantTorusSaddleScale (χ.symm z).val) =ᶠ[𝓝 (χ p)]
        (fun z : ℂ ↦ ‖costaEuclideanCover z‖) := by
    filter_upwards [hscaleChart, hreadout] with z hs hr
    change costaInvariantTorusSaddleScale (χ.symm z).val =
      costaTorusPositionNorm (χ.symm z).val at hs
    rw [hs, costaTorusPositionNorm_subtype_eq_euclideanMap, hr]
  have hcombined : ∀ᶠ z : ℂ in 𝓝 (χ p),
      z ∈ χ.target ∧ ∀ δ : ℝ,
        costaIndexGlobalSmoothLogCutoff δ (χ.symm z) =
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover z‖ := by
    filter_upwards [χ.open_target.mem_nhds htarget, hradius] with z hz hr
    refine ⟨hz, ?_⟩
    intro δ
    simp [costaIndexGlobalSmoothLogCutoff, hr]
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp hcombined
  refine ⟨r, hr, ?_⟩
  intro δ z hz
  have hvalue := (hlocal hz).2 δ
  have hderiv :
      (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ (χ.symm w)) =ᶠ[𝓝 z]
        (fun w : ℂ ↦ costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (hlocal hw).2 δ
  exact ⟨(hlocal hz).1, hvalue, hderiv.fderiv_eq⟩

/-- In the preferred chart, the cutoff's source derivative is zero on either
transition endpoint. The scalar profile is flat there, and the actual Costa
radius is nonzero, so the norm and profile chain rule applies. -/
theorem costaIndexGlobalSmoothLogCutoff_sourceChart_fderiv_eq_zero_at_transition_endpoints :
    ∃ R : ℝ, 0 < R ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ z : ℂ,
          z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
            costaIndexSaddleRegularPoint) R →
          (‖costaEuclideanCover z‖ = δ ^ 2 ∨
            ‖costaEuclideanCover z‖ = δ) →
          fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
            ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z = 0 := by
  obtain ⟨R, hR, huniform⟩ :=
    exists_costaIndexGlobalSmoothLogCutoff_sourceChart_pullback_eq_uniform
  refine ⟨R, hR, ?_⟩
  intro δ hδ hδone z hz hlevel
  let χ := chartAt ℂ costaIndexSaddleRegularPoint
  have hchart := huniform δ z hz
  have hzreg : z ∈ costaRegularParameters := by
    have hprojection := costa_source_chart_inverse_projection
      costaIndexSaddleRegularPoint hchart.1
    have hdomain : ((χ.symm z : costaRegularTorusOpen) : CostaParameterTorus) ∈
        costaRegularTorusDomain := (χ.symm z).property
    rw [hprojection] at hdomain
    exact (mem_costaRegularTorusDomain z).mp hdomain
  have hradiusPos : 0 < ‖costaEuclideanCover z‖ := by
    rcases hlevel with hinner | houter
    · rw [hinner]
      exact sq_pos_of_pos hδ
    · rw [houter]
      exact hδ
  have hcoverNe : costaEuclideanCover z ≠ 0 :=
    (norm_pos_iff).mp hradiusPos
  have hrad := hasFDerivAt_norm_comp
    (hasFDerivAt_costaEuclideanCover hzreg) hcoverNe
  have hprofDiff : Differentiable ℝ (costaIndexSmoothLogCutoffProfile δ) :=
    (costaIndexSmoothLogCutoffProfile_contDiff δ hδ hδone).differentiable
      (by norm_num)
  have hprofFderiv : fderiv ℝ (costaIndexSmoothLogCutoffProfile δ)
      ‖costaEuclideanCover z‖ = 0 := by
    rcases hlevel with hinner | houter
    · rw [hinner]
      exact (costaIndexSmoothLogCutoffProfile_fderiv_eq_zero_at_transition_endpoints
        δ hδ hδone).1
    · rw [houter]
      exact (costaIndexSmoothLogCutoffProfile_fderiv_eq_zero_at_transition_endpoints
        δ hδ hδone).2
  have hchain := fderiv_fun_comp z
    (hprofDiff ‖costaEuclideanCover z‖) hrad.differentiableAt
  have hprofileDeriv :
      fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z = 0 := by
    rw [hchain, hprofFderiv]
    simp
  exact hchart.2.2.trans hprofileDeriv

/-- On one fixed preferred-source-chart disk, the pullback differential is
supported in the strict transition annulus. The two endpoints are included
using the flatness theorem above. -/
theorem exists_costaIndexGlobalSmoothLogCutoff_sourceChart_fderiv_eq_zero_off_transition :
    ∃ R : ℝ, 0 < R ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ z : ℂ,
          z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
            costaIndexSaddleRegularPoint) R →
          (‖costaEuclideanCover z‖ ≤ δ ^ 2 ∨
            δ ≤ ‖costaEuclideanCover z‖) →
          fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
            ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z = 0 := by
  obtain ⟨R₁, hR₁, huniform⟩ :=
    exists_costaIndexGlobalSmoothLogCutoff_sourceChart_pullback_eq_uniform
  obtain ⟨R₂, hR₂, hendpoint⟩ :=
    costaIndexGlobalSmoothLogCutoff_sourceChart_fderiv_eq_zero_at_transition_endpoints
  let R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  refine ⟨R, hR, ?_⟩
  intro δ hδ hδone z hz houtside
  have hz₁ : z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
      costaIndexSaddleRegularPoint) R₁ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
  have hz₂ : z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
      costaIndexSaddleRegularPoint) R₂ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
  have hchart := huniform δ z hz₁
  have hzreg : z ∈ costaRegularParameters := by
    have hprojection := costa_source_chart_inverse_projection
      costaIndexSaddleRegularPoint hchart.1
    have hdomain : (((chartAt ℂ costaIndexSaddleRegularPoint).symm z :
        costaRegularTorusOpen) : CostaParameterTorus) ∈ costaRegularTorusDomain :=
      ((chartAt ℂ costaIndexSaddleRegularPoint).symm z).property
    rw [hprojection] at hdomain
    exact (mem_costaRegularTorusDomain z).mp hdomain
  have hradCont : ContinuousAt (fun w : ℂ ↦ ‖costaEuclideanCover w‖) z :=
    (hasFDerivAt_costaEuclideanCover hzreg).continuousAt.norm
  rcases houtside with hinner | houter
  · rcases lt_or_eq_of_le hinner with hlt | heq
    · have hlocal :
        (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
          ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) =ᶠ[𝓝 z]
          fun _ : ℂ ↦ 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz₁,
          hradCont.eventually (Iio_mem_nhds hlt)] with w hw hwr
        rw [(huniform δ w hw).2.1]
        exact costaIndexSmoothLogCutoffProfile_zero_of_le_inner δ hδ hδone
          hwr.le
      exact hlocal.fderiv_eq.trans (by simp)
    · exact hendpoint δ hδ hδone z hz₂ (Or.inl heq)
  · rcases eq_or_lt_of_le houter with heq | hlt
    · exact hendpoint δ hδ hδone z hz₂ (Or.inr heq.symm)
    · have hlocal :
        (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
          ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) =ᶠ[𝓝 z]
          fun _ : ℂ ↦ 1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz₁,
          hradCont.eventually (Ioi_mem_nhds hlt)] with w hw hwr
        rw [(huniform δ w hw).2.1]
        exact costaIndexSmoothLogCutoffProfile_one_of_outer_le δ hδ hδone
          hwr.le
      exact hlocal.fderiv_eq.trans (by simp)

/-- The actual Costa gradient is supported in the image of any sufficiently
small fixed preferred-source-chart disk, for all sufficiently small cutoff
scales. The image set is kept explicit in the quotient carrier. -/
theorem exists_small_costaIndexGlobalSmoothLogCutoff_sourceChart_disk_grad_support :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
            ∀ q : costaRegularTorusOpen,
              (q : CostaParameterTorus) ∉
                (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) ''
                  ((chartAt ℂ costaIndexSaddleRegularPoint).symm ''
                    ball ((chartAt ℂ costaIndexSaddleRegularPoint)
                      costaIndexSaddleRegularPoint) R) →
              SteklovLean.ContGrad.grad J
                (costaIndexGlobalSmoothLogCutoff δ) q = 0 := by
  obtain ⟨R₀, hR₀, huniform⟩ :=
    exists_costaIndexGlobalSmoothLogCutoff_sourceChart_pullback_eq_uniform
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR hRR
  let χ := chartAt ℂ costaIndexSaddleRegularPoint
  have hballTarget : ball (χ costaIndexSaddleRegularPoint) R ⊆ χ.target := by
    intro z hz
    exact (huniform 0 z (Metric.ball_subset_ball hRR hz)).1
  let V : Set costaRegularTorusOpen :=
    χ.symm '' ball (χ costaIndexSaddleRegularPoint) R
  have hVopen : IsOpen V :=
    χ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hballTarget
  let U : Set CostaParameterTorus :=
    (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) '' V
  have hUopen : IsOpen U :=
    isOpen_costaRegularTorusDomain.isOpenMap_subtype_val V hVopen
  have hcenter : χ costaIndexSaddleRegularPoint ∈
      ball (χ costaIndexSaddleRegularPoint) R := Metric.mem_ball_self hR
  have hcenterSymm : χ.symm (χ costaIndexSaddleRegularPoint) =
      costaIndexSaddleRegularPoint :=
    χ.left_inv (mem_chart_source ℂ costaIndexSaddleRegularPoint)
  have hs : costaTorusProjection omega ∈ U := by
    refine ⟨costaIndexSaddleRegularPoint, ?_, rfl⟩
    exact ⟨χ costaIndexSaddleRegularPoint, hcenter, hcenterSymm⟩
  obtain ⟨ε, hε, hgrad⟩ :=
    costaIndexGlobalSmoothLogCutoff_grad_eq_zero_outside_of_small hUopen hs
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδone hδε q hqnot
  have hqnotU : (q : CostaParameterTorus) ∉ U := hqnot
  exact hgrad δ hδ hδone hδε q hqnotU

/-- For all sufficiently small scales, the preferred-chart differential
vanishes outside one fixed chart disk. This transfers the actual-carrier
gradient localization through the exact conformal source-chart energy
identity. -/
theorem exists_small_costaIndexGlobalSmoothLogCutoff_sourceChart_fderiv_eq_zero_outside_disk :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
            ∀ z : ℂ,
              z ∈ (chartAt ℂ costaIndexSaddleRegularPoint).target →
              z ∉ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
                costaIndexSaddleRegularPoint) R →
              fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
                ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z = 0 := by
  obtain ⟨R₀, hR₀, huniform⟩ :=
    exists_costaIndexGlobalSmoothLogCutoff_sourceChart_pullback_eq_uniform
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR hRR
  let χ := chartAt ℂ costaIndexSaddleRegularPoint
  have hballTarget : ball (χ costaIndexSaddleRegularPoint) R ⊆ χ.target := by
    intro z hz
    exact (huniform 0 z
      (Metric.ball_subset_ball hRR hz)).1
  let V : Set costaRegularTorusOpen :=
    χ.symm '' ball (χ costaIndexSaddleRegularPoint) R
  have hVopen : IsOpen V :=
    χ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hballTarget
  let U : Set CostaParameterTorus :=
    (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) '' V
  have hUopen : IsOpen U :=
    isOpen_costaRegularTorusDomain.isOpenMap_subtype_val V hVopen
  have hcenter : χ costaIndexSaddleRegularPoint ∈
      ball (χ costaIndexSaddleRegularPoint) R := Metric.mem_ball_self hR
  have hcenterSymm : χ.symm (χ costaIndexSaddleRegularPoint) =
      costaIndexSaddleRegularPoint :=
    χ.left_inv (mem_chart_source ℂ costaIndexSaddleRegularPoint)
  have hs : costaTorusProjection omega ∈ U := by
    refine ⟨costaIndexSaddleRegularPoint, ?_, rfl⟩
    exact ⟨χ costaIndexSaddleRegularPoint, hcenter, hcenterSymm⟩
  obtain ⟨ε, hε, hgrad⟩ :=
    costaIndexGlobalSmoothLogCutoff_grad_eq_zero_outside_of_small hUopen hs
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδone hδε z hzTarget hzOutside
  let q : costaRegularTorusOpen := χ.symm z
  have hsymmsource : z ∈ χ.symm.source := by
    simpa only [χ.symm_source] using hzTarget
  have hqsource : q ∈ χ.source := by
    simpa only [q, χ.symm_target] using χ.symm.map_source hsymmsource
  have hchartZ : χ q = z := χ.right_inv hzTarget
  have hqnotU : (q : CostaParameterTorus) ∉ U := by
    intro hqU
    rcases hqU with ⟨p, hpV, hpeq⟩
    have hpq : p = q := Subtype.ext hpeq
    subst p
    rcases hpV with ⟨w, hw, hqEq⟩
    have hchartW : χ (χ.symm w) = w :=
      χ.right_inv (hballTarget hw)
    rw [← hqEq, hchartW] at hchartZ
    subst w
    exact hzOutside hw
  have hgradzero := hgrad δ hδ hδone hδε q hqnotU
  have henergy := costaIndexGlobalSmoothLogCutoff_grad_energy_density_eq_sourceChart
    δ hδ hδone costaIndexSaddleRegularPoint q hqsource
  have henergyZ :
      ‖SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2 *
          costaConformalMetricFactor q =
        ‖fderiv ℝ (costaIndexGlobalSmoothLogCutoff δ ∘ χ.symm) z‖ ^ 2 := by
    rw [hchartZ] at henergy
    simpa [χ] using henergy
  have hcomp :
      (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ (χ.symm w)) =
        costaIndexGlobalSmoothLogCutoff δ ∘ χ.symm := rfl
  have hnormsq :
      ‖fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
          (χ.symm w)) z‖ ^ 2 = 0 := by
    rw [hcomp, ← henergyZ, hgradzero]
    simp
  have hnorm : ‖fderiv ℝ (fun w : ℂ ↦
      costaIndexGlobalSmoothLogCutoff δ (χ.symm w)) z‖ = 0 := by
    nlinarith [sq_nonneg ‖fderiv ℝ (fun w : ℂ ↦
      costaIndexGlobalSmoothLogCutoff δ (χ.symm w)) z‖]
  exact norm_eq_zero.mp hnorm

/-- The source-coordinate transition annulus and inverse-distance derivative
bound hold in one fixed preferred quotient chart around the saddle. The chart
center may be a lattice translate of ω; periodicity transfers the actual
source estimate without changing the Euclidean immersion radius or derivative
norm. -/
theorem exists_costaIndexGlobalSmoothLogCutoff_sourceChart_annulus_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℝ, 0 < R ∧
      (∀ z : ℂ,
        z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
          costaIndexSaddleRegularPoint) R →
        z ∈ (chartAt ℂ costaIndexSaddleRegularPoint).target) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ z : ℂ,
        z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
          costaIndexSaddleRegularPoint) R →
        z ∈ (chartAt ℂ costaIndexSaddleRegularPoint).target →
        δ ^ 2 < ‖costaEuclideanCover z‖ →
        ‖costaEuclideanCover z‖ < δ →
        ((2 / (3 * Real.pi)) * δ ^ 2 <
            ‖z - (chartAt ℂ costaIndexSaddleRegularPoint)
                costaIndexSaddleRegularPoint‖ ∧
          ‖z - (chartAt ℂ costaIndexSaddleRegularPoint)
                costaIndexSaddleRegularPoint‖ < (2 / Real.pi) * δ) ∧
        ‖fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
            ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z‖ ≤
          (4 * C) /
            (‖z - (chartAt ℂ costaIndexSaddleRegularPoint)
                costaIndexSaddleRegularPoint‖ * Real.log (1 / δ)) := by
  obtain ⟨C, hC, Rsource, hRsource, hsource⟩ :=
    exists_costaIndex_smoothSourceCutoff_displacement_annulus_bound
  obtain ⟨Rchart, hRchart, hcut⟩ :=
    exists_costaIndexGlobalSmoothLogCutoff_sourceChart_pullback_eq_uniform
  let p := costaIndexSaddleRegularPoint
  let χ := chartAt ℂ p
  let z₀ := χ p
  have hproj : costaTorusProjection z₀ = costaTorusProjection omega := by
    rw [show z₀ = chartAt ℂ p p from rfl, costa_source_chart_center]
    exact Quotient.out_eq (p : CostaParameterTorus)
  have hperiod : z₀ - omega ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp hproj
  let l : squareLattice := ⟨z₀ - omega, hperiod⟩
  have hcenter : z₀ = omega + (l : ℂ) := by
    dsimp [l, z₀]
    ring
  let R := min Rchart Rsource
  have hR : 0 < R := lt_min hRchart hRsource
  have htargetBall : ∀ z : ℂ,
      z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
        costaIndexSaddleRegularPoint) R →
      z ∈ (chartAt ℂ costaIndexSaddleRegularPoint).target := by
    intro z hz
    exact (hcut 0 z
      (Metric.ball_subset_ball (min_le_left _ _) hz)).1
  refine ⟨C, hC, R, hR, htargetBall, ?_⟩
  intro δ hδ hδone z hz hzTarget hinner houter
  have hchart := hcut δ z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hzreg : z ∈ costaRegularParameters := by
    have hprojection := costa_source_chart_inverse_projection p hzTarget
    have hdomain : ((χ.symm z : costaRegularTorusOpen) : CostaParameterTorus) ∈
        costaRegularTorusDomain := (χ.symm z).property
    rw [hprojection] at hdomain
    exact (mem_costaRegularTorusDomain z).mp hdomain
  let t := z - (l : ℂ)
  have hzt : t + (l : ℂ) = z := by
    dsimp [t]
    exact sub_add_cancel _ _
  have htreg : t ∈ costaRegularParameters := by
    rw [← hzt, costaRegularParameters_add_period l t] at hzreg
    exact hzreg
  have hdisplacement : ‖t - omega‖ = ‖z - z₀‖ := by
    apply congrArg norm
    rw [hcenter]
    dsimp [t]
    ring
  have htball : t ∈ ball omega Rsource := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm, hdisplacement, ← dist_eq_norm]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
  have hcover : costaEuclideanCover z = costaEuclideanCover t := by
    rw [← hzt]
    exact costaEuclideanCover_add_period htreg.1 l
  have hinnerT : δ ^ 2 < ‖costaEuclideanCover t‖ := by
    rw [← hcover]
    exact hinner
  have houterT : ‖costaEuclideanCover t‖ < δ := by
    rw [← hcover]
    exact houter
  have hsource' := hsource δ hδ hδone t htball htreg hinnerT houterT
  have hFderivAt : DifferentiableAt ℝ
      (fun w : ℂ ↦ costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z := by
    let radius := ‖costaEuclideanCover z‖
    have hradius : 0 < radius := lt_trans (sq_pos_of_pos hδ) (by simpa [radius] using hinner)
    have hcoverNe : costaEuclideanCover z ≠ 0 :=
      (norm_pos_iff).mp (by simpa [radius] using hradius)
    have hrad := hasFDerivAt_norm_comp
      (hasFDerivAt_costaEuclideanCover hzreg)
      hcoverNe
    have hprofile := costaIndexSmoothLogCutoffProfile_hasDerivAt_on_transition
      δ radius hδ hδone (by simpa [radius] using hinner)
        (by simpa [radius] using houter)
    exact (hprofile.comp_hasFDerivAt z hrad).differentiableAt
  have htranslation : HasFDerivAt (fun w : ℂ ↦ w + (l : ℂ))
      (1 : ℂ →L[ℝ] ℂ) t := (hasFDerivAt_id t).add_const _
  have hFderivAt' : DifferentiableAt ℝ
      (fun w : ℂ ↦ costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖)
      (t + (l : ℂ)) := by
    rw [hzt]
    exact hFderivAt
  have hchain := fderiv_fun_comp t hFderivAt' htranslation.differentiableAt
  have hcompose :
      fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover (w + (l : ℂ))‖) t =
      fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z := by
    calc
      _ = fderiv ℝ (fun w : ℂ ↦
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) (t + (l : ℂ)) ∘L
            fderiv ℝ (fun w : ℂ ↦ w + (l : ℂ)) t := hchain
      _ = _ := by
        rw [htranslation.fderiv, hzt]
        ext v
        simp
  have hperiodGerm :
      (fun w : ℂ ↦ costaIndexSmoothLogCutoffProfile δ
        ‖costaEuclideanCover (w + (l : ℂ))‖) =ᶠ[𝓝 t]
      (fun w : ℂ ↦ costaIndexSmoothLogCutoffProfile δ
        ‖costaEuclideanCover w‖) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds htreg] with w hw
    rw [costaEuclideanCover_add_period hw.1 l]
  have hperiodDeriv :
      fderiv ℝ (fun w : ℂ ↦ costaIndexSmoothLogCutoffProfile δ
        ‖costaEuclideanCover (w + (l : ℂ))‖) t =
      fderiv ℝ (fun w : ℂ ↦ costaIndexSmoothLogCutoffProfile δ
        ‖costaEuclideanCover w‖) t := hperiodGerm.fderiv_eq
  have hderivTranslate :
      fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z =
      fderiv ℝ (fun w : ℂ ↦
        costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) t := by
    exact hcompose.symm.trans hperiodDeriv
  have hbound := hsource'.2
  have hbound' :
      ‖fderiv ℝ (fun w : ℂ ↦
        costaIndexGlobalSmoothLogCutoff δ (χ.symm w)) z‖ ≤
        (4 * C) / (‖z - z₀‖ * Real.log (1 / δ)) := by
    calc
      _ = ‖fderiv ℝ (fun w : ℂ ↦
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) z‖ := by
            rw [hchart.2.2]
      _ = ‖fderiv ℝ (fun w : ℂ ↦
          costaIndexSmoothLogCutoffProfile δ ‖costaEuclideanCover w‖) t‖ := by
            rw [hderivTranslate]
      _ ≤ (4 * C) / (‖z - z₀‖ * Real.log (1 / δ)) := by
            simpa [hdisplacement] using hbound
  refine ⟨?_, hbound'⟩
  constructor
  · simpa [z₀, p, χ, hdisplacement] using hsource'.1.1
  · simpa [z₀, p, χ, hdisplacement] using hsource'.1.2

/-- On the whole preferred chart target, the source differential vanishes off
one true transition annulus for sufficiently small scales; on the annulus it
has the inverse-distance bound. The carrier chart, actual immersion radius,
and chart-target hypothesis stay explicit. -/
theorem exists_small_costaIndexGlobalSmoothLogCutoff_sourceChart_global_annulus_bound :
    ∃ C ε R : ℝ, 0 ≤ C ∧ 0 < ε ∧ 0 < R ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
        (∀ q : costaRegularTorusOpen,
          (q : CostaParameterTorus) ∉
            (Subtype.val : costaRegularTorusOpen → CostaParameterTorus) ''
              ((chartAt ℂ costaIndexSaddleRegularPoint).symm ''
                ball ((chartAt ℂ costaIndexSaddleRegularPoint)
                  costaIndexSaddleRegularPoint) R) →
          SteklovLean.ContGrad.grad J
            (costaIndexGlobalSmoothLogCutoff δ) q = 0) ∧
        (∀ z : ℂ,
          z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
            costaIndexSaddleRegularPoint) R →
          z ∈ (chartAt ℂ costaIndexSaddleRegularPoint).target) ∧
        ∀ z : ℂ,
          z ∈ (chartAt ℂ costaIndexSaddleRegularPoint).target →
          (fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
              ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z = 0) ∨
            (((2 / (3 * Real.pi)) * δ ^ 2 <
                ‖z - (chartAt ℂ costaIndexSaddleRegularPoint)
                    costaIndexSaddleRegularPoint‖ ∧
              ‖z - (chartAt ℂ costaIndexSaddleRegularPoint)
                  costaIndexSaddleRegularPoint‖ < (2 / Real.pi) * δ) ∧
             ‖fderiv ℝ (fun w : ℂ ↦ costaIndexGlobalSmoothLogCutoff δ
                ((chartAt ℂ costaIndexSaddleRegularPoint).symm w)) z‖ ≤
               (4 * C) /
                (‖z - (chartAt ℂ costaIndexSaddleRegularPoint)
                    costaIndexSaddleRegularPoint‖ * Real.log (1 / δ))) := by
  obtain ⟨C, hC, Ra, hRa, hRaTarget, hannulus⟩ :=
    exists_costaIndexGlobalSmoothLogCutoff_sourceChart_annulus_derivative_bound
  obtain ⟨R₀, hR₀, hsmallOutside⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_sourceChart_fderiv_eq_zero_outside_disk
  obtain ⟨Rsup, hRsup, hsmallSupport⟩ :=
    exists_small_costaIndexGlobalSmoothLogCutoff_sourceChart_disk_grad_support
  obtain ⟨Rs, hRs, hoff⟩ :=
    exists_costaIndexGlobalSmoothLogCutoff_sourceChart_fderiv_eq_zero_off_transition
  let R := min Ra (min Rs (min R₀ Rsup))
  have hR : 0 < R := lt_min hRa (lt_min hRs (lt_min hR₀ hRsup))
  have hRleRa : R ≤ Ra := min_le_left _ _
  have hRleRs : R ≤ Rs := le_trans (min_le_right Ra _) (min_le_left _ _)
  have hRleR₀ : R ≤ R₀ :=
    le_trans (min_le_right Ra _) (le_trans (min_le_right Rs _) (min_le_left _ _))
  have hRleRsup : R ≤ Rsup :=
    le_trans (min_le_right Ra _)
      (le_trans (min_le_right Rs _) (min_le_right _ _))
  obtain ⟨εout, hεout, houtside⟩ := hsmallOutside R hR hRleR₀
  obtain ⟨εsup, hεsup, hsupport⟩ := hsmallSupport R hR hRleRsup
  let ε := min εout εsup
  have hε : 0 < ε := lt_min hεout hεsup
  refine ⟨C, ε, R, hC, hε, hR, ?_⟩
  intro δ hδ hδone hδε
  have hδεout : δ ≤ εout := le_trans hδε (min_le_left _ _)
  have hδεsup : δ ≤ εsup := le_trans hδε (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro q hqnot
    exact hsupport δ hδ hδone hδεsup q hqnot
  · intro z hzR
    exact hRaTarget z (Metric.ball_subset_ball hRleRa hzR)
  · intro z hzTarget
    by_cases hzR : z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
      costaIndexSaddleRegularPoint) R
    · have hzRa : z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
        costaIndexSaddleRegularPoint) Ra :=
        Metric.ball_subset_ball hRleRa hzR
      have hzRs : z ∈ ball ((chartAt ℂ costaIndexSaddleRegularPoint)
        costaIndexSaddleRegularPoint) Rs :=
        Metric.ball_subset_ball hRleRs hzR
      by_cases hout : ‖costaEuclideanCover z‖ ≤ δ ^ 2 ∨
        δ ≤ ‖costaEuclideanCover z‖
      · exact Or.inl (hoff δ hδ hδone z hzRs hout)
      · have hinner : δ ^ 2 < ‖costaEuclideanCover z‖ := by
          exact lt_of_not_ge (fun h => hout (Or.inl h))
        have houter : ‖costaEuclideanCover z‖ < δ := by
          exact lt_of_not_ge (fun h => hout (Or.inr h))
        obtain ⟨hdisplacement, hbound⟩ :=
          hannulus δ hδ hδone z hzRa hzTarget hinner houter
        exact Or.inr ⟨hdisplacement, hbound⟩
    · exact Or.inl (houtside δ hδ hδone hδεout z hzTarget hzR)

end SteklovLean.Costa


