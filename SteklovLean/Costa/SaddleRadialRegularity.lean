module

public import SteklovLean.Costa.PhysicalSaddleLocalization

@[expose] public section

/-! Positive radial derivative of the actual Costa position squared near the
saddle, obtained from its computed differential and C1 regularity. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology ContDiff InnerProductSpace

lemma inner_pos_of_quarter_errors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v a b : E) (c : ℝ) (hc : 0 < c)
    (ha : ‖a‖ = c) (hv : ‖v-a‖ ≤ c/4) (hb : ‖b-a‖ ≤ c/4) :
    0 < ⟪v, b⟫_ℝ := by
  have hvnorm : ‖v‖ ≤ 5*c/4 := by
    have := norm_le_norm_sub_add v a
    linarith
  have hav : ‖a-v‖ ≤ c/4 := by simpa only [norm_sub_rev] using hv
  have hab : ‖a-b‖ ≤ c/4 := by simpa only [norm_sub_rev] using hb
  have hi₁ := (real_inner_le_norm (a-v) a).trans
    (mul_le_mul_of_nonneg_right hav (norm_nonneg a))
  have hi₂ := (real_inner_le_norm v (a-b)).trans
    (mul_le_mul hvnorm hab (norm_nonneg _) (by positivity))
  have he : ⟪a, a⟫_ℝ = ⟪a-v, a⟫_ℝ + ⟪v, a-b⟫_ℝ + ⟪v, b⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [real_inner_self_eq_norm_sq, ha] at he
  rw [ha] at hi₁
  nlinarith [sq_pos_of_pos hc]

lemma costaEuclideanPosition_eventually_radial_inner_pos :
    ∀ᶠ z in 𝓝 omega, z ≠ omega →
      0 < ⟪costaEuclideanCover z, costaEuclideanDifferential z (z-omega)⟫_ℝ := by
  have herr := (hasFDerivAt_costaEuclideanCover omega_mem_costaRegularParameters).isLittleO.bound
    (show 0 < Real.pi/4 by positivity)
  simp only [costaEuclideanCover_omega, sub_zero] at herr
  have hc : ContinuousAt (fun z => ‖fderiv ℝ costaEuclideanCover z -
      costaEuclideanDifferential omega‖) omega :=
    (((contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters).continuousAt_fderiv
      (by norm_num)).sub continuousAt_const).norm
  have hd₀ : ‖fderiv ℝ costaEuclideanCover omega - costaEuclideanDifferential omega‖ < Real.pi/4 := by
    rw [fderiv_costaEuclideanCover omega_mem_costaRegularParameters, sub_self, norm_zero]
    positivity
  have hd := hc.eventually (gt_mem_nhds hd₀)
  have hreg : ∀ᶠ z in 𝓝 omega, z ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters
  filter_upwards [herr, hd, hreg] with z hz hdz hreg
  intro hne
  have hp : 0 < Real.pi * ‖z-omega‖ :=
    mul_pos Real.pi_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  apply inner_pos_of_quarter_errors (costaEuclideanCover z)
    (costaEuclideanDifferential omega (z-omega))
    (costaEuclideanDifferential z (z-omega)) (Real.pi*‖z-omega‖) hp
    (costaEuclideanDifferential_omega_norm _)
  · nlinarith [hz]
  · rw [fderiv_costaEuclideanCover hreg] at hdz
    have hb := (costaEuclideanDifferential z - costaEuclideanDifferential omega).le_opNorm (z-omega)
    have hm := mul_le_mul_of_nonneg_right hdz.le (norm_nonneg (z-omega))
    change ‖costaEuclideanDifferential z (z-omega) - costaEuclideanDifferential omega (z-omega)‖ ≤ _ at hb
    nlinarith [hb.trans hm]

lemma hasFDerivAt_costaEuclideanPositionSq {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasFDerivAt (fun z => ‖costaEuclideanCover z‖^2)
      (2 • (innerSL ℝ (costaEuclideanCover z)).comp (costaEuclideanDifferential z)) z :=
  (hasFDerivAt_costaEuclideanCover hz).norm_sq

lemma costaEuclideanPositionSq_radial_derivative {z : ℂ} (hz : z ∈ costaRegularParameters) :
    fderiv ℝ (fun z => ‖costaEuclideanCover z‖^2) z (z-omega) =
      2 * ⟪costaEuclideanCover z, costaEuclideanDifferential z (z-omega)⟫_ℝ := by
  rw [(hasFDerivAt_costaEuclideanPositionSq hz).fderiv]
  simp

lemma costaEuclideanPositionSq_exists_radial_regular_radius :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball omega R,
      z ∈ costaRegularParameters ∧ (z ≠ omega →
        0 < fderiv ℝ (fun z => ‖costaEuclideanCover z‖^2) z (z-omega)) := by
  have hr : ∀ᶠ z in 𝓝 omega, z ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff.mp
    (hr.and costaEuclideanPosition_eventually_radial_inner_pos)
  refine ⟨R, hR, fun z hz => ?_⟩
  have hs := hb hz
  refine ⟨hs.1, fun hne => ?_⟩
  rw [costaEuclideanPositionSq_radial_derivative hs.1]
  exact mul_pos (by norm_num) (hs.2 hne)

def costaEuclideanPositionSqRadialRadius : ℝ :=
  (costaEuclideanPositionSq_exists_radial_regular_radius).choose

lemma costaEuclideanPositionSqRadialRadius_pos :
    0 < costaEuclideanPositionSqRadialRadius :=
  (costaEuclideanPositionSq_exists_radial_regular_radius).choose_spec.1

/-- The actual squared Costa position is strictly increasing along each
outgoing saddle ray on one common small parameter interval. This is a
consequence of the computed positive radial derivative, not an assumption of
star-shapedness. -/
theorem costaEuclideanPositionSq_radial_strictMonoOn (y : ℂ) (hy : ‖y‖ = 1) :
    StrictMonoOn (fun t : ℝ => ‖costaEuclideanCover (omega + t • y)‖ ^ 2)
      (Ioo 0 costaEuclideanPositionSqRadialRadius) := by
  let R := costaEuclideanPositionSqRadialRadius
  have hR : 0 < R := costaEuclideanPositionSqRadialRadius_pos
  have hradial :=
    (costaEuclideanPositionSq_exists_radial_regular_radius).choose_spec.2
  let γ : ℝ → ℂ := fun t => omega + t • y
  let P : ℂ → ℝ := fun z => ‖costaEuclideanCover z‖ ^ 2
  let f : ℝ → ℝ := (fun z : ℂ => ‖costaEuclideanCover z‖ ^ 2) ∘ γ
  have hγcont : Continuous γ := by
    change Continuous (fun t : ℝ => omega + t • y)
    fun_prop
  have hγball (t : ℝ) (ht : t ∈ Ioo 0 R) : γ t ∈ ball omega R := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖(omega + t • y) - omega‖ < R
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hy] using ht.2
  have hPcont : ContinuousOn (fun z : ℂ => ‖costaEuclideanCover z‖ ^ 2)
      (ball omega R) := by
    intro z hz
    exact ((contDiffAt_costaEuclideanCover (hradial z hz).1).continuousAt.norm.pow 2).continuousWithinAt
  have hfcont : ContinuousOn f (Ioo 0 R) := by
    change ContinuousOn (P ∘ γ) (Ioo 0 R)
    exact hPcont.comp hγcont.continuousOn hγball
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 R) : 0 < deriv f t := by
    let z := γ t
    have hz : z ∈ ball omega R := by simpa [z] using hγball t ht
    have hzne : z ≠ omega := by
      intro he
      have hty : t • y = 0 := by simpa [z, γ] using congrArg (fun w : ℂ => w - omega) he
      have := congrArg norm hty
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hy, norm_zero] at this
      have ht0 : t = 0 := by simpa using this
      exact (ne_of_gt ht.1) ht0
    have hrad := (hradial z hz).2 hzne
    have hrad' : 0 < fderiv ℝ P z (z - omega) := by
      simpa [P] using hrad
    have hzray : z - omega = t • y := by simp [z, γ]
    rw [hzray, map_smul] at hrad'
    have hprod : 0 < t * fderiv ℝ P z y := by
      simpa [smul_eq_mul] using hrad'
    have hPAt := hasFDerivAt_costaEuclideanPositionSq (hradial z hz).1
    have hγderiv : HasDerivAt γ y t := by
      simpa [γ] using (hasDerivAt_id t).smul_const y |>.const_add omega
    have hPderiv := hPAt.comp_hasDerivAt t hγderiv
    have hfd : deriv f t = fderiv ℝ P z y := by
      rw [hPAt.fderiv]
      simpa [f, z, P] using hPderiv.deriv
    rw [← hfd] at hprod
    exact (mul_pos_iff_of_pos_left ht.1).mp hprod
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioo 0 R) hfcont (by
    intro t ht
    exact hderiv t (by simpa only [interior_Ioo] using ht))
  exact hmono

lemma costaEuclideanPositionSq_exists_noncritical_radius :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball omega R, z ≠ omega →
      z ∈ costaRegularParameters ∧ fderiv ℝ (fun z => ‖costaEuclideanCover z‖^2) z ≠ 0 := by
  obtain ⟨R, hR, hb⟩ := costaEuclideanPositionSq_exists_radial_regular_radius
  refine ⟨R, hR, fun z hz hne => ⟨(hb z hz).1, ?_⟩⟩
  intro he
  have hp := (hb z hz).2 hne
  rw [he, zero_apply] at hp
  exact lt_irrefl _ hp


lemma costaEuclideanPosition_exists_noncritical_radius :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball omega R, z ≠ omega →
      z ∈ costaRegularParameters ∧ 0 < ‖costaEuclideanCover z‖ ∧
        ContDiffAt ℝ ∞ (fun z => ‖costaEuclideanCover z‖) z ∧
        fderiv ℝ (fun z => ‖costaEuclideanCover z‖) z ≠ 0 := by
  obtain ⟨R₁, hR₁, hb₁⟩ := costaEuclideanPositionSq_exists_noncritical_radius
  obtain ⟨R₂, hR₂, hb₂⟩ := costaEuclideanPositionScale_exists_radius
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun z hz hne => ?_⟩
  have hs := hb₁ z (Metric.ball_subset_ball (min_le_left _ _) hz) hne
  have hb := hb₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hp : 0 < ‖costaEuclideanCover z‖ :=
    (mul_pos (by positivity : 0 < Real.pi/2)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le hb.2.1
  have hsm := (contDiffAt_costaEuclideanCover hs.1).norm ℝ (norm_pos_iff.mp hp)
  refine ⟨hs.1, hp, hsm, ?_⟩
  intro he
  have hd := (hsm.differentiableAt (by norm_num)).hasFDerivAt.pow 2
  have hzsq := hd.fderiv
  rw [he, smul_zero] at hzsq
  exact hs.2 hzsq

/-- Every point of a sufficiently small physical punctured ball, globally
on the actual regular torus, has a noncritical saddle lift. Remote
components are excluded by the proved physical localization theorem. -/
lemma costa_exists_physical_radial_regular_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaSaddleScaleRho ∧
      ∀ q : costaRegularTorusOpen, 0 < ‖costaEuclideanTorusMap q‖ →
        ‖costaEuclideanTorusMap q‖ ≤ 4 * ρ →
        ∃ z : ℂ, costaTorusProjection z = q.val ∧ z ≠ omega ∧
          z ∈ costaRegularParameters ∧
          ContDiffAt ℝ ∞ (fun z => ‖costaEuclideanCover z‖) z ∧
          fderiv ℝ (fun z => ‖costaEuclideanCover z‖) z ≠ 0 := by
  obtain ⟨R, hR, hb⟩ := costaEuclideanPosition_exists_noncritical_radius
  have hS : costaTorusProjection '' ball omega R ∈ 𝓝 (costaTorusProjection omega) :=
    (isCoveringMap_costaTorusProjection.isOpenMap _ isOpen_ball).mem_nhds
      ⟨omega, mem_ball_self hR, rfl⟩
  obtain ⟨δ, hδ, hloc⟩ := costa_physical_sublevel_localization hHM hS
  let ρ := min costaSaddleScaleRho (δ / 8)
  have hρ : 0 < ρ := lt_min costaSaddleScaleRho_pos (by positivity)
  refine ⟨ρ, hρ, min_le_left _ _, fun q hqpos hq => ?_⟩
  have hqδ : ‖costaEuclideanTorusMap q‖ ≤ δ := by
    have : ρ ≤ δ / 8 := min_le_right _ _
    linarith
  obtain ⟨z, hz, he⟩ := hloc q hqδ
  have hreg : z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain z).mp
    change costaTorusProjection z ∈ costaRegularTorusDomain
    rw [he]
    exact q.property
  have hn : ‖costaEuclideanCover z‖ = ‖costaEuclideanTorusMap q‖ := by
    have hn := (costaTorusPositionNorm_coe hreg).symm.trans
      (congrArg costaTorusPositionNorm he)
    exact hn
  have hne : z ≠ omega := by
    intro hez
    rw [hez, costaEuclideanCover_omega, norm_zero] at hn
    linarith
  have hs := hb z hz hne
  exact ⟨z, he, hne, hs.1, hs.2.2.1, hs.2.2.2⟩

end SteklovLean.Costa
