module

public import SteklovLean.Costa.ActualBoundaryAngleArclength
public import SteklovLean.Costa.UniformBoundaryHessianTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped ContDiff Manifold Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

lemma exists_short_periodic_angle_representatives
    {s t : ℝ}
    (hs : s ∈ Icc 0 (2 * Real.pi))
    (ht : t ∈ Icc 0 (2 * Real.pi)) :
    ∃ s' t' : ℝ, |s' - t'| ≤ Real.pi ∧
      (s' = s ∨ s' = s - 2 * Real.pi) ∧
      (t' = t ∨ t' = t - 2 * Real.pi) := by
  by_cases hshort : |s - t| ≤ Real.pi
  · exact ⟨s, t, hshort, Or.inl rfl, Or.inl rfl⟩
  have hlong : Real.pi < |s - t| := lt_of_not_ge hshort
  by_cases hst : s ≤ t
  · have hgap : Real.pi < t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hlong
      nlinarith [hlong]
    refine ⟨s, t - 2 * Real.pi, ?_, Or.inl rfl, Or.inr rfl⟩
    have hnonneg : 0 ≤ s - (t - 2 * Real.pi) := by
      nlinarith [hs.1, ht.2, Real.pi_pos]
    rw [abs_of_nonneg hnonneg]
    nlinarith [hs.1, ht.2, hgap, Real.pi_pos]
  · have hts : t ≤ s := le_of_not_ge hst
    have hgap : Real.pi < s - t := by
      rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hlong
      nlinarith [hlong]
    refine ⟨s - 2 * Real.pi, t, ?_, Or.inr rfl, Or.inl rfl⟩
    have hnonpos : (s - 2 * Real.pi) - t ≤ 0 := by
      nlinarith [hs.2, ht.1, Real.pi_pos]
    rw [abs_of_nonpos hnonpos]
    nlinarith [hs.2, ht.1, hgap, Real.pi_pos]

/-- One lift simultaneously controls speed and shortest angular separation. -/
theorem costaFrontier_speed_chord (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ (∀ t, ‖deriv z t‖ ≤ ε) ∧
      ∃ hf : ∀ t, costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε),
      ∀ p r : CostaPhysicalHoleBoundary ε, ∃ a b : ℝ,
        costaPhysicalHoleFrontierCurve ε z hf a = p ∧
        costaPhysicalHoleFrontierCurve ε z hf b = r ∧
        (ε / Real.pi ^ 2) * |a - b| ≤ dist p r := by
  obtain ⟨d, hd, hu⟩ := saddleRescaledSphereLevel_global_article_boundary_speed_upper_bound
  obtain ⟨e, he, hdistance⟩ :=
    costaPhysicalHoleBoundary_article_curve_quotient_distance_lower_bound hHM
  obtain ⟨f, hf, hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min d (min e f), by positivity, ?_⟩
  intro ε hε h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨hεdistance',hεroot'⟩ := lt_min_iff.mp h₂
  obtain ⟨radiusH, _, _, hspecH, hspeed⟩ := hu ε hε h₁ 1 (by simp)
  obtain ⟨radiusG, _hradiusG, _hperiodG, hspecG, _harticleSmoothG,
      harticlePeriodG, hfrontG, hcoverageG, hshortG⟩ :=
    hdistance ε hε hεdistance'
  have hradiusEq (t : ℝ) : radiusH t = radiusG t := by
    obtain ⟨_r₀, _hr₀, hunique⟩ := hroot ε hε hεroot'
      (saddleUnitCircleDirection (1 : ℂ) t)
      (saddleUnitCircleDirection_norm (by norm_num) t)
    exact (hunique (radiusH t) (hspecH t)).trans
      (hunique (radiusG t) (hspecG t)).symm
  have harticleEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusH (1 : ℂ) =
        saddleRescaledBoundaryArticleCoordinate ε radiusG (1 : ℂ) := by
    funext t
    simp only [saddleRescaledBoundaryArticleCoordinate]
    rw [hradiusEq t]
  let zG : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
    saddleRescaledBoundaryArticleCoordinate ε radiusG (1 : ℂ) t
  let qG : ℝ → CostaPhysicalHoleBoundary ε :=
    costaPhysicalHoleFrontierCurve ε zG hfrontG
  have hqGperiod (t : ℝ) : qG (t + 2 * Real.pi) = qG t := by
    apply Subtype.ext
    change costaTorusProjection
      (omega + ((ε / Real.pi : ℝ) : ℂ) *
        saddleRescaledBoundaryArticleCoordinate ε radiusG (1 : ℂ)
          (t + 2 * Real.pi)) =
      costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radiusG (1 : ℂ) t)
    rw [harticlePeriodG t]
  have hqGprev (t : ℝ) : qG (t - 2 * Real.pi) = qG t := by
    have h := hqGperiod (t - 2 * Real.pi)
    have ht : t - 2 * Real.pi + 2 * Real.pi = t := by ring
    rw [ht] at h
    exact h.symm
  rw [harticleEq] at hspeed
  refine ⟨zG, by unfold zG; fun_prop, ?_, hfrontG, ?_⟩
  · intro t
    unfold zG
    rw [deriv_const_add, deriv_const_mul_field, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left (hspeed t) (by positivity)).trans (by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hε.le)
  · intro p r
    obtain ⟨s, hs, hps⟩ := hcoverageG p.val p.property
    obtain ⟨t, ht, hrt⟩ := hcoverageG r.val r.property
    have hqsp : qG s = p := by
      apply Subtype.ext
      change costaTorusProjection (zG s) = p.val
      exact hps.symm
    have hqtr : qG t = r := by
      apply Subtype.ext
      change costaTorusProjection (zG t) = r.val
      exact hrt.symm
    obtain ⟨s', t', hst', hsrep, htrep⟩ :=
      exists_short_periodic_angle_representatives hs ht
    have hqss' : qG s' = qG s := by
      rcases hsrep with hrep | hrep
      · rw [hrep]
      · rw [hrep]
        exact hqGprev s
    have hqtt' : qG t' = qG t := by
      rcases htrep with hrep | hrep
      · rw [hrep]
      · rw [hrep]
        exact hqGprev t
    have hqsp' : qG s' = p := hqss'.trans hqsp
    have hqtr' : qG t' = r := hqtt'.trans hqtr
    have hchord : (ε / Real.pi ^ 2) * |s' - t'| ≤
        dist (qG s') (qG t') := by
      simpa [qG, zG] using hshortG s' t' hst'
    exact ⟨s', t', hqsp', hqtr', by rwa [hqsp', hqtr'] at hchord⟩

open Manifold
open scoped NNReal Manifold ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace

theorem costaFrontier_flat_derivative (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ t, costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (s : ℝ) :
    let := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    let q := costaPhysicalHoleFrontierCurve ε z hfront
    costaBoundaryFlatDifferential hHM ε hε hεatlas (q s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) = deriv z s := by
    intro _ q
    let := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    have hqmdiff := fun t => (contMDiffAt_costaPhysicalHoleFrontierCurve hHM ε hε hεatlas
      z hz hfront t).mdifferentiableAt (by simp)
    obtain ⟨p, hp, hproj⟩ := isLocalHomeomorph_costaTorusProjection (z s)
    have hpz : p (z s) = (q s).val := by
      change p (z s) = costaTorusProjection (z s)
      exact congrFun hproj.symm (z s)
    have htarget : (q s).val ∈ p.target := hpz ▸ p.map_source hp
    let L : CostaPhysicalHoleBoundary ε → ℂ := fun r => p.symm r.val
    have hL : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L (q s) := by
      have hInv := contMDiffAt_costa_cover_inverse p hproj.symm (q s).val htarget
      have hinc := (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hεatlas) (q s)
      simpa only [L, Function.comp_def] using hInv.comp (q s) hinc
    have hprojNear : ∀ᶠ r : CostaPhysicalHoleBoundary ε in 𝓝 (q s),
        costaTorusProjection (L r) = r.val := by
      have hnear := continuousAt_subtype_val.eventually
        (p.open_target.mem_nhds htarget)
      filter_upwards [hnear] with r hr
      calc
        costaTorusProjection (p.symm r.val) = p (p.symm r.val) := by rw [hproj]
        _ = r.val := p.right_inv hr
    have hLiftEq : (L ∘ q) =ᶠ[𝓝 s] z := by
      have hnear := hz.continuous.continuousAt.eventually (p.open_source.mem_nhds hp)
      filter_upwards [hnear] with u hu
      calc
        p.symm (costaTorusProjection (z u)) = p.symm (p (z u)) := by rw [hproj]
        _ = z u := p.left_inv hu
    have hLiftDeriv : deriv (L ∘ q) s = deriv z s := hLiftEq.deriv_eq
    have hqdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s := hqmdiff s
    have hcompL := mfderiv_comp_apply (g := L) s
      (hL.mdifferentiableAt (by simp)) hqdiff (1 : ℝ)
    have hLiftMFDeriv' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (L ∘ q) s 1 = deriv (L ∘ q) s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (f := L ∘ q) (x := s)
    have hLiftMFDeriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) = deriv z s := by
      exact hcompL.symm.trans (hLiftMFDeriv'.trans hLiftDeriv)
    rw [costaBoundaryFlatDifferential_eq_lift hHM ε hε hεatlas
      (q s) L hL hprojNear]
    exact hLiftMFDeriv

lemma lip_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (K : NNReal) (hd : Differentiable ℝ f) (hb : ∀ s, ‖deriv f s‖ ≤ K)
    (x y : ℝ) : ‖f x - f y‖ ≤ K * |x-y| := by
  have hl : LipschitzWith K f := lipschitzWith_of_nnnorm_fderiv_le hd (fun s => by
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ f s‖ ≤ K
    rw [← norm_deriv_eq_norm_fderiv]
    exact hb s)
  exact hl.norm_sub_le x y

lemma chord_scalar {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a / Real.pi ^ 2 * c ≤ d) (hv : e ≤ b * c) :
    a * e ≤ Real.pi ^ 2 * b * d := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hc
  exact (mul_le_mul_of_nonneg_left hv ha).trans (by
    linarith only [mul_le_mul_of_nonneg_left hc hb])

theorem costaBoundaryGradient_scaled_lipschitz (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ α (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
      let G := costaWeightedSourceBoundaryGradient hHM ε hε α u
      ∀ p r, ε * ‖G p - G r‖ ≤ Real.pi ^ 2 * ‖u‖ * dist p r := by
  obtain ⟨a,ha,hle,hg⟩ := costa_exists_weighted_boundary_gradient_C1_radius hHM
  obtain ⟨b,hb,_,hd⟩ := costa_exists_weighted_boundary_gradient_differential_radius hHM
  obtain ⟨c,hc,hcurve⟩ := costaFrontier_speed_chord hHM
  refine ⟨min (min a b) (min c (costaArticleScaleRadius hHM)),
    lt_min (lt_min ha hb) (lt_min hc (costaArticleScaleRadius_pos hHM)),?_⟩
  intro ε hε h α u G p r
  simp only [lt_min_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,hscale⟩ := h
  obtain ⟨z,hz,hspeed,hfront,hpair⟩ := hcurve ε hε h₃
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let hεatlas := h₁.trans_le hle
  let := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  have hqmdiff (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s :=
    (contMDiffAt_costaPhysicalHoleFrontierCurve hHM ε hε hεatlas
      z hz hfront s).mdifferentiableAt (by simp)
  have hG (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) G (q s) :=
    (hg ε hε h₁ α u (q s)).mdifferentiableAt (by norm_num)
  have hbound (s : ℝ) : ‖deriv (G ∘ q) s‖ ≤ ‖u‖ := by
    have hflatCurve := costaFrontier_flat_derivative hHM ε hε hεatlas z hz hfront s
    have hchain := mfderiv_comp_apply (g := ⇑G) (f := q) s (hG s) (hqmdiff s) (1 : ℝ)
    have he : deriv (G ∘ q) s = mvfderiv 𝓘(ℝ, ℝ) G (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) := by
      refine Eq.trans ?_ hchain
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := G ∘ q) (x := s)).symm
    let B := costaWeightedSourceBoundaryHessian hHM ε hε α u
    have he' : deriv (G ∘ q) s = B (q s) (deriv z s) := by
      rw [he, ← hflatCurve]
      exact DFunLike.congr_fun (hd ε hε h₂ α u (q s)).1 _
    rw [he']
    refine ((B (q s)).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hspeed s)
      (norm_nonneg _)).trans ?_)
    rw [mul_comm]
    exact costaBoundaryHessian_scaled_sup hHM ε hε hscale α u (q s)
  have hdiff : Differentiable ℝ (G ∘ q) := fun s =>
    mdifferentiableAt_iff_differentiableAt.mp ((hG s).comp s (hqmdiff s))
  obtain ⟨x,y,hx,hy,hxy⟩ := hpair p r
  have hv := lip_deriv (G ∘ q) ‖u‖₊ hdiff hbound x y
  change ‖G (q x) - G (q y)‖ ≤ ‖u‖ * ‖x - y‖ at hv
  change q x = p at hx
  change q y = r at hy
  rw [hx,hy,Real.norm_eq_abs] at hv
  exact chord_scalar hε.le (norm_nonneg u) hxy hv
end SteklovLean.Costa
