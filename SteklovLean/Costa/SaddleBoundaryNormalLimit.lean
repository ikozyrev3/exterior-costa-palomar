module

public import SteklovLean.Costa.PhysicalHoleRobinCovariance

@[expose] public section

/-! The actual position-level conormal approaches the radial conormal at the Costa saddle. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology InnerProductSpace

/-- A continuous map has a single local modulus when its base point ranges
over a compact set; the comparison point may lie just outside that set. -/
lemma exists_uniform_local_continuity_radius
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) (f : X → Y)
    (hf : ∀ x ∈ s, ContinuousAt f x) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∀ y, dist y x < δ → dist (f y) (f x) < η := by
  classical
  have hlocal (x : X) (hx : x ∈ s) :
      ∃ r : ℝ, 0 < r ∧ ∀ ⦃y : X⦄, dist y x < r → dist (f y) (f x) < η / 3 :=
    (Metric.continuousAt_iff.mp (hf x hx)) (η / 3) (by linarith)
  let r : X → ℝ := fun x => if hx : x ∈ s then Classical.choose (hlocal x hx) else 1
  have hrpos (x : X) (hx : x ∈ s) : 0 < r x := by
    simp only [r, dif_pos hx]
    exact (Classical.choose_spec (hlocal x hx)).1
  have hrnear (x : X) (hx : x ∈ s) {y : X} (hxy : dist y x < r x) :
      dist (f y) (f x) < η / 3 := by
    have hr := Classical.choose_spec (hlocal x hx)
    have hxy' := hxy
    simp only [r, dif_pos hx] at hxy'
    exact hr.2 hxy'
  have hopen : ∀ x ∈ s, IsOpen (Metric.ball x (r x / 2)) := by
    intro x hx
    exact Metric.isOpen_ball
  have hcover : s ⊆ ⋃ x ∈ s, Metric.ball x (r x / 2) := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hx,
      Metric.mem_ball_self (half_pos (hrpos x hx))⟩⟩
  obtain ⟨u, hu, huf, huc⟩ := hs.elim_finite_subcover_image (b := s) hopen hcover
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (huc hx₀)
  obtain ⟨haU, _⟩ := Set.mem_iUnion.mp ha
  have ha : a ∈ u := haU
  have hune : u.Nonempty := ⟨a, ha⟩
  obtain ⟨a₀, ha₀, hamin⟩ := Set.exists_min_image u (fun x => r x / 2) huf hune
  let δ := r a₀ / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    exact half_pos (hrpos a₀ (hu ha₀))
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hyδ
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (huc hx)
  obtain ⟨hbU, hxb⟩ := Set.mem_iUnion.mp hb
  have hbx : dist x b < r b / 2 := hxb
  have hyb : dist y b < r b := by
    calc
      dist y b ≤ dist y x + dist x b := dist_triangle y x b
      _ < δ + r b / 2 := add_lt_add hyδ hbx
      _ ≤ r b := by
        dsimp [δ]
        have := hamin b hbU
        linarith
  have hyf := hrnear b (hu hbU) hyb
  have hxb' : dist x b < r b := by
    have := hrpos b (hu hbU)
    linarith
  have hxf := hrnear b (hu hbU) hxb'
  have htri := dist_triangle (f y) (f b) (f x)
  have hfbx : dist (f b) (f x) < η / 3 := by
    rw [dist_comm]
    exact hxf
  calc
    dist (f y) (f x) ≤ dist (f y) (f b) + dist (f b) (f x) := htri
    _ < η := by linarith

/-- Differential of the norm of a nonzero Hilbert-space-valued map. -/
lemma hasFDerivAt_norm_comp
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : X → E} {D : X →L[ℝ] E} {x : X}
    (hF : HasFDerivAt F D x) (hne : F x ≠ 0) :
    HasFDerivAt (fun z => ‖F z‖)
      ((‖F x‖)⁻¹ • (innerSL ℝ (F x)).comp D) x := by
  have hs := hF.norm_sq
  have hne2 : ‖F x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hsqrt := (Real.hasDerivAt_sqrt hne2).comp_hasFDerivAt x hs
  have hrewrite : (fun z => Real.sqrt (‖F z‖ ^ 2)) = (fun z => ‖F z‖) := by
    funext z
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  change HasFDerivAt (fun z => Real.sqrt (‖F z‖ ^ 2)) _ _ at hsqrt
  rw [hrewrite] at hsqrt
  have hroot : Real.sqrt (‖F x‖ ^ 2) = ‖F x‖ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hroot] at hsqrt
  convert hsqrt using 1
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply]
    field_simp [norm_ne_zero_iff.mpr hne] <;> ring

lemma costaEuclideanDifferential_omega_inner (y v : ℂ) :
    inner ℝ (costaEuclideanDifferential omega y) (costaEuclideanDifferential omega v) =
      Real.pi ^ 2 * inner ℝ y v := by
  rw [costaEuclideanDifferential_omega_apply, costaEuclideanDifferential_omega_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_three, real_inner_eq_re_inner, RCLike.inner_apply]
  ring

lemma costaCover_radial_quotient_tendsto (y : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • costaEuclideanCover (omega + t • y))
      (𝓝[>] 0) (𝓝 (costaEuclideanDifferential omega y)) := by
  have h := (hasFDerivAt_costaEuclideanCover omega_mem_costaRegularParameters).hasLineDerivAt y
  have ht := h.tendsto_slope_zero_right
  convert ht using 1
  simp [costaEuclideanCover_omega]

/-- The first-order position quotient converges uniformly over all unit
directions at the Costa saddle. This is the joint scale-direction statement
needed before passing any nonlinear operation, such as normalizing the level
covector, through the limit. -/
theorem costaCover_radial_quotient_uniform_saddle_sphere
    (η : ℝ) (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ‖t⁻¹ • costaEuclideanCover (omega + t • y) -
        costaEuclideanDifferential omega y‖ < η := by
  have hη' : 0 < η / 2 := by positivity
  have h := (hasFDerivAt_costaEuclideanCover omega_mem_costaRegularParameters).isLittleO.bound hη'
  simp only [costaEuclideanCover_omega, sub_zero] at h
  obtain ⟨t₀, ht₀, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht ht₀ y hy
  let z : ℂ := omega + t • y
  have hzdisp : z - omega = t • y := by simp [z]
  have hrad : ‖z - omega‖ = t := by
    simp [z, Real.norm_eq_abs, abs_of_pos ht, hy]
  have hz : z ∈ Metric.ball omega t₀ := by
    rw [Metric.mem_ball, dist_eq_norm, hrad]
    exact ht₀
  have herr := hball (by simpa only [Metric.mem_ball] using hz)
  have hrescale : t⁻¹ • costaEuclideanCover z -
      costaEuclideanDifferential omega y =
        t⁻¹ • (costaEuclideanCover z -
          costaEuclideanDifferential omega (z - omega)) := by
    rw [smul_sub]
    congr 1
    rw [hzdisp, map_smul, smul_smul,
      inv_mul_cancel₀ (ne_of_gt ht), one_smul]
  rw [hrescale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have herr' : ‖costaEuclideanCover z -
        costaEuclideanDifferential omega (z - omega)‖ ≤ (η / 2) * t := by
    simpa [hrad] using herr
  calc
    t⁻¹ * ‖costaEuclideanCover z -
        costaEuclideanDifferential omega (z - omega)‖ ≤ t⁻¹ * ((η / 2) * t) :=
      mul_le_mul_of_nonneg_left herr' (inv_nonneg.mpr ht.le)
    _ = η / 2 := by field_simp
    _ < η := by linarith

/-- The actual outward conormal of the Costa position-norm level converges to
`-y` along every fixed unit saddle ray. This is the conormal limit for the
actual immersion, before choosing the torus presentation of the boundary. -/
theorem costaPositionNormOutwardNormal_tendsto_saddle_ray
    (y : ℂ) (hy : ‖y‖ = 1) :
    Tendsto
      (fun t : ℝ => complexCovectorUnitOutward
        (fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖) (omega + t • y)))
      (𝓝[>] 0) (𝓝 (-y)) := by
  let D0 := costaEuclideanDifferential omega
  let A : ℝ → CostaAmbient := fun t => t⁻¹ • costaEuclideanCover (omega + t • y)
  let D : ℝ → (ℂ →L[ℝ] CostaAmbient) := fun t =>
    fderiv ℝ costaEuclideanCover (omega + t • y)
  have hA : Tendsto A (𝓝[>] 0) (𝓝 (D0 y)) := by
    simpa [A, D0] using costaCover_radial_quotient_tendsto y
  have hA0 : ‖D0 y‖ ≠ 0 := by
    rw [costaEuclideanDifferential_omega_norm, hy]
    exact ne_of_gt (by positivity)
  have hline : HasDerivAt (fun t : ℝ => omega + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add omega
  have hparam : Tendsto (fun t : ℝ => omega + t • y) (𝓝[>] 0) (𝓝 omega) := by
    have hle : 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
    simpa using hline.continuousAt.tendsto.mono_left hle
  have hD : Tendsto D (𝓝[>] 0) (𝓝 D0) := by
    have hcont :=
      (contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters).continuousAt_fderiv
        (by norm_num)
    have ht := hcont.tendsto.comp hparam
    change Tendsto (fun t : ℝ =>
      fderiv ℝ costaEuclideanCover (omega + t • y)) (𝓝[>] 0) _ at ht
    simpa [D, D0, fderiv_costaEuclideanCover omega_mem_costaRegularParameters] using ht
  let K : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) → (ℂ →L[ℝ] ℝ) := fun p =>
    (‖p.1‖)⁻¹ • (innerSL ℝ p.1).comp p.2
  have hK : ContinuousAt K (D0 y, D0) := by
    have hnorm : ContinuousAt
        (fun p : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) => ‖p.1‖) (D0 y, D0) := by
      fun_prop
    have hinv : ContinuousAt
        (fun p : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) => ‖p.1‖⁻¹) (D0 y, D0) :=
      hnorm.inv₀ hA0
    fun_prop
  have hAD : Tendsto (fun t => (A t, D t)) (𝓝[>] 0) (𝓝 (D0 y, D0)) :=
    hA.prodMk_nhds hD
  have hKlim := hK.tendsto.comp hAD
  change Tendsto (fun t => K (A t, D t)) (𝓝[>] 0) _ at hKlim
  have hposA : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ‖A t‖ := by
    have hp : 0 < ‖D0 y‖ := by
      rw [costaEuclideanDifferential_omega_norm, hy]
      positivity
    exact hA.norm.eventually (Ioi_mem_nhds hp)
  have hreg : ∀ᶠ t : ℝ in 𝓝[>] 0,
      omega + t • y ∈ costaRegularParameters := by
    filter_upwards [hparam.eventually
      (isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters)] with t ht
    exact ht
  have hformula : (fun t : ℝ => fderiv ℝ
      (fun z : ℂ => ‖costaEuclideanCover z‖) (omega + t • y)) =ᶠ[𝓝[>] 0]
      (fun t => K (A t, D t)) := by
    filter_upwards [hposA, hreg, self_mem_nhdsWithin] with t hAt hregt ht
    have htpos : 0 < t := by simpa using ht
    have hFne : costaEuclideanCover (omega + t • y) ≠ 0 := by
      have hrel : costaEuclideanCover (omega + t • y) = t • A t := by
        dsimp [A]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
      rw [hrel]
      exact smul_ne_zero (ne_of_gt ht) (norm_pos_iff.mp hAt)
    have hderiv := hasFDerivAt_norm_comp
      (hasFDerivAt_costaEuclideanCover hregt) hFne
    have hDval : D t = costaEuclideanDifferential (omega + t • y) := by
      change fderiv ℝ costaEuclideanCover (omega + t • y) = _
      rw [fderiv_costaEuclideanCover hregt]
    have hFval : costaEuclideanCover (omega + t • y) = t • A t := by
      dsimp [A]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
    have hscaled : fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖)
        (omega + t • y) = K (A t, D t) := by
      rw [hderiv.fderiv, ← hDval]
      dsimp [K]
      change (‖costaEuclideanCover (omega + t • y)‖)⁻¹ •
          (innerSL ℝ (costaEuclideanCover (omega + t • y))).comp (D t) =
        (‖A t‖)⁻¹ • (innerSL ℝ (A t)).comp (D t)
      rw [hFval, norm_smul, Real.norm_eq_abs, abs_of_pos ht, map_smul]
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
      field_simp [ne_of_gt htpos, norm_ne_zero_iff.mpr (norm_pos_iff.mp hAt)]
    exact hscaled
  have hlim := hKlim.congr' hformula.symm
  have hK0 : K (D0 y, D0) = (Real.pi : ℝ) • innerSL ℝ y := by
    apply ContinuousLinearMap.ext
    intro v
    simp [K, D0, costaEuclideanDifferential_omega_inner,
      costaEuclideanDifferential_omega_norm, hy]
    field_simp [Real.pi_ne_zero] <;> ring
  have hcovlim : Tendsto
      (fun t : ℝ => fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖) (omega + t • y))
      (𝓝[>] 0) (𝓝 ((Real.pi : ℝ) • innerSL ℝ y)) := by
    simpa [hK0] using hlim
  have hnormalcont : ContinuousAt complexCovectorUnitOutward
      ((Real.pi : ℝ) • innerSL ℝ y) := by
    have hnorm : ‖(Real.pi : ℝ) • innerSL ℝ y‖ = Real.pi := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, innerSL_apply_norm, hy]
      ring
    have hne : (Real.pi : ℝ) • innerSL ℝ y ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hnorm]; exact Real.pi_pos.ne')
    exact (complexCovectorUnitOutward_contDiffAt _ hne).continuousAt
  have hgrad : complexCovectorGradientVector ((Real.pi : ℝ) • innerSL ℝ y) =
      Real.pi • y := by
    apply Complex.ext
    · simp [complexCovectorGradientVector, innerSL_apply_apply,
        real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    · simp [complexCovectorGradientVector, innerSL_apply_apply,
        real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  have hout : complexCovectorUnitOutward ((Real.pi : ℝ) • innerSL ℝ y) = -y := by
    rw [complexCovectorUnitOutward_eq_neg_gradient, hgrad]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos, hy]
  have hunit := hnormalcont.tendsto.comp hcovlim
  change Tendsto (fun t : ℝ => complexCovectorUnitOutward
    (fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖) (omega + t • y)))
    (𝓝[>] 0) _ at hunit
  simpa [hout] using hunit

/-- The actual position-level outward conormal converges uniformly over the
unit directions at the Costa saddle. Compactness is used on the limiting
position/differential pairs, while both entries of the actual pair are
controlled uniformly by the Fréchet remainder and continuity of the
differential. -/
theorem costaPositionNormOutwardNormal_uniform_saddle_sphere
    (η : ℝ) (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ‖complexCovectorUnitOutward
        (fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖) (omega + t • y)) + y‖ < η := by
  let D0 := costaEuclideanDifferential omega
  let P : ℂ → CostaAmbient × (ℂ →L[ℝ] CostaAmbient) := fun y => (D0 y, D0)
  let K : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) → (ℂ →L[ℝ] ℝ) := fun p =>
    (‖p.1‖)⁻¹ • (innerSL ℝ p.1).comp p.2
  let G : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) → ℂ := fun p =>
    complexCovectorUnitOutward (K p)
  let S : Set (CostaAmbient × (ℂ →L[ℝ] CostaAmbient)) :=
    (Metric.sphere (0 : ℂ) 1).image P
  have hPcont : Continuous P := by fun_prop
  have hS : IsCompact S :=
    (isCompact_sphere (0 : ℂ) 1).image hPcont
  have hSne : S.Nonempty := by
    refine ⟨P 1, Set.mem_image_of_mem P ?_⟩
    change dist (1 : ℂ) 0 = 1
    simp
  have hK0 (y : ℂ) (hy : ‖y‖ = 1) :
      K (P y) = (Real.pi : ℝ) • innerSL ℝ y := by
    apply ContinuousLinearMap.ext
    intro v
    simp [K, P, D0, costaEuclideanDifferential_omega_inner,
      costaEuclideanDifferential_omega_norm, hy]
    field_simp [Real.pi_ne_zero] <;> ring
  have htarget (y : ℂ) (hy : ‖y‖ = 1) : G (P y) = -y := by
    change complexCovectorUnitOutward (K (P y)) = -y
    rw [hK0 y hy]
    have hnorm : ‖(Real.pi : ℝ) • innerSL ℝ y‖ = Real.pi := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, innerSL_apply_norm, hy]
      ring
    have hne : (Real.pi : ℝ) • innerSL ℝ y ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hnorm]; exact Real.pi_pos.ne')
    have hgrad : complexCovectorGradientVector ((Real.pi : ℝ) • innerSL ℝ y) =
        Real.pi • y := by
      apply Complex.ext
      · simp [complexCovectorGradientVector, innerSL_apply_apply,
          real_inner_eq_re_inner ℂ, RCLike.inner_apply]
      · simp [complexCovectorGradientVector, innerSL_apply_apply,
          real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    rw [complexCovectorUnitOutward_eq_neg_gradient, hgrad]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos, hy]
  have hGcont : ∀ q ∈ S, ContinuousAt G q := by
    intro q hq
    obtain ⟨y, hyS, rfl⟩ := (Set.mem_image P _ q).mp hq
    have hy : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hyS
    have hA0 : ‖D0 y‖ ≠ 0 := by
      rw [costaEuclideanDifferential_omega_norm, hy]
      exact ne_of_gt (by positivity)
    have hnorm : ‖(Real.pi : ℝ) • innerSL ℝ y‖ = Real.pi := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, innerSL_apply_norm, hy]
      ring
    have hKne : K (P y) ≠ 0 := by
      rw [hK0 y hy]
      exact norm_ne_zero_iff.mp (by rw [hnorm]; exact Real.pi_pos.ne')
    have hKcont : ContinuousAt K (P y) := by
      have hn : ContinuousAt
          (fun p : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) => ‖p.1‖) (P y) := by
        fun_prop
      have hi : ContinuousAt
          (fun p : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) => ‖p.1‖⁻¹) (P y) :=
        hn.inv₀ hA0
      fun_prop
    exact (complexCovectorUnitOutward_contDiffAt _ hKne).continuousAt.comp hKcont
  obtain ⟨ρ, hρ, hGnear⟩ :=
    exists_uniform_local_continuity_radius hS hSne G hGcont η hη
  have hAη : 0 < ρ / 2 := by positivity
  obtain ⟨rA, hrA, hAuniform⟩ :=
    costaCover_radial_quotient_uniform_saddle_sphere (ρ / 2) hAη
  obtain ⟨r₀, hr₀, hscale⟩ := costaEuclideanPositionScale_exists_radius
  have hDcont : ContinuousAt
      (fun z : ℂ => fderiv ℝ costaEuclideanCover z) omega :=
    (contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters).continuousAt_fderiv
      (by norm_num)
  obtain ⟨rD, hrD, hDnear⟩ :=
    Metric.continuousAt_iff.mp hDcont (ρ / 2) hAη
  let t₀ := min (min rA rD) r₀
  have ht₀ : 0 < t₀ := by
    dsimp [t₀]
    exact lt_min (lt_min hrA hrD) hr₀
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht htt₀ y hy
  have htA : t < rA := by
    dsimp [t₀] at htt₀
    exact lt_of_lt_of_le htt₀ (le_trans (min_le_left _ _) (min_le_left _ _))
  have htD : t < rD := by
    dsimp [t₀] at htt₀
    exact lt_of_lt_of_le htt₀ (le_trans (min_le_left _ _) (min_le_right _ _))
  have htr₀ : t < r₀ := by
    dsimp [t₀] at htt₀
    exact lt_of_lt_of_le htt₀ (min_le_right _ _)
  let z : ℂ := omega + t • y
  have hrad : ‖z - omega‖ = t := by
    simp [z, Real.norm_eq_abs, abs_of_pos ht, hy]
  have hzball : z ∈ Metric.ball omega r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, hrad]
    exact htr₀
  have hlocal := hscale z hzball
  have hradpos : 0 < ‖z - omega‖ := by rw [hrad]; exact ht
  have hzne : z ≠ omega := by
    intro he
    have hz0 : z - omega = 0 := sub_eq_zero.mpr he
    rw [hz0, norm_zero] at hradpos
    exact (lt_irrefl 0) hradpos
  have hFpos : 0 < ‖costaEuclideanCover z‖ :=
    (mul_pos (by positivity : 0 < Real.pi / 2) hradpos).trans_le hlocal.2.1
  have hreg : z ∈ costaRegularParameters := hlocal.1
  let A : CostaAmbient := t⁻¹ • costaEuclideanCover z
  let D : ℂ →L[ℝ] CostaAmbient := fderiv ℝ costaEuclideanCover z
  have hAclose : ‖A - D0 y‖ < ρ / 2 := by
    simpa [A, D0, z] using hAuniform t ht htA y hy
  have hzD : dist z omega < rD := by
    rw [dist_eq_norm, hrad]
    exact htD
  have hDclose : ‖D - D0‖ < ρ / 2 := by
    have hh := hDnear hzD
    have hD0 : fderiv ℝ costaEuclideanCover omega = D0 := by
      simpa [D0] using fderiv_costaEuclideanCover omega_mem_costaRegularParameters
    simpa [D, D0, hD0, dist_eq_norm] using hh
  have hpclose : dist (A, D) (P y) < ρ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · simpa [P, dist_eq_norm] using hAclose.trans (by linarith)
    · simpa [P, dist_eq_norm] using hDclose.trans (by linarith)
  have hq : P y ∈ S := Set.mem_image_of_mem P (by
    simpa [Metric.mem_sphere, dist_eq_norm] using hy)
  have hGclose := hGnear (P y) hq (A, D) hpclose
  have hFne : costaEuclideanCover z ≠ 0 := norm_pos_iff.mp hFpos
  have hderiv := hasFDerivAt_norm_comp (hasFDerivAt_costaEuclideanCover hreg) hFne
  have hDval : D = costaEuclideanDifferential z := by
    change fderiv ℝ costaEuclideanCover z = _
    rw [fderiv_costaEuclideanCover hreg]
  have hFval : costaEuclideanCover z = t • A := by
    dsimp [A]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
  have hscaled : fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z = K (A, D) := by
    rw [hderiv.fderiv, ← hDval]
    dsimp [K]
    change (‖costaEuclideanCover z‖)⁻¹ •
        (innerSL ℝ (costaEuclideanCover z)).comp D =
      (‖A‖)⁻¹ • (innerSL ℝ A).comp D
    rw [hFval, norm_smul, Real.norm_eq_abs, abs_of_pos ht, map_smul]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
    have hAne : A ≠ 0 := by
      intro hAz
      rw [hFval, hAz, smul_zero] at hFne
      exact hFne rfl
    field_simp [ne_of_gt ht, norm_ne_zero_iff.mpr hAne]
  have hactual : complexCovectorUnitOutward
      (fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z) = G (A, D) := by
    change complexCovectorUnitOutward
      (fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z) =
        complexCovectorUnitOutward (K (A, D))
    rw [hscaled]
  have hGactual : dist
      (complexCovectorUnitOutward
        (fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z)) (-y) < η := by
    calc
      _ = dist (G (A, D)) (G (P y)) := by rw [hactual, ← htarget y hy]
      _ < η := hGclose
  have hnormal : ‖complexCovectorUnitOutward
      (fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z) + y‖ < η := by
    simpa only [dist_eq_norm, sub_neg_eq_add] using hGactual
  simpa [z] using hnormal

/-- At a lift of an actual physical boundary point, the flat outward normal is
the outward normal of the genuine Costa position-norm level. -/
lemma costaPhysicalBoundary_flatOutwardNormal_eq_positionNorm
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) (z : ℂ)
    (hz : costaTorusProjection z = q.val) :
    costaBoundaryFlatOutwardNormal ε q =
      complexCovectorUnitOutward
        (fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z) := by
  rw [costaBoundaryFlatOutwardNormal,
    costaBoundaryFlatLevelCovector_eq_lift_derivative ε hε q z hz]
  exact congrArg complexCovectorUnitOutward
    (costaBoundary_scale_lift_position_germ hHM ε hεatlas q z hz).fderiv_eq


end SteklovLean.Costa
