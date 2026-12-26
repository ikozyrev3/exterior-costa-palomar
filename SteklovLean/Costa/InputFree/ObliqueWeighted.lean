module

public import SteklovLean.Costa.InputFree.ObliqueConst

@[expose] public section

/-!
# Weighted interpolation and frozen coefficients on the half-square

The weight of a point is its distance to the three sides of the half-square on which nothing is
known. The Hölder seminorm of the second derivative with this weight controls the weighted suprema
of the first two derivatives and the variation of the operators with frozen coefficients.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Set Metric Filter Topology
open scoped ContDiff

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

theorem gen_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ} (hr : 0 ≤ r) (A : V) :
    ‖r • A‖ = r * ‖A‖ := by rw [norm_smul, Real.norm_of_nonneg hr]

/-- The point has distance at least `δ` from the three sides. -/
def Deep (ρ δ : ℝ) (x : ℂ) : Prop := x.im ≤ 0 ∧ δ ≤ ρ - |x.re| ∧ δ ≤ ρ + x.im

theorem Deep.mem {ρ δ : ℝ} (hδ : 0 < δ) {x : ℂ} (h : Deep ρ δ x) : x ∈ halfOpen ρ :=
  ⟨by linarith [h.2.1], by linarith [h.2.2], h.1⟩

theorem Deep.near {ρ δ : ℝ} {x y : ℂ} (h : Deep ρ δ x) (hy : ‖y - x‖ ≤ δ/2) (hyi : y.im ≤ 0) :
    Deep ρ (δ/2) y := by
  have h1 := (Complex.abs_re_le_norm (y - x)).trans hy
  have h2 := abs_le.mp ((Complex.abs_im_le_norm (y - x)).trans hy)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  have h3 := abs_sub_abs_le_abs_sub y.re x.re
  exact ⟨hyi, by linarith [h.2.1], by linarith [h.2.2, h2.1]⟩

theorem Deep.le_rho {ρ δ : ℝ} {x : ℂ} (h : Deep ρ δ x) : δ ≤ ρ := by linarith [h.2.1, abs_nonneg x.re]

/-- The mean value inequality up to the flat side. -/
theorem mean_trace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : ℝ} {f : ℂ → V}
    {f' : ℂ → ℂ →L[ℝ] V} (hf : ContinuousOn f (halfOpen ρ))
    (hd : ∀ z ∈ halfInt ρ, HasFDerivAt f (f' z) z) {A : Set ℂ} (hA : Convex ℝ A)
    (hAS : A ⊆ halfOpen ρ) {o : ℂ} (ho : o ∈ A) (hoi : o.im < 0) {N : ℝ} (hN : ∀ z ∈ A, ‖f' z‖ ≤ N)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : ‖f y - f x‖ ≤ N * ‖y - x‖ := by
  have hlim {w : ℂ} (hw : w ∈ A) :
      Tendsto (fun t : ℝ => (1-t) • w + t • o) (𝓝[>] 0) (𝓝 w) ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), (1-t) • w + t • o ∈ A ∩ {z | z.im < 0} := by
    constructor
    · have hc : Continuous fun t : ℝ => (1-t) • w + t • o := by fun_prop
      have := hc.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      refine ⟨hA hw ho (by linarith [ht.2]) ht.1.le (by ring), ?_⟩
      have h1 : ((1-t) • w + t • o).im = (1-t) * w.im + t * o.im := by simp
      change ((1-t) • w + t • o).im < 0
      rw [h1]
      have h2 := (hAS hw).2.2
      nlinarith [ht.1, ht.2]
  have hlf {w : ℂ} (hw : w ∈ A) : Tendsto (fun t : ℝ => f ((1-t) • w + t • o)) (𝓝[>] 0) (𝓝 (f w)) :=
    (hf w (hAS hw)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(hlim hw).1, (hlim hw).2.mono fun t ht => hAS ht.1⟩)
  have hconv : Convex ℝ (A ∩ {z : ℂ | z.im < 0}) := hA.inter (convex_halfSpace_im_lt 0)
  refine le_of_tendsto_of_tendsto ((hlf hy).sub (hlf hx)).norm
    (((hlim hy).1.sub (hlim hx).1).norm.const_mul N) ?_
  filter_upwards [(hlim hy).2, (hlim hx).2] with t h1 h2
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (fun z hz => (hd z ⟨(hAS hz.1).1, (hAS hz.1).2.1, hz.2⟩).hasFDerivWithinAt)
    (fun z hz => hN z hz.1) h2 h1

/-- The functions of an oblique problem on the half-square. -/
structure OblFun where
  u : ℂ → ℝ
  g : ℂ → ℂ →L[ℝ] ℝ
  H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ
  a : ℂ → Fin 3 → ℝ
  d : ℂ → ℂ
  c : ℂ → ℝ
  f : ℂ → ℝ
  β : ℝ → ℂ
  β' : ℝ → ℂ
  γ : ℝ → ℝ

/-- The equation, the differentiated boundary condition and the bounds. `J` bounds the coefficients,
`U` the solution and `F` the Hölder seminorms of the data. -/
structure ObData (ρ l Λ β₀ B J α U F : ℝ) (P : OblFun) : Prop where
  trace : HessTrace ρ P.u P.H
  ucont : ContinuousOn P.u (halfOpen ρ)
  gcont : ContinuousOn P.g (halfOpen ρ)
  uderiv : ∀ z ∈ halfInt ρ, HasFDerivAt P.u (P.g z) z
  gderiv : ∀ z ∈ halfInt ρ, HasFDerivAt P.g (P.H z) z
  sup : ∀ z ∈ halfOpen ρ, |P.u z| ≤ U
  ell : ∀ z ∈ halfOpen ρ, Elliptic l Λ (P.a z)
  a_holder : ∀ z ∈ halfOpen ρ, ∀ w ∈ halfOpen ρ, ∀ i, |P.a z i - P.a w i| ≤ J * ‖z - w‖^α
  d_sup : ∀ z ∈ halfOpen ρ, ‖P.d z‖ ≤ J
  d_holder : ∀ z ∈ halfOpen ρ, ∀ w ∈ halfOpen ρ, ‖P.d z - P.d w‖ ≤ J * ‖z - w‖^α
  c_sup : ∀ z ∈ halfOpen ρ, |P.c z| ≤ J
  c_holder : ∀ z ∈ halfOpen ρ, ∀ w ∈ halfOpen ρ, |P.c z - P.c w| ≤ J * ‖z - w‖^α
  f_holder : ∀ z ∈ halfOpen ρ, ∀ w ∈ halfOpen ρ, |P.f z - P.f w| ≤ F * ‖z - w‖^α
  eqn : ∀ z ∈ halfOpen ρ, opA (P.a z) (P.H z) + P.g z (P.d z) + P.c z * P.u z = P.f z
  β_im : ∀ x : ℝ, |x| < ρ → β₀ ≤ (P.β x).im
  β_sup : ∀ x : ℝ, |x| < ρ → ‖P.β x‖ ≤ B
  β_holder : ∀ x y : ℝ, |x| < ρ → |y| < ρ → ‖P.β x - P.β y‖ ≤ J * |x - y|^α
  β'_sup : ∀ x : ℝ, |x| < ρ → ‖P.β' x‖ ≤ J
  β'_holder : ∀ x y : ℝ, |x| < ρ → |y| < ρ → ‖P.β' x - P.β' y‖ ≤ J * |x - y|^α
  γ_holder : ∀ x y : ℝ, |x| < ρ → |y| < ρ → |P.γ x - P.γ y| ≤ F * |x - y|^α
  line : ∀ x : ℝ, |x| < ρ → P.H x 1 (P.β x) + P.g x (P.β' x) + P.g x 1 = P.γ x

/-- The weighted Hölder bound of the second derivative. -/
def HW (ρ α M : ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : Prop :=
  ∀ x y : ℂ, ∀ δ : ℝ, 0 < δ → Deep ρ δ x → Deep ρ δ y → δ^2 * δ^α * ‖H x - H y‖ ≤ M * ‖x - y‖^α

/-- A small factor with a small power. -/
theorem small_power {α : ℝ} (hα : 0 < α) {θ : ℝ} (hθ : 0 < θ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s^α ≤ θ := by
  refine ⟨min 1 (θ^(1/α)), lt_min one_pos (Real.rpow_pos_of_pos hθ _), min_le_left _ _, ?_⟩
  calc (min 1 (θ^(1/α)))^α ≤ (θ^(1/α))^α :=
        Real.rpow_le_rpow (le_min zero_le_one (Real.rpow_nonneg hθ.le _)) (min_le_right _ _) hα.le
    _ = θ := by rw [← Real.rpow_mul hθ.le, one_div_mul_cancel hα.ne', Real.rpow_one]

section
variable {ρ l Λ β₀ B J α U F M : ℝ} {P : OblFun}

theorem HW.near {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (h : HW ρ α M H) (hα1 : α < 1) {x y z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hx : Deep ρ δ x) (hy : ‖y - x‖ ≤ δ/2) (hyi : y.im ≤ 0) (hz : ‖z - x‖ ≤ δ/2)
    (hzi : z.im ≤ 0) : δ^2 * δ^α * ‖H y - H z‖ ≤ 8 * M * ‖y - z‖^α := by
  have h1 := h y z (δ/2) (half_pos hδ) (hx.near hy hyi) (hx.near hz hzi)
  have h2 : δ^α ≤ 2 * (δ/2)^α := by
    have h3 : δ^α = 2^α * (δ/2)^α := by
      rw [← Real.mul_rpow two_pos.le (half_pos hδ).le]; congr 1; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (half_pos hδ).le _)
    calc (2:ℝ)^α ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le
      _ = 2 := Real.rpow_one 2
  have h0 := hess_nonneg (H y - H z)
  calc δ^2 * δ^α * ‖H y - H z‖
      ≤ δ^2 * (2 * (δ/2)^α) * ‖H y - H z‖ := by gcongr
    _ = 8 * ((δ/2)^2 * (δ/2)^α * ‖H y - H z‖) := by ring
    _ ≤ 8 * (M * ‖y - z‖^α) := by linarith
    _ = _ := by ring

/-- The same bound for points at distance at most `t δ`. -/
theorem HW.near_div {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (h : HW ρ α M H) (hα : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M)
    {x y z : ℂ} {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hx : Deep ρ δ x) (hy : ‖y - x‖ ≤ δ/2) (hyi : y.im ≤ 0)
    (hz : ‖z - x‖ ≤ δ/2) (hzi : z.im ≤ 0) (hyz : ‖y - z‖ ≤ δ * t) :
    ‖H y - H z‖ ≤ 8 * M * t^α / δ^2 := by
  have h1 := h.near hα1 hδ hx hy hyi hz hzi
  have hp : 0 < δ^α := Real.rpow_pos_of_pos hδ α
  have h2 : ‖y - z‖^α ≤ δ^α * t^α := by
    rw [← Real.mul_rpow hδ.le ht]; exact Real.rpow_le_rpow (norm_nonneg _) hyz hα.le
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hp
  calc δ^α * (‖H y - H z‖ * δ^2) = δ^2 * δ^α * ‖H y - H z‖ := by ring
    _ ≤ 8 * M * (δ^α * t^α) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- The ball below a point. -/
theorem ball_below {x : ℂ} {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1/4) (hx : Deep ρ δ x)
    {z : ℂ} (hz : ‖z - (x - ((t*δ : ℝ) : ℂ) * Complex.I)‖ ≤ t*δ/2) :
    z ∈ halfInt ρ ∧ ‖z - x‖ ≤ δ/2 ∧ ‖z - x‖ ≤ δ * (2*t) := by
  have h1 := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  have h2 : ‖z - x‖ ≤ δ * (2*t) := by
    have e : z - x = (z - (x - ((t*δ : ℝ) : ℂ) * Complex.I)) - ((t*δ : ℝ) : ℂ) * Complex.I := by ring
    have h3 : ‖((t*δ : ℝ) : ℂ) * Complex.I‖ = t*δ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [h3]; nlinarith [mul_pos ht hδ]
  have h3 : ‖z - x‖ ≤ δ/2 := h2.trans (by nlinarith)
  have h4 : z.im < 0 := by
    rw [Complex.sub_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im] at h1
    nlinarith [h1.2, hx.1, mul_pos ht hδ]
  have h5 := (hx.near h3 h4.le).mem (half_pos hδ)
  exact ⟨⟨h5.1, h5.2.1, h4⟩, h3, h2⟩

/-- Weighted interpolation for the second derivative. -/
theorem interp_hessian (hα : 0 < α) (hα1 : α < 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : OblFun) (M U F : ℝ), 0 ≤ M → ObData ρ l Λ β₀ B J α U F P → HW ρ α M P.H →
      ∀ x δ, 0 < δ → Deep ρ δ x → δ^2 * ‖P.H x‖ ≤ θ * M + K * U := by
  obtain ⟨s, hs, hs1, hsθ⟩ := small_power hα (show 0 < θ/16 by positivity)
  let t := s/4
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1/4 := by simp only [t]; linarith
  refine ⟨64/t^2, by positivity, fun P M U F hM hD h x δ hδ hx => ?_⟩
  let R := t*δ/4
  have hR : 0 < R := by positivity
  let x' := x - ((t*δ : ℝ) : ℂ) * Complex.I
  have hball {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 2) := ball_below hδ ht ht1 hx (z := x' + R • y) (by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    have := mem_closedBall_zero_iff.mp hy
    simp only [R]; nlinarith [mul_pos ht hδ])
  have hcg : Continuous fun y : ℂ => x' + R • y := by fun_prop
  obtain ⟨V, hV, hVe⟩ := exists_global ((isOpen_halfInt ρ).preimage hcg) (isCompact_closedBall (0:ℂ) 2)
    (fun y hy => (hball hy).1) (f := fun y : ℂ => (R^2)⁻¹ * P.u (x' + R • y))
    (contDiffOn_const.mul (hD.trace.smooth.comp (scaled_contDiff x' R).contDiffOn fun y hy => hy))
  have hVD : ∀ y ∈ closedBall (0:ℂ) 2, D2 V y = P.H (x' + R • y) := fun y hy => by
    rw [(hVe y hy).fderiv.fderiv_eq, scaled_second hR
      (hD.trace.smooth.contDiffAt ((isOpen_halfInt ρ).mem_nhds (hball hy).1)), hD.trace.eq _ (hball hy).1]
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 2 := mem_closedBall_self (by norm_num)
  have hx0 : x' + R • (0:ℂ) = x' := by rw [smul_zero, add_zero]
  have hb0 := hball h0
  rw [hx0] at hb0
  have h1 := hessian_interpolation (A := (R^2)⁻¹ * U) (κ := 8*M*(2*t)^α/δ^2) (s := 1) hV one_pos
    (fun y hy => ?_) fun y hy => ?_
  · rw [hVD 0 h0, hx0, one_pow, div_one] at h1
    have h2 := h.near_div hα hα1 hM hδ (show 0 ≤ 2*t by positivity) hx (y := x) (z := x')
      (by rw [sub_self, norm_zero]; positivity) hx.1 hb0.2.1 hb0.1.2.2.le (by
        rw [norm_sub_rev]; exact hb0.2.2)
    have h3 : (2*t)^α ≤ θ/16 := (Real.rpow_le_rpow (by positivity) (by simp only [t]; linarith) hα.le).trans hsθ
    have h4 := hess_le_add (P.H x) (P.H x')
    have h5 : ‖P.H x‖ ≤ 4*((R^2)⁻¹*U) + 2*(8*M*(2*t)^α/δ^2) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg δ)
    have h7 : δ^2 * (4*((R^2)⁻¹*U) + 2*(8*M*(2*t)^α/δ^2)) = 64/t^2*U + 16*M*(2*t)^α := by
      simp only [R]; field_simp; ring
    rw [h7] at h6
    have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16*M by positivity)
    linarith
  · rw [mul_one] at hy
    rw [(hVe y hy).eq_of_nhds, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hD.sup _ (halfInt_subset ρ (hball hy).1)) (by positivity)
  · rw [mul_one] at hy
    rw [hVD y hy, hVD 0 h0, hx0]
    refine h.near_div hα hα1 hM hδ (by positivity) hx (hball hy).2.1 (hball hy).1.2.2.le hb0.2.1 hb0.1.2.2.le ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    have := mem_closedBall_zero_iff.mp hy
    simp only [R]; nlinarith [mul_pos ht hδ]

/-- The part of a ball in the half-plane. -/
theorem half_ball {x : ℂ} {δ : ℝ} (hδ : 0 < δ) (hx : Deep ρ δ x) :
    Convex ℝ (closedBall x (δ/2) ∩ {z | z.im ≤ 0}) ∧ closedBall x (δ/2) ∩ {z | z.im ≤ 0} ⊆ halfOpen ρ ∧
      x ∈ closedBall x (δ/2) ∩ {z | z.im ≤ 0} ∧
      x - ((1/4*δ : ℝ) : ℂ) * Complex.I ∈ closedBall x (δ/2) ∩ {z | z.im ≤ 0} ∧
      (x - ((1/4*δ : ℝ) : ℂ) * Complex.I).im < 0 := by
  have hb := ball_below hδ (show (0:ℝ) < 1/4 by norm_num) le_rfl hx
    (z := x - ((1/4*δ : ℝ) : ℂ) * Complex.I) (by rw [sub_self, norm_zero]; positivity)
  refine ⟨(convex_closedBall _ _).inter (convex_halfSpace_im_le 0), fun z hz => ?_,
    ⟨mem_closedBall_self (by positivity), hx.1⟩, ⟨?_, hb.1.2.2.le⟩, hb.1.2.2⟩
  · refine (hx.near ?_ hz.2).mem (half_pos hδ)
    have := hz.1; rwa [mem_closedBall, dist_eq_norm] at this
  · rw [mem_closedBall, dist_eq_norm]; exact hb.2.1

/-- Weighted interpolation for both derivatives. -/
theorem interp_both (hα : 0 < α) (hα1 : α < 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : OblFun) (M U F : ℝ), 0 ≤ M → ObData ρ l Λ β₀ B J α U F P → HW ρ α M P.H →
      ∀ x δ, 0 < δ → Deep ρ δ x →
        δ^2 * ‖P.H x‖ ≤ θ * M + K * U ∧ δ * ‖P.g x‖ ≤ θ * M + K * U := by
  obtain ⟨K, hK, H⟩ := interp_hessian (ρ := ρ) (l := l) (Λ := Λ) (β₀ := β₀) (B := B) (J := J) hα hα1
    (show 0 < θ/2 by positivity)
  refine ⟨2*K + 16, by positivity, fun P M U F hM hD h x δ hδ hx => ?_⟩
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hD.sup x (hx.mem hδ))
  let Q := θ/2 * M + K * U
  have hQ : 0 ≤ Q := by positivity
  refine ⟨(H P M U F hM hD h x δ hδ hx).trans (by nlinarith [mul_nonneg hθ.le hM, mul_nonneg hK hU0]), ?_⟩
  obtain ⟨hconv, hsub, hxA, hoA, hoi⟩ := half_ball hδ hx
  let N := 4*Q/δ^2
  have hN0 : 0 ≤ N := by positivity
  have hN : ∀ z ∈ closedBall x (δ/2) ∩ {z | z.im ≤ 0}, ‖P.H z‖ ≤ N := fun z hz => by
    have h1 := hz.1
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 := H P M U F hM hD h z (δ/2) (half_pos hδ) (hx.near h1 hz.2)
    rw [le_div_iff₀ (by positivity)]
    simp only [Q]; linarith
  let x' := x - ((1/4*δ : ℝ) : ℂ) * Complex.I
  have h1 := mean_trace hD.gcont hD.gderiv hconv hsub hoA hoi hN hoA hxA
  have h2 : ‖x - x'‖ = δ/4 := by
    rw [sub_sub_cancel, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  change ‖P.g x - P.g x'‖ ≤ N * ‖x - x'‖ at h1
  rw [h2] at h1
  let R := δ/8
  have hR : 0 < R := by positivity
  have hball {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 1) := ball_below hδ (show (0:ℝ) < 1/4 by norm_num) le_rfl hx
    (z := x' + R • y) (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
      have := mem_closedBall_zero_iff.mp hy
      simp only [R]; nlinarith)
  have hcg : Continuous fun y : ℂ => x' + R • y := by fun_prop
  have hus : ContDiffOn ℝ 2 (fun y : ℂ => P.u (x' + R • y)) ((fun y : ℂ => x' + R • y) ⁻¹' halfInt ρ) :=
    hD.trace.smooth.comp (scaled_contDiff x' R).contDiffOn fun y hy => hy
  obtain ⟨V, hV, hVe⟩ := exists_global ((isOpen_halfInt ρ).preimage hcg) (isCompact_closedBall (0:ℂ) 1)
    (fun y hy => (hball hy).1) hus
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := mem_closedBall_self (by norm_num)
  have hx0 : x' + R • (0:ℂ) = x' := by rw [smul_zero, add_zero]
  have hat {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 1) : ContDiffAt ℝ 2 P.u (x' + R • y) :=
    hD.trace.smooth.contDiffAt ((isOpen_halfInt ρ).mem_nhds (hball hy).1)
  have h3 := gradient_interpolation (A := U) (K := R^2*N) hV one_pos (fun y hy => ?_) fun y hy => ?_
  · rw [(hVe 0 h0).fderiv_eq, fderiv_scaled ((hat h0).differentiableAt (by simp)), norm_smul,
      Real.norm_of_nonneg hR.le, (hD.uderiv _ (hball h0).1).fderiv, hx0, div_one, mul_one] at h3
    have h4 : ‖P.g x‖ ≤ ‖P.g x'‖ + ‖P.g x - P.g x'‖ := by
      have := norm_add_le (P.g x') (P.g x - P.g x')
      rwa [add_sub_cancel] at this
    have h5 : δ * ‖P.g x'‖ ≤ 16*U + δ^2/8*N := by
      have e : δ * ‖P.g x'‖ = 8 * (R * ‖P.g x'‖) := by simp only [R]; ring
      rw [e]; simp only [R] at h3 ⊢; linarith
    have h6 : δ^2 * N = 4*Q := by simp only [N]; field_simp
    have h7 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add le_rfl h1)) hδ.le
    have h8 : δ * (‖P.g x'‖ + N*(δ/4)) = δ * ‖P.g x'‖ + (δ^2*N)/4 := by ring
    rw [h8] at h7
    have h9 : 2*Q = θ*M + 2*K*U := by simp only [Q]; ring
    nlinarith
  · rw [(hVe y hy).eq_of_nhds]
    exact hD.sup _ (halfInt_subset ρ (hball hy).1)
  · rw [(hVe y hy).fderiv.fderiv_eq, fderiv_two_scaled (hat hy), ← hD.trace.eq _ (hball hy).1]
    have e : ‖R^2 • P.H (x' + R • y)‖ = R^2 * ‖P.H (x' + R • y)‖ :=
      gen_smul (V := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (sq_nonneg R) _
    rw [e]
    refine mul_le_mul_of_nonneg_left (hN _ ⟨?_, (hball hy).1.2.2.le⟩) (by positivity)
    rw [mem_closedBall, dist_eq_norm]; exact (hball hy).2.1

/-- **The operators with frozen coefficients.** -/
theorem frozen (hρ : ρ ≤ 1) (hα : 0 < α) (hα1 : α < 1) (hJ : 0 ≤ J) {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : OblFun) (M U F : ℝ), 0 ≤ M → 0 ≤ F → ObData ρ l Λ β₀ B J α U F P →
      HW ρ α M P.H → ∀ p δ, 0 < δ → Deep ρ δ p →
        (∀ z, ‖z - p‖ ≤ δ/2 → z.im ≤ 0 →
          δ^2 * δ^α * |opA (P.a p) (P.H z - P.H p)| ≤ (θ * M + K * (U + F)) * ‖z - p‖^α) ∧
        (p.im = 0 → ∀ x : ℝ, ‖(x:ℂ) - p‖ ≤ δ/2 →
          δ^2 * δ^α * |(P.H x - P.H p) 1 (P.β p.re)| ≤ (θ * M + K * (U + F)) * ‖(x:ℂ) - p‖^α) := by
  let E := 23*J + 4
  have hE : 0 < E := by positivity
  obtain ⟨K, hK, H⟩ := interp_both (ρ := ρ) (l := l) (Λ := Λ) (β₀ := β₀) (B := B) (J := J) hα hα1
    (show 0 < θ/E by positivity)
  refine ⟨E*K + J + 1, by positivity, fun P M U F hM hF hD h p δ hδ hp => ?_⟩
  have hpS := hp.mem hδ
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hD.sup p hpS)
  let Q := θ/E * M + K * U
  have hQ : 0 ≤ Q := by positivity
  have hδ1 : δ ≤ 1 := hp.le_rho.trans hρ
  have hw0 : 0 < δ^α := Real.rpow_pos_of_pos hδ α
  have hw1 : δ^α ≤ 1 := Real.rpow_le_one hδ.le hδ1 hα.le
  have hEQ : F + J*U + E*Q ≤ θ*M + (E*K + J + 1)*(U + F) := by
    have e : E*Q = θ*M + E*K*U := by simp only [Q]; field_simp
    rw [e]
    nlinarith [mul_nonneg hJ hF, mul_nonneg (mul_nonneg hE.le hK) hF]
  obtain ⟨hconv, hsub, hpA, hoA, hoi⟩ := half_ball hδ hp
  have hdat : ∀ z, ‖z - p‖ ≤ δ/2 → z.im ≤ 0 → z ∈ halfOpen ρ ∧ δ^2*‖P.H z‖ ≤ 4*Q ∧
      δ*‖P.g p‖ ≤ Q ∧ δ^2 * δ^α * ‖P.g z - P.g p‖ ≤ 4*Q*‖z - p‖^α ∧
      δ^2 * δ^α * |P.u z - P.u p| ≤ 2*Q*‖z - p‖^α := by
    intro z hz hzi
    have hzA : z ∈ closedBall p (δ/2) ∩ {z | z.im ≤ 0} :=
      ⟨by rwa [mem_closedBall, dist_eq_norm], hzi⟩
    have hbd : ∀ w ∈ closedBall p (δ/2) ∩ {z | z.im ≤ 0}, ‖P.H w‖ ≤ 4*Q/δ^2 ∧ ‖P.g w‖ ≤ 2*Q/δ := fun w hw => by
      have h1 := hw.1
      rw [mem_closedBall, dist_eq_norm] at h1
      have h2 := H P M U F hM hD h w (δ/2) (half_pos hδ) (hp.near h1 hw.2)
      constructor
      · rw [le_div_iff₀ (by positivity)]; simp only [Q]; linarith [h2.1]
      · rw [le_div_iff₀ hδ]; simp only [Q]; linarith [h2.2]
    have hr0 := norm_nonneg (z - p)
    have hr1 : ‖z - p‖ ≤ ‖z - p‖^α := Real.self_le_rpow_of_le_one hr0 (by linarith) hα1.le
    have hra : 0 ≤ ‖z - p‖^α := Real.rpow_nonneg hr0 α
    have m1 := mean_trace hD.gcont hD.gderiv hconv hsub hoA hoi (fun w hw => (hbd w hw).1) hpA hzA
    have m2 := mean_trace hD.ucont hD.uderiv hconv hsub hoA hoi (fun w hw => (hbd w hw).2) hpA hzA
    rw [Real.norm_eq_abs] at m2
    refine ⟨hsub hzA, ?_, (H P M U F hM hD h p δ hδ hp).2, ?_, ?_⟩
    · have := (hbd z hzA).1
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · calc _ ≤ δ^2 * δ^α * (4*Q/δ^2 * ‖z - p‖) := by gcongr
        _ = δ^α * (4*Q*‖z - p‖) := by field_simp
        _ ≤ 1 * (4*Q*‖z - p‖^α) := by gcongr
        _ = _ := one_mul _
    · calc _ ≤ δ^2 * δ^α * (2*Q/δ * ‖z - p‖) := by gcongr
        _ = (δ * δ^α) * (2*Q*‖z - p‖) := by field_simp
        _ ≤ 1 * (2*Q*‖z - p‖^α) := by
          refine mul_le_mul ?_ (by gcongr) (by positivity) zero_le_one
          exact (mul_le_mul hδ1 hw1 hw0.le zero_le_one).trans_eq (one_mul 1)
        _ = _ := one_mul _
  have hW : 0 < δ^2 * δ^α := by positivity
  have hW1 : δ^2 * δ^α ≤ 1 := (mul_le_mul (by nlinarith : δ^2 ≤ 1) hw1 hw0.le zero_le_one).trans_eq (one_mul 1)
  have hWδ : δ * δ^α ≤ 1 := (mul_le_mul hδ1 hw1 hw0.le zero_le_one).trans_eq (one_mul 1)
  constructor
  · intro z hz hzi
    obtain ⟨hzS, k1, k2, k3, k4⟩ := hdat z hz hzi
    let r := ‖z - p‖^α
    have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) α
    have e1 := hD.eqn z hzS
    have e2 := hD.eqn p hpS
    have e3 : opA (P.a p) (P.H z - P.H p) = (P.f z - P.f p) -
        ((P.g z - P.g p) (P.d z) + P.g p (P.d z - P.d p)) -
        (P.c z * (P.u z - P.u p) + (P.c z - P.c p) * P.u p) - opA (fun i => P.a z i - P.a p i) (P.H z) := by
      rw [_root_.sub_apply, map_sub, opA_sub]
      have e4 : opA (fun i => P.a z i - P.a p i) (P.H z) = opA (P.a z) (P.H z) - opA (P.a p) (P.H z) := by
        simp only [opA]; ring
      rw [e4]; linear_combination e1 - e2
    have b1 := hD.f_holder z hzS p hpS
    have b2 : |(P.g z - P.g p) (P.d z)| ≤ ‖P.g z - P.g p‖ * J :=
      ((P.g z - P.g p).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD.d_sup z hzS) (norm_nonneg _))
    have b3 : |P.g p (P.d z - P.d p)| ≤ ‖P.g p‖ * (J * r) :=
      ((P.g p).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD.d_holder z hzS p hpS) (norm_nonneg _))
    have b4 : |P.c z * (P.u z - P.u p)| ≤ J * |P.u z - P.u p| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD.c_sup z hzS) (abs_nonneg _)
    have b5 : |(P.c z - P.c p) * P.u p| ≤ (J * r) * U := by
      rw [abs_mul]; exact mul_le_mul (hD.c_holder z hzS p hpS) (hD.sup p hpS) (abs_nonneg _) (by positivity)
    have b6 := opA_abs_le (hD.a_holder z hzS p hpS) (P.H z)
    have hsum : |opA (P.a p) (P.H z - P.H p)| ≤ F*r + ‖P.g z - P.g p‖*J + ‖P.g p‖*(J*r) +
        J*|P.u z - P.u p| + (J*r)*U + 4*(J*r)*‖P.H z‖ := by
      rw [e3]
      have b1 := abs_le.mp b1
      have b2 := abs_le.mp b2
      have b3 := abs_le.mp b3
      have b4 := abs_le.mp b4
      have b5 := abs_le.mp b5
      have b6 := abs_le.mp b6
      rw [abs_le]
      constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]
    have c1 : δ^2*δ^α*(F*r) ≤ 1*(F*r) := by gcongr
    have c2 := mul_le_mul_of_nonneg_right k3 hJ
    have c3 : δ^2*δ^α*(‖P.g p‖*(J*r)) ≤ Q*(J*r) := by
      calc _ = (δ*δ^α)*(δ*‖P.g p‖)*(J*r) := by ring
        _ ≤ 1*Q*(J*r) := by gcongr
        _ = _ := by ring
    have c4 := mul_le_mul_of_nonneg_left k4 hJ
    have c5 : δ^2*δ^α*((J*r)*U) ≤ 1*((J*r)*U) := by gcongr
    have c6 : δ^2*δ^α*(4*(J*r)*‖P.H z‖) ≤ 1*(4*Q)*(4*(J*r)) := by
      calc _ = δ^α*(δ^2*‖P.H z‖)*(4*(J*r)) := by ring
        _ ≤ _ := by gcongr
    have hfin := mul_le_mul_of_nonneg_left hsum hW.le
    have hlast := mul_le_mul_of_nonneg_right hEQ hr
    have hq : 0 ≤ 4*Q*r := by positivity
    simp only [E] at hlast ⊢
    change _ ≤ _ * r
    change _ ≤ 4*Q*r*J at c2
    change _ ≤ J*(2*Q*r) at c4
    linarith only [hfin, hlast, hq, c1, c2, c3, c4, c5, c6]
  · intro hp0 x hx
    obtain ⟨hzS, k1, k2, k3, k4⟩ := hdat x hx (by simp)
    let r := ‖(x:ℂ) - p‖^α
    have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) α
    have hpre : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hp0])
    have hxr : |x| < ρ := by simpa using hzS.1
    have hpr : |p.re| < ρ := hpS.1
    have hdist : |x - p.re| = ‖(x:ℂ) - p‖ := by
      conv_rhs => rw [hpre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have e1 := hD.line x hxr
    have e2 := hD.line p.re hpr
    rw [← hpre] at e2
    have e3 : (P.H x - P.H p) 1 (P.β p.re) = (P.γ x - P.γ p.re) -
        ((P.g x - P.g p) (P.β' x) + P.g p (P.β' x - P.β' p.re)) - (P.g x - P.g p) 1 -
        P.H x 1 (P.β x - P.β p.re) := by
      simp only [_root_.sub_apply, map_sub]
      linear_combination e1 - e2
    have b1 := hD.γ_holder x p.re hxr hpr
    have b2 : |(P.g x - P.g p) (P.β' x)| ≤ ‖P.g x - P.g p‖ * J :=
      ((P.g x - P.g p).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD.β'_sup x hxr) (norm_nonneg _))
    have b3 : |P.g p (P.β' x - P.β' p.re)| ≤ ‖P.g p‖ * (J * r) := by
      refine ((P.g p).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have := hD.β'_holder x p.re hxr hpr
      rwa [hdist] at this
    have b4 : |(P.g x - P.g p) 1| ≤ ‖P.g x - P.g p‖ := by
      have := (P.g x - P.g p).le_opNorm 1
      rwa [norm_one, mul_one] at this
    have b6 : |P.H x 1 (P.β x - P.β p.re)| ≤ ‖P.H x‖ * (J * r) := by
      have h1 := (P.H x).le_opNorm₂ 1 (P.β x - P.β p.re)
      rw [norm_one, mul_one] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hess_nonneg _))
      have := hD.β_holder x p.re hxr hpr
      rwa [hdist] at this
    rw [hdist] at b1
    have hsum : |(P.H x - P.H p) 1 (P.β p.re)| ≤ F*r + ‖P.g x - P.g p‖*J + ‖P.g p‖*(J*r) +
        ‖P.g x - P.g p‖ + ‖P.H x‖*(J*r) := by
      rw [e3]
      have b1 := abs_le.mp b1
      have b2 := abs_le.mp b2
      have b3 := abs_le.mp b3
      have b4 := abs_le.mp b4
      have b6 := abs_le.mp b6
      rw [abs_le]
      constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b6.1, b6.2]
    have c1 : δ^2*δ^α*(F*r) ≤ 1*(F*r) := by gcongr
    have c2 := mul_le_mul_of_nonneg_right k3 hJ
    have c3 : δ^2*δ^α*(‖P.g p‖*(J*r)) ≤ Q*(J*r) := by
      calc _ = (δ*δ^α)*(δ*‖P.g p‖)*(J*r) := by ring
        _ ≤ 1*Q*(J*r) := by gcongr
        _ = _ := by ring
    have c6 : δ^2*δ^α*(‖P.H x‖*(J*r)) ≤ 1*(4*Q)*(J*r) := by
      have := hess_nonneg (P.H x)
      calc _ = δ^α*(δ^2*‖P.H x‖)*(J*r) := by ring
        _ ≤ _ := by gcongr
    have hfin := mul_le_mul_of_nonneg_left hsum hW.le
    have hlast := mul_le_mul_of_nonneg_right hEQ hr
    have hq : 0 ≤ J*U*r + 14*J*Q*r := by positivity
    simp only [E] at hlast ⊢
    change _ ≤ _ * r
    change _ ≤ 4*Q*r*J at c2
    change _ ≤ 4*Q*r at k3
    linarith only [hfin, hlast, hq, c1, c2, c3, k3, c6]

end
end SteklovLean.Costa.InputFree
