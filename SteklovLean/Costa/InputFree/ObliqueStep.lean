module

public import SteklovLean.Costa.InputFree.ObliqueWeighted

@[expose] public section

/-!
# The absorption step for the oblique problem

At a small scale the weighted Hölder seminorm of the second derivative is bounded by half of itself
and the data. Near the flat side the boundary estimate is used, away from it the interior estimate.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Set Metric Filter Topology
open scoped ContDiff

variable {ρ l Λ β₀ B J α : ℝ}

theorem gen_sub_self {V : Type*} [NormedAddCommGroup V] (A : V) : ‖A - A‖ = 0 := by
  rw [sub_self, norm_zero]

/-- The bounds for the operators with frozen coefficients. -/
def FrozenBound (ρ α W : ℝ) (P : OblFun) : Prop := ∀ p δ, 0 < δ → Deep ρ δ p →
  (∀ z, ‖z - p‖ ≤ δ/2 → z.im ≤ 0 → δ^2 * δ^α * |opA (P.a p) (P.H z - P.H p)| ≤ W * ‖z - p‖^α) ∧
  (p.im = 0 → ∀ x : ℝ, ‖(x:ℂ) - p‖ ≤ δ/2 →
    δ^2 * δ^α * |(P.H x - P.H p) 1 (P.β p.re)| ≤ W * ‖(x:ℂ) - p‖^α)

theorem scaled_rpow {α R L t : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (hL : 1 ≤ L) {z : ℂ}
    (hz : ‖z‖ ≤ t) (ht : t ≤ R * L) : ‖z‖^α ≤ R^α * L := by
  calc ‖z‖^α ≤ (R*L)^α := Real.rpow_le_rpow (norm_nonneg _) (hz.trans ht) hα.le
    _ = R^α * L^α := Real.mul_rpow hR.le (by linarith)
    _ ≤ R^α * L := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hL hα1.le).trans_eq
        (Real.rpow_one _)) (Real.rpow_nonneg hR.le _)

set_option maxHeartbeats 1600000 in
/-- The estimate of the difference at two near points, before the choice of the scales. -/
theorem near_step (hl : 0 < l) (hΛ : 0 < Λ) (hβ : 0 < β₀) (hB : 0 ≤ B) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ (P : OblFun) (M U F W : ℝ), 0 ≤ M → 0 ≤ W →
      ObData ρ l Λ β₀ B J α U F P → HW ρ α M P.H → FrozenBound ρ α W P →
      ∀ (x y : ℂ) (δ η s R : ℝ), 0 < δ → Deep ρ δ x → Deep ρ δ y → 0 < η → η ≤ 1/(4*L) → 0 < s → s ≤ 1 →
        0 < R → ‖y - x‖ = R * η → R ≤ δ/(8*L) →
        δ^2 * δ^α * ‖P.H y - P.H x‖ ≤
          C * (8*M*(R^α*L)*(4*L*η) + W*(R^α*L)/s^2 + 8*M*(R^α*s^α)) := by
  obtain ⟨C₁, L₁, hC₁, hL₁, H₁⟩ := oblique_trace hl hΛ hβ hB
  obtain ⟨C₂, L₂, hC₂, hL₂, H₂⟩ := interior_local hl hΛ
  let L := max L₁ L₂
  have l1 : L₁ ≤ L := le_max_left _ _
  have l2 : L₂ ≤ L := le_max_right _ _
  have hL : 1 ≤ L := hL₁.trans l1
  have hL0 : 0 < L := by linarith
  refine ⟨C₁ + C₂, L, by positivity, hL, fun P M U F W hM hW hD h hF x y δ η s R hδ hx hy hη hηL hs hs1
    hR hxy hRδ => ?_⟩
  have hRL : R * L ≤ δ/8 := by
    rw [le_div_iff₀ (by positivity)] at hRδ; linarith
  have hRR : R ≤ R * L := by nlinarith
  have hRα : 0 < R^α := Real.rpow_pos_of_pos hR α
  have hsα : 0 < s^α := Real.rpow_pos_of_pos hs α
  have hη1 : η ≤ 1/4 := hηL.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  let w := δ^2 * δ^α
  have hw : 0 < w := by have := Real.rpow_pos_of_pos hδ α; positivity
  have hs2 : s^2 ≤ s := by nlinarith
  let X := 8*M*(R^α*L)*(4*L*η) + W*(R^α*L)/s^2 + 8*M*(R^α*s^α)
  have hX : 0 ≤ X := by positivity
  -- the variation of the second derivative
  have hvar {p a b : ℂ} (hp : Deep ρ δ p) (ha : ‖a - p‖ ≤ δ/2) (hai : a.im ≤ 0) (hb : ‖b - p‖ ≤ δ/2)
      (hbi : b.im ≤ 0) {t : ℝ} (hab : ‖a - b‖^α ≤ t) : ‖P.H a - P.H b‖ ≤ 8*M*t/w := by
    rw [le_div_iff₀ hw, mul_comm]
    exact (h.near hα1 hδ hp ha hai hb hbi).trans (mul_le_mul_of_nonneg_left hab (by positivity))
  have hsR {z : ℂ} {R' : ℝ} (hR' : 0 < R') (hRR' : R' ≤ R) (hz : ‖z‖ ≤ s) : ‖R' • z‖^α ≤ R^α * s^α := by
    rw [← Real.mul_rpow hR.le hs.le]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le
    rw [norm_smul, Real.norm_of_nonneg hR'.le]
    exact mul_le_mul hRR' hz (norm_nonneg _) hR.le
  have hnear {q z : ℂ} (hq : ‖q‖ ≤ 1) (hz : z ∈ closedBall q s) : ‖z‖ ≤ 2 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - q) + q‖ := by rw [sub_add_cancel]
      _ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  by_cases hc : -x.im ≤ R/2
  · -- the boundary estimate
    let p : ℂ := ((x.re : ℝ) : ℂ)
    have hpi : p.im = 0 := Complex.ofReal_im _
    have hpr : p.re = x.re := Complex.ofReal_re _
    have hp : Deep ρ δ p := ⟨hpi.le, by rw [hpr]; exact hx.2.1, by rw [hpi, add_zero]; exact hx.le_rho⟩
    have hpt (z : ℂ) : p + R • z - p = R • z := add_sub_cancel_left _ _
    have hnorm (z : ℂ) : ‖R • z‖ = R * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
    have him {z : ℂ} (hz : z.im ≤ 0) : (p + R • z).im ≤ 0 := by
      have : (p + R • z).im = R * z.im := by simp [p]
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hR.le hz
    have hdist {z : ℂ} {m : ℝ} (hz : ‖z‖ ≤ m) (hm : R*m ≤ δ/2) : ‖p + R • z - p‖ ≤ δ/2 := by
      rw [hpt, hnorm]; exact (mul_le_mul_of_nonneg_left hz hR.le).trans hm
    let a₁ : ℂ := R⁻¹ • (x - p)
    let a₂ : ℂ := R⁻¹ • (y - p)
    have e1 : p + R • a₁ = x := by simp only [a₁]; rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
    have e2 : p + R • a₂ = y := by simp only [a₂]; rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
    have n1 : ‖a₁‖ ≤ 1/2 := by
      have e : x - p = ((x.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [p]
      simp only [a₁]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, e, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx.1, inv_mul_le_iff₀ hR]
      linarith
    have n12 : ‖a₂ - a₁‖ = η := by
      simp only [a₁, a₂]
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, hxy,
        inv_mul_cancel_left₀ hR.ne']
    have n2 : ‖a₂‖ ≤ 1 := by
      calc ‖a₂‖ = ‖(a₂ - a₁) + a₁‖ := by rw [sub_add_cancel]
        _ ≤ 1 := (norm_add_le _ _).trans (by rw [n12]; linarith)
    have i1 : a₁.im ≤ 0 := by
      have : a₁.im = R⁻¹ * x.im := by simp [a₁, p]
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hR).le hx.1
    have i2 : a₂.im ≤ 0 := by
      have : a₂.im = R⁻¹ * y.im := by simp [a₂, p]
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hR).le hy.1
    have hpS := hp.mem hδ
    have hballL {z : ℂ} (hz : z ∈ closedBall (0:ℂ) L₁) : ‖p + R • z - p‖ ≤ δ/2 :=
      hdist ((mem_closedBall_zero_iff.mp hz).trans l1) (by linarith)
    have hpow {z : ℂ} (hz : ‖z‖ ≤ L) : ‖R • z‖^α ≤ R^α * L :=
      scaled_rpow hα hα1 hR hL (hnorm z).le (mul_le_mul_of_nonneg_left hz hR.le)
    have hκ {q : ℂ} (hq : ‖q‖ ≤ 1) (hqi : q.im ≤ 0) : ∀ z ∈ closedBall q s, z.im ≤ 0 →
        ‖P.H (p + R • z) - P.H (p + R • q)‖ ≤ 8*M*(R^α*s^α)/w := fun z hz hzi => by
      refine hvar hp (hdist (hnear hq hz) (by linarith)) (him hzi) (hdist hq (by linarith)) (him hqi) ?_
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      exact hsR hR le_rfl (by rwa [mem_closedBall, dist_eq_norm] at hz)
    have key := H₁ (P.a p) (hD.ell p hpS) (P.β p.re) (hD.β_im _ hpS.1) (hD.β_sup _ hpS.1) ρ P.u P.H hD.trace
      p R hpi hR (fun z hz hzi => ((hp.near (hballL hz) (him hzi)).mem (half_pos hδ)))
      (8*M*(R^α*L)/w) (W*(R^α*L)/w) (8*M*(R^α*s^α)/w) s hs hs1
      (fun z hz hzi => hvar hp (hballL hz) (him hzi) (by rw [sub_self, norm_zero]; positivity) hpi.le
        (by rw [hpt]; exact hpow ((mem_closedBall_zero_iff.mp hz).trans l1)))
      (fun z hz hzi => ?_) (fun t ht => ?_) a₁ a₂ (by linarith) i1 n2 i2
      (hκ (by linarith) i1) (hκ n2 i2)
    · rw [e1, e2, n12] at key
      have k1 := mul_le_mul_of_nonneg_left key hw.le
      have k2 : w * (C₁ * (8*M*(R^α*L)/w * η + W*(R^α*L)/w/s + 8*M*(R^α*s^α)/w)) =
          C₁ * (8*M*(R^α*L)*η + W*(R^α*L)/s + 8*M*(R^α*s^α)) := by field_simp
      rw [k2] at k1
      have k3 : 8*M*(R^α*L)*η + W*(R^α*L)/s + 8*M*(R^α*s^α) ≤ X := by
        have t1 : η ≤ 4*L*η := by nlinarith
        simp only [X]; gcongr
      refine k1.trans ((mul_le_mul_of_nonneg_left k3 hC₁.le).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) hX
    · rw [le_div_iff₀ hw, mul_comm]
      refine ((hF p δ hδ hp).1 _ (hballL hz) (him hzi)).trans (mul_le_mul_of_nonneg_left ?_ hW)
      rw [hpt]; exact hpow ((mem_closedBall_zero_iff.mp hz).trans l1)
    · have hz : ((t:ℝ):ℂ) ∈ closedBall (0:ℂ) L₁ := by
        rw [mem_closedBall_zero_iff, Complex.norm_real]; exact ht
      have e : p + R • (t:ℂ) = ((x.re + R*t : ℝ) : ℂ) := by simp [p]
      have h1 := (hF p δ hδ hp).2 hpi (x.re + R*t) (by rw [← e]; exact hballL hz)
      rw [← e] at h1
      rw [le_div_iff₀ hw, mul_comm]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hW)
      rw [hpt]; exact hpow ((mem_closedBall_zero_iff.mp hz).trans l1)
  · -- the interior estimate
    rw [not_le] at hc
    let R' := R/(4*L)
    have hR' : 0 < R' := by positivity
    have hRL' : R' * L = R/4 := by simp only [R']; field_simp
    have hRR' : R' ≤ R/4 := by rw [← hRL']; nlinarith
    have hpt (z : ℂ) : x + R' • z - x = R' • z := add_sub_cancel_left _ _
    have hnorm (z : ℂ) : ‖R' • z‖ = R' * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR'.le]
    have hin {z : ℂ} (hz : R' * ‖z‖ ≤ R/2) : (x + R' • z).im < 0 ∧ ‖x + R' • z - x‖ ≤ δ/2 := by
      have h1 := (Complex.abs_im_le_norm (R' • z)).trans ((hnorm z).trans_le hz)
      have h2 := (abs_le.mp h1).2
      constructor
      · rw [Complex.add_im]; linarith
      · rw [hpt, hnorm]; linarith
    have hinL {z : ℂ} (hz : z ∈ closedBall (0:ℂ) L₂) : R' * ‖z‖ ≤ R/2 := by
      have := mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hz).trans l2) hR'.le
      linarith
    have hin2 {z : ℂ} (hz : ‖z‖ ≤ 2) : R' * ‖z‖ ≤ R/2 := by nlinarith
    let q : ℂ := R'⁻¹ • (y - x)
    have e2 : x + R' • q = y := by simp only [q]; rw [smul_inv_smul₀ hR'.ne', add_sub_cancel]
    have nq : ‖q‖ = 4*L*η := by
      simp only [q]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR'.le, hxy]
      simp only [R']; field_simp
    have nq1 : ‖q‖ ≤ 1 := by
      rw [nq]; rw [le_div_iff₀ (by positivity)] at hηL; linarith
    have hxx : ‖x - x‖ ≤ δ/2 := by rw [sub_self, norm_zero]; positivity
    have hpow {z : ℂ} (hz : ‖z‖ ≤ L) : ‖R' • z‖^α ≤ R^α * L :=
      scaled_rpow hα hα1 hR hL (hnorm z).le (mul_le_mul (by linarith) hz (norm_nonneg _) hR.le)
    have key := H₂ (P.a x) (hD.ell x (hx.mem hδ)) ρ P.u P.H hD.trace x R' hR'
      (fun z hz => by
        have h1 := hin (hinL hz)
        have h2 := (hx.near h1.2 h1.1.le).mem (half_pos hδ)
        exact ⟨h2.1, h2.2.1, h1.1⟩)
      (8*M*(R^α*L)/w) (W*(R^α*L)/w) (8*M*(R^α*s^α)/w) s hs hs1
      (fun z hz => hvar hx (hin (hinL hz)).2 (hin (hinL hz)).1.le hxx hx.1 (by
        rw [hpt]; exact hpow ((mem_closedBall_zero_iff.mp hz).trans l2)))
      (fun z hz => ?_) q nq1
      (fun z hz => by
        have hz2 := hin (hin2 (hnear (by simp) hz))
        refine hvar hx hz2.2 hz2.1.le hxx hx.1 ?_
        rw [hpt]
        exact hsR hR' (by linarith) (mem_closedBall_zero_iff.mp hz))
      (fun z hz => by
        have hz2 := hin (hin2 (hnear nq1 hz))
        have hq2 := hin (z := q) (hin2 (by linarith))
        refine hvar hx hz2.2 hz2.1.le hq2.2 hq2.1.le ?_
        rw [add_sub_add_left_eq_sub, ← smul_sub]
        exact hsR hR' (by linarith) (by rwa [mem_closedBall, dist_eq_norm] at hz))
    · rw [e2, nq] at key
      have k1 := mul_le_mul_of_nonneg_left key hw.le
      have k2 : w * (C₂ * (8*M*(R^α*L)/w * (4*L*η) + W*(R^α*L)/w/s^2 + 8*M*(R^α*s^α)/w)) = C₂ * X := by
        simp only [X]; field_simp
      rw [k2] at k1
      exact k1.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
    · rw [le_div_iff₀ hw, mul_comm]
      have h1 := hin (hinL hz)
      refine ((hF x δ hδ hx).1 _ h1.2 h1.1.le).trans (mul_le_mul_of_nonneg_left ?_ hW)
      rw [hpt]; exact hpow ((mem_closedBall_zero_iff.mp hz).trans l2)

set_option maxHeartbeats 800000 in
/-- **The absorption step.** -/
theorem oblique_step (hρ : ρ ≤ 1) (hl : 0 < l) (hΛ : 0 < Λ) (hβ : 0 < β₀) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : OblFun) (M U F : ℝ), 0 ≤ M → 0 ≤ F → 0 ≤ U → ObData ρ l Λ β₀ B J α U F P →
      HW ρ α M P.H → HW ρ α (M/2 + K * (U + F)) P.H := by
  obtain ⟨C, L, hC, hL, HN⟩ := near_step (ρ := ρ) (J := J) hl hΛ hβ hB hα hα1
  have hL0 : 0 < L := by linarith
  obtain ⟨η, hη, hη1, hηC⟩ := small_power (show 0 < 1 - α by linarith)
    (show 0 < 1/(256*C*L^2 + 4*L) by positivity)
  have hηα : 0 < η^α := Real.rpow_pos_of_pos hη α
  have hηL : η ≤ 1/(4*L) := by
    refine (Real.self_le_rpow_of_le_one hη.le hη1 (by linarith : 1 - α ≤ 1)).trans (hηC.trans ?_)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hC (pow_pos hL0 2)])
  obtain ⟨s, hs, hs1, hsη⟩ := small_power hα (show 0 < η^α/(64*C) by positivity)
  let N := C*L/(s^2*η^α)
  have hN : 0 < N := by positivity
  obtain ⟨K₁, hK₁, H₁⟩ := frozen (ρ := ρ) (l := l) (Λ := Λ) (β₀ := β₀) (B := B) hρ hα hα1 hJ
    (show 0 < 1/(8*N) by positivity)
  obtain ⟨K₂, hK₂, H₂⟩ := interp_hessian (ρ := ρ) (l := l) (Λ := Λ) (β₀ := β₀) (B := B) (J := J) hα hα1
    (show 0 < η/(64*L) by positivity)
  refine ⟨N*K₁ + 16*L*K₂/η, by positivity, fun P M U F hM hF hU0 hD h x y δ hδ hx hy => ?_⟩
  have hp : 0 < δ^α := Real.rpow_pos_of_pos hδ α
  rcases eq_or_ne x y with rfl | hxy
  · have e : ‖P.H x - P.H x‖ = 0 := gen_sub_self (V := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) _
    rw [e, sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, mul_zero]
  let r := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hrα : 0 < r^α := Real.rpow_pos_of_pos hr α
  change _ ≤ _ * r^α
  by_cases hfar : η*δ/(8*L) < r
  · have h1 := H₂ P M U F hM hD h x δ hδ hx
    have h2 := H₂ P M U F hM hD h y δ hδ hy
    have h3 : δ^α ≤ 8*L/η * r^α := by
      calc δ^α ≤ (8*L/η * r)^α := by
            refine Real.rpow_le_rpow hδ.le ?_ hα.le
            rw [div_lt_iff₀ (by positivity)] at hfar
            rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
        _ = (8*L/η)^α * r^α := Real.mul_rpow (by positivity) hr.le
        _ ≤ 8*L/η * r^α := by
            refine mul_le_mul_of_nonneg_right ?_ hrα.le
            refine (Real.rpow_le_rpow_of_exponent_le ?_ hα1.le).trans_eq (Real.rpow_one _)
            rw [le_div_iff₀ hη]; linarith
    have h0 := hess_nonneg (P.H x - P.H y)
    have h4 : δ^2 * ‖P.H x - P.H y‖ ≤ 2 * (η/(64*L)*M + K₂*U) := by
      have h5 : ‖P.H x - P.H y‖ ≤ ‖P.H x‖ + ‖P.H y‖ := norm_sub_le (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) _ _
      have := mul_le_mul_of_nonneg_left h5 (sq_nonneg δ)
      linarith
    have h5 : 0 ≤ η/(64*L)*M + K₂*U := by positivity
    calc δ^2 * δ^α * ‖P.H x - P.H y‖ = (δ^2 * ‖P.H x - P.H y‖) * δ^α := by ring
      _ ≤ (2 * (η/(64*L)*M + K₂*U)) * (8*L/η * r^α) := mul_le_mul h4 h3 hp.le (by positivity)
      _ = (M/4 + 16*L*K₂/η*U) * r^α := by field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hrα.le
          have a1 : 0 ≤ N*K₁*(U+F) := by positivity
          have a2 : 0 ≤ 16*L*K₂/η*F := by positivity
          have a3 : (N*K₁ + 16*L*K₂/η)*(U+F) = N*K₁*(U+F) + 16*L*K₂/η*U + 16*L*K₂/η*F := by ring
          rw [a3]; linarith
  · rw [not_lt] at hfar
    let R := r/η
    have hR : 0 < R := by positivity
    have hRη : R*η = r := by simp only [R]; field_simp
    have hRα : R^α = r^α/η^α := Real.div_rpow hr.le hη.le α
    let W := 1/(8*N) * M + K₁ * (U + F)
    have hW : 0 ≤ W := by positivity
    have key := HN P M U F W hM hW hD h (fun p δ hδ hp => H₁ P M U F hM hF hD h p δ hδ hp) y x δ η s R hδ
      hy hx hη hηL hs hs1 hR hRη.symm (by
        simp only [R]
        rw [div_le_div_iff₀ hη (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hfar; linarith)
    refine key.trans ?_
    have e1 : C * (8*M*(R^α*L)*(4*L*η) + W*(R^α*L)/s^2 + 8*M*(R^α*s^α)) =
        (M*(32*C*L^2*(η/η^α)) + N*W + M*(8*C*(s^α/η^α))) * r^α := by
      rw [hRα]; simp only [N]; field_simp; ring
    have k4 : 32*C*L^2*(η/η^α) ≤ 1/8 := by
      have e1 : η/η^α = η^(1-α) := by rw [Real.rpow_sub hη, Real.rpow_one]
      rw [e1]
      have hz : 0 < 256*C*L^2 + 4*L := by positivity
      rw [le_div_iff₀ hz] at hηC
      have h0 : 0 < η^(1-α) := Real.rpow_pos_of_pos hη _
      nlinarith [mul_pos hL0 h0]
    have k5 : 8*C*(s^α/η^α) ≤ 1/8 := by
      rw [le_div_iff₀ (by positivity)] at hsη
      have : s^α/η^α ≤ 1/(64*C) := by
        rw [div_le_div_iff₀ hηα (by positivity)]; linarith
      calc 8*C*(s^α/η^α) ≤ 8*C*(1/(64*C)) := by gcongr
        _ = 1/8 := by field_simp; norm_num
    have k6 : N*W = M/8 + N*K₁*(U+F) := by simp only [W]; field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ hrα.le
    rw [k6]
    have k7 := mul_le_mul_of_nonneg_left k4 hM
    have k8 := mul_le_mul_of_nonneg_left k5 hM
    have a1 : 0 ≤ 16*L*K₂/η*(U+F) := by positivity
    have a2 : (N*K₁ + 16*L*K₂/η)*(U+F) = N*K₁*(U+F) + 16*L*K₂/η*(U+F) := by ring
    rw [a2]
    linarith

/-- **The weighted estimate for the oblique problem.** -/
theorem oblique_estimate (hρ : ρ ≤ 1) (hl : 0 < l) (hΛ : 0 < Λ) (hβ : 0 < β₀) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : OblFun) (M U F : ℝ), 0 ≤ M → 0 ≤ F → 0 ≤ U → ObData ρ l Λ β₀ B J α U F P →
      HW ρ α M P.H → HW ρ α (K * (U + F)) P.H ∧ ∀ x δ, 0 < δ → Deep ρ δ x →
        δ^2 * ‖P.H x‖ ≤ K * (U + F) ∧ δ * ‖P.g x‖ ≤ K * (U + F) := by
  obtain ⟨K, hK, H⟩ := oblique_step hρ hl hΛ hβ hB hJ hα hα1
  obtain ⟨K₁, hK₁, H₁⟩ := interp_both (ρ := ρ) (l := l) (Λ := Λ) (β₀ := β₀) (B := B) (J := J) hα hα1 one_pos
  refine ⟨2*K + K₁, by positivity, fun P M U F hM hF hU0 hD h => ?_⟩
  have hn (n : ℕ) : HW ρ α (M*(1/2)^n + 2*K*(U+F)) P.H := by
    induction n with
    | zero =>
      intro x y δ hδ hx hy
      refine (h x y δ hδ hx hy).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (norm_nonneg _) _))
      have : 0 ≤ 2*K*(U+F) := by positivity
      simpa using this
    | succ n ih =>
      have h1 := H P _ U F (by positivity) hF hU0 hD ih
      convert h1 using 1
      rw [pow_succ]; ring
  have hW : HW ρ α (2*K*(U+F)) P.H := fun x y δ hδ hx hy => by
    have ht : Tendsto (fun n : ℕ => (M*(1/2:ℝ)^n + 2*K*(U+F)) * ‖x - y‖^α) atTop
        (𝓝 ((M*0 + 2*K*(U+F)) * ‖x - y‖^α)) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M).add_const
        _).mul_const _
    rw [mul_zero, zero_add] at ht
    exact ge_of_tendsto' ht fun n => hn n x y δ hδ hx hy
  have hUF : 0 ≤ K₁ * (U + F) := by positivity
  have hUF1 : 0 ≤ K₁ * F := by positivity
  refine ⟨fun x y δ hδ hx hy => (hW x y δ hδ hx hy).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (norm_nonneg _) _)), fun x δ hδ hx => ?_⟩
  have h1 := H₁ P _ U F (by positivity) hD hW x δ hδ hx
  constructor <;> linarith [h1.1, h1.2]

end SteklovLean.Costa.InputFree
