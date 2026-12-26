module

public import SteklovLean.Costa.InputFree.ObliqueModel
public import SteklovLean.Costa.SchauderDifference

@[expose] public section

/-!
# Constant coefficients, and one-sided traces

The model estimate and the interior estimate `hessian_variation` for an elliptic operator with
constant coefficients, by a linear change of variables which preserves the half-plane; then the same
for solutions which are only given in the open half-plane and whose second derivatives extend
continuously to the line.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Set Metric Filter Topology InnerProductSpace Laplacian
open scoped ContDiff Manifold

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

theorem hess_nonneg (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : 0 ≤ ‖D‖ := norm_nonneg D

theorem gen_le_add {V : Type*} [NormedAddCommGroup V] (A D : V) : ‖A‖ ≤ ‖D‖ + ‖A - D‖ := by
  linarith [norm_sub_norm_le A D]

theorem hess_le_add (A D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ‖A‖ ≤ ‖D‖ + ‖A - D‖ := gen_le_add A D

theorem gen_sub_two {V : Type*} [NormedAddCommGroup V] {A D : V} {t : ℝ} (hA : ‖A‖ ≤ t) (hD : ‖D‖ ≤ t) :
    ‖A - D‖ ≤ 2 * t := (norm_sub_le _ _).trans (by linarith)

theorem hess_sub_two {A D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {t : ℝ} (hA : ‖A‖ ≤ t) (hD : ‖D‖ ≤ t) :
    ‖A - D‖ ≤ 2 * t := gen_sub_two (V := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (A := A) (D := D) hA hD

theorem hess_sub_rev (A D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ‖A - D‖ = ‖D - A‖ := norm_sub_rev A D

/-- The principal part with coefficients `a`. -/
def opA (a : Fin 3 → ℝ) (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℝ :=
  a 0 * D 1 1 + a 1 * (D 1 Complex.I + D Complex.I 1) + a 2 * D Complex.I Complex.I

/-- Ellipticity. -/
def Elliptic (l M : ℝ) (a : Fin 3 → ℝ) : Prop := ∀ x y : ℝ,
  l * (x^2 + y^2) ≤ a 0 * x^2 + 2 * a 1 * x * y + a 2 * y^2 ∧
    a 0 * x^2 + 2 * a 1 * x * y + a 2 * y^2 ≤ M * (x^2 + y^2)

theorem opA_sub (a : Fin 3 → ℝ) (D E : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : opA a (D - E) = opA a D - opA a E := by
  simp only [opA, _root_.sub_apply]; ring

theorem second_apply_le (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |D x y| ≤ ‖D‖ := by
  have := D.le_opNorm₂ x y
  rwa [hx, hy, mul_one, mul_one] at this

theorem opA_abs_le {a : Fin 3 → ℝ} {N : ℝ} (ha : ∀ i, |a i| ≤ N) (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    |opA a D| ≤ 4 * N * ‖D‖ := by
  have hN : 0 ≤ N := (abs_nonneg _).trans (ha 0)
  have o : ‖(1:ℂ)‖ = 1 := by simp
  have i : ‖Complex.I‖ = 1 := by simp
  have h1 := mul_le_mul (ha 0) (second_apply_le D o o) (abs_nonneg _) hN
  have h2 := mul_le_mul (ha 1) ((abs_add_le _ _).trans (add_le_add (second_apply_le D o i)
    (second_apply_le D i o))) (abs_nonneg _) hN
  have h3 := mul_le_mul (ha 2) (second_apply_le D i i) (abs_nonneg _) hN
  rw [opA]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  linarith

theorem Elliptic.abs_le {l M : ℝ} (hl : 0 < l) {a : Fin 3 → ℝ} (h : Elliptic l M a) (i : Fin 3) :
    |a i| ≤ M := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := h 1 (-1)
  norm_num at h1 h2 h3 h4
  rw [_root_.abs_le]
  fin_cases i <;> constructor <;> simp <;> linarith

/-- Pull-back of a bilinear form. -/
def pull (T : ℂ →L[ℝ] ℂ) (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := D.bilinearComp T T

theorem pull_apply (T : ℂ →L[ℝ] ℂ) (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (x y : ℂ) : pull T D x y = D (T x) (T y) := rfl

theorem pull_sub (T : ℂ →L[ℝ] ℂ) (D E : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : pull T (D - E) = pull T D - pull T E := rfl

theorem pull_norm {T : ℂ →L[ℝ] ℂ} {L : ℝ} (hT : ‖T‖ ≤ L) (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    ‖pull T D‖ ≤ L^2 * ‖D‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hT
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
  rw [pull_apply]
  have h1 := T.le_of_opNorm_le hT x
  have h2 := T.le_of_opNorm_le hT y
  calc _ ≤ ‖D‖ * ‖T x‖ * ‖T y‖ := D.le_opNorm₂ _ _
    _ ≤ ‖D‖ * (L * ‖x‖) * (L * ‖y‖) := by gcongr
    _ = _ := by ring

theorem second_comp_linear {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (T : ℂ →L[ℝ] ℂ) (y : ℂ) :
    D2 (fun y => v (T y)) y = pull T (D2 v (T y)) := by
  have hd := hv.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : fderiv ℝ (fun y => v (T y)) = fun y => (fderiv ℝ v (T y)).comp T :=
    funext fun y => ((hd (T y)).hasFDerivAt.comp y T.hasFDerivAt).fderiv
  rw [h1]
  have h2 : HasFDerivAt (fun y => fderiv ℝ v (T y)) ((D2 v (T y)).comp T) y :=
    (hd2 (T y)).hasFDerivAt.comp y T.hasFDerivAt
  have h3 := h2.clm_comp (hasFDerivAt_const T y)
  rw [h3.fderiv]
  ext
  simp [pull_apply]

/-- **Normal form of a constant elliptic matrix.** -/
theorem exists_normal_form {l M : ℝ} (hl : 0 < l) (hM : 0 < M) : ∃ L : ℝ, 1 ≤ L ∧
    ∀ a : Fin 3 → ℝ, Elliptic l M a → ∃ (T S : ℂ →L[ℝ] ℂ) (t c μ : ℝ),
      (∀ y, T (S y) = y) ∧ (∀ y, S (T y) = y) ∧ ‖T‖ ≤ L ∧ ‖S‖ ≤ 1/2 ∧ 0 < t ∧ t ≤ L ∧ 0 < c ∧ c ≤ L ∧
      0 < μ ∧ μ ≤ L ∧ (T 1 = (t:ℂ)) ∧ (∀ y, (T y).im = c * y.im) ∧ (∀ y, (S y).im = y.im / c) ∧
      ∀ D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, D (T 1) (T 1) + D (T Complex.I) (T Complex.I) = μ * opA a D := by
  let m := √l
  let N := √M
  have hm : 0 < m := Real.sqrt_pos.mpr hl
  have hN : 0 < N := Real.sqrt_pos.mpr hM
  let ρ := 2 * (2/m + N/m^2)
  have hρ : 0 < ρ := by positivity
  refine ⟨1 + 3*ρ*N + ρ^2, by nlinarith [mul_pos hρ hN, sq_nonneg ρ], fun a ha => ?_⟩
  have h2 := ha 0 1
  have h3 := ha 1 (-a 1 / a 2)
  norm_num at h2
  have ha2 : 0 < a 2 := hl.trans_le h2.1
  have e3 : a 0 * 1^2 + 2 * a 1 * 1 * (-a 1 / a 2) + a 2 * (-a 1/a 2)^2 = a 0 - a 1^2/a 2 := by
    field_simp; ring
  rw [e3] at h3
  have h4 : l ≤ a 0 - a 1^2/a 2 := le_trans (by nlinarith [sq_nonneg (-a 1 / a 2)]) h3.1
  have h1 := ha 1 0
  norm_num at h1
  have h5 : 0 ≤ a 1^2/a 2 := by positivity
  let t₁ := √(a 0 - a 1^2/a 2)
  let t₃ := √(a 2)
  let t₂ := a 1 / t₃
  have p1 : m ≤ t₁ := Real.sqrt_le_sqrt h4
  have p2 : t₁ ≤ N := Real.sqrt_le_sqrt (by linarith)
  have p3 : m ≤ t₃ := Real.sqrt_le_sqrt h2.1
  have p4 : t₃ ≤ N := Real.sqrt_le_sqrt h2.2
  have q1 : 0 < t₁ := hm.trans_le p1
  have q3 : 0 < t₃ := hm.trans_le p3
  have s3 : t₃^2 = a 2 := Real.sq_sqrt ha2.le
  have s1 : t₁^2 = a 0 - a 1^2/a 2 := Real.sq_sqrt (hl.le.trans h4)
  have s2 : t₂^2 = a 1^2/a 2 := by simp only [t₂]; rw [div_pow, s3]
  have p5 : |t₂| ≤ N := by
    refine Real.abs_le_sqrt ?_
    rw [s2]; nlinarith
  let T : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight ((ρ*t₁ : ℝ) : ℂ) + Complex.imCLM.smulRight (⟨ρ*t₂, ρ*t₃⟩ : ℂ)
  let S : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight ((1/(ρ*t₁) : ℝ) : ℂ) +
    Complex.imCLM.smulRight (⟨-t₂/(ρ*t₁*t₃), 1/(ρ*t₃)⟩ : ℂ)
  have hT (y : ℂ) : T y = ⟨ρ*(t₁*y.re + t₂*y.im), ρ*t₃*y.im⟩ := by
    apply Complex.ext <;> simp [T] <;> ring
  have hS (y : ℂ) : S y = ⟨1/(ρ*t₁)*(y.re - t₂/t₃*y.im), y.im/(ρ*t₃)⟩ := by
    apply Complex.ext <;> simp [S] <;> field_simp
    ring
  have hnorm (y : ℂ) : ‖y‖ ≤ |y.re| + |y.im| := Complex.norm_le_abs_re_add_abs_im y
  refine ⟨T, S, ρ*t₁, ρ*t₃, ρ^2, fun y => ?_, fun y => ?_, ?_, ?_, by positivity, ?_, by positivity, ?_,
    by positivity, ?_, ?_, fun y => by rw [hT], fun y => by rw [hS], fun D => ?_⟩
  · rw [hS, hT]; apply Complex.ext <;> simp <;> field_simp
    ring
  · rw [hT, hS]; apply Complex.ext <;> simp <;> field_simp
    ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h6 := hnorm (T y)
    rw [hT] at h6 ⊢
    simp only at h6
    have a1 := Complex.abs_re_le_norm y
    have a2 := Complex.abs_im_le_norm y
    have b1 : |ρ*(t₁*y.re + t₂*y.im)| ≤ ρ*(N*‖y‖ + N*‖y‖) := by
      rw [abs_mul, abs_of_pos hρ]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hρ.le
      rw [abs_mul, abs_mul, abs_of_pos q1]
      gcongr
    have b2 : |ρ*t₃*y.im| ≤ ρ*N*‖y‖ := by
      rw [abs_mul, abs_of_pos (by positivity)]; gcongr
    have : 0 ≤ (1 + ρ^2) * ‖y‖ := by positivity
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    have h6 := hnorm (S y)
    rw [hS] at h6 ⊢
    simp only at h6
    have a1 := Complex.abs_re_le_norm y
    have a2 := Complex.abs_im_le_norm y
    have b0 : |t₂/t₃*y.im| ≤ N/m*‖y‖ := by
      rw [abs_mul, abs_div, abs_of_pos q3]; gcongr
    have b1 : |1/(ρ*t₁)*(y.re - t₂/t₃*y.im)| ≤ 1/(ρ*m)*(‖y‖ + N/m*‖y‖) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul (by gcongr) ((abs_sub _ _).trans (add_le_add a1 b0)) (abs_nonneg _) (by positivity)
    have b2 : |y.im/(ρ*t₃)| ≤ ‖y‖/(ρ*m) := by
      rw [abs_div, abs_of_pos (show 0 < ρ*t₃ by positivity)]; gcongr
    have e : 1/(ρ*m)*(‖y‖ + N/m*‖y‖) + ‖y‖/(ρ*m) = 1/2*‖y‖ := by
      have hz : 2/m + N/m^2 ≠ 0 := by positivity
      simp only [ρ]; field_simp; ring
    linarith
  · nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr p2), mul_pos hρ hN, sq_nonneg ρ]
  · nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr p4), mul_pos hρ hN, sq_nonneg ρ]
  · nlinarith [mul_pos hρ hN]
  · rw [hT]; apply Complex.ext <;> simp
  · have e1 : T 1 = (ρ*t₁) • (1:ℂ) := by rw [hT]; apply Complex.ext <;> simp
    have e2 : T Complex.I = (ρ*t₂) • (1:ℂ) + (ρ*t₃) • Complex.I := by
      rw [hT]; apply Complex.ext <;> simp
    have h12 : t₂ * t₃ = a 1 := div_mul_cancel₀ _ q3.ne'
    have h11 : t₁^2 + t₂^2 = a 0 := by rw [s1, s2]; ring
    rw [e1, e2, opA, ← h11, ← h12, ← s3]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring

/-- The boundary estimate with constant coefficients. -/
theorem oblique_const {l M β B : ℝ} (hl : 0 < l) (hM : 0 < M) (hβ : 0 < β) (hB : 0 ≤ B) :
    ∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ (a : Fin 3 → ℝ), Elliptic l M a → ∀ (b : ℂ), β ≤ b.im → ‖b‖ ≤ B →
      ∀ (v : ℂ → ℝ), ContDiff ℝ 2 v → ∀ ε G κ s : ℝ, 0 < s → s ≤ 1 →
      (∀ y ∈ closedBall (0:ℂ) L, y.im ≤ 0 → ‖D2 v y - D2 v 0‖ ≤ ε) →
      (∀ y ∈ closedBall (0:ℂ) L, y.im ≤ 0 → |opA a (D2 v y - D2 v 0)| ≤ G) →
      (∀ x : ℝ, |x| ≤ L → |(D2 v x - D2 v 0) 1 b| ≤ G) →
      ∀ h₁ h₂ : ℂ, ‖h₁‖ ≤ 1 → h₁.im ≤ 0 → ‖h₂‖ ≤ 1 → h₂.im ≤ 0 →
        (∀ y ∈ closedBall h₁ s, y.im ≤ 0 → ‖D2 v y - D2 v h₁‖ ≤ κ) →
        (∀ y ∈ closedBall h₂ s, y.im ≤ 0 → ‖D2 v y - D2 v h₂‖ ≤ κ) →
        ‖D2 v h₂ - D2 v h₁‖ ≤ C * (ε * ‖h₂ - h₁‖ + G / s + κ) := by
  obtain ⟨L, hL, HT⟩ := exists_normal_form hl hM
  have hL0 : 0 < L := by linarith
  obtain ⟨C, hC, H⟩ := oblique_model (show 0 < β/L by positivity) hB
  refine ⟨C*L^2, 8*L, by positivity, by linarith, fun a ha b hb hbB v hv ε G κ s hs hs1 hε hG hGb
    h₁ h₂ n1 i1 n2 i2 hκ₁ hκ₂ => ?_⟩
  obtain ⟨T, S, t, c, μ, hTS, hST, hT, hS, ht, htL, hc, hcL, hμ, hμL, hT1, hTi, hSi, hop⟩ := HT a ha
  have h80 : (0:ℂ) ∈ closedBall (0:ℂ) (8*L) := mem_closedBall_self (by positivity)
  have hε0 : 0 ≤ ε := (norm_nonneg (D2 v 0 - D2 v 0)).trans (hε 0 h80 le_rfl)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 h80 le_rfl)
  have hκ0 : 0 ≤ κ := (norm_nonneg (D2 v h₁ - D2 v h₁)).trans (hκ₁ h₁ (mem_closedBall_self hs.le) i1)
  have hu : ContDiff ℝ 2 fun y => v (T y) := hv.comp T.contDiff
  have hTn (y : ℂ) := T.le_of_opNorm_le hT y
  have hSn (y : ℂ) := S.le_of_opNorm_le hS y
  have hT0 : T 0 = 0 := map_zero T
  have hmem {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 8) : T y ∈ closedBall (0:ℂ) (8*L) := by
    rw [mem_closedBall_zero_iff] at hy ⊢; nlinarith [hTn y]
  have him {y : ℂ} (hy : y.im ≤ 0) : (T y).im ≤ 0 := by
    rw [hTi]; exact mul_nonpos_of_nonneg_of_nonpos hc.le hy
  have hSim {y : ℂ} (hy : y.im ≤ 0) : (S y).im ≤ 0 := by
    rw [hSi]; exact div_nonpos_of_nonpos_of_nonneg hy hc.le
  have hκ' {h : ℂ} (hκ : ∀ y ∈ closedBall h s, y.im ≤ 0 → ‖D2 v y - D2 v h‖ ≤ κ) :
      ∀ y ∈ closedBall (S h) (s/L), y.im ≤ 0 →
        ‖D2 (fun y => v (T y)) y - D2 (fun y => v (T y)) (S h)‖ ≤ L^2*κ := fun y hy hyi => by
    rw [second_comp_linear hv, second_comp_linear hv, ← pull_sub, hTS]
    refine (pull_norm hT _).trans (mul_le_mul_of_nonneg_left (hκ _ ?_ (him hyi)) (by positivity))
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have h1 := hTn (y - S h)
    rw [map_sub, hTS] at h1
    calc _ ≤ L * ‖y - S h‖ := h1
      _ ≤ L * (s/L) := by gcongr
      _ = s := by field_simp
  have key := H (S b) (by
      rw [hSi, div_le_div_iff₀ hL0 hc]
      nlinarith) ((hSn b).trans (by linarith [norm_nonneg b])) _ hu (L^2*ε) (L*G) (L^2*κ) (s/L)
    (by positivity) ((div_le_one hL0).mpr (hs1.trans hL)) (fun y hy hyi => ?_) (fun y hy hyi => ?_)
    (fun x hx => ?_) (S h₁) (S h₂) ((hSn _).trans (by linarith)) (hSim i1)
    ((hSn _).trans (by linarith)) (hSim i2) (by
      rw [← map_sub]; exact (hSn _).trans (by linarith [norm_sub_le h₂ h₁])) (hκ' hκ₁) (hκ' hκ₂)
  · have e : D2 v h₂ - D2 v h₁ = pull S (D2 (fun y => v (T y)) (S h₂) - D2 (fun y => v (T y)) (S h₁)) := by
      rw [second_comp_linear hv, second_comp_linear hv, hTS, hTS, ← pull_sub]
      ext
      simp only [pull_apply, hTS]
    rw [e]
    refine (pull_norm hS _).trans ?_
    have h1 : ‖S h₂ - S h₁‖ ≤ ‖h₂ - h₁‖ := by
      rw [← map_sub]; exact (hSn _).trans (by linarith [norm_nonneg (h₂ - h₁)])
    have h2 : L*G/(s/L) = L^2*(G/s) := by field_simp
    rw [h2] at key
    have h3 : 0 ≤ C * (L^2*ε * ‖S h₂ - S h₁‖ + L^2*(G/s) + L^2*κ) := by positivity
    calc _ ≤ 1 * (C * (L^2*ε * ‖S h₂ - S h₁‖ + L^2*(G/s) + L^2*κ)) :=
          mul_le_mul (by norm_num) key (hess_nonneg _) zero_le_one
      _ ≤ 1 * (C * (L^2*ε * ‖h₂ - h₁‖ + L^2*(G/s) + L^2*κ)) := by gcongr
      _ = _ := by ring
  · rw [second_comp_linear hv, second_comp_linear hv, ← pull_sub, hT0]
    exact (pull_norm hT _).trans (mul_le_mul_of_nonneg_left (hε _ (hmem hy) (him hyi)) (by positivity))
  · have e : Δ (fun y => v (T y)) y - Δ (fun y => v (T y)) 0 = μ * opA a (D2 v (T y) - D2 v 0) := by
      rw [laplacian_eq_fderiv_two, laplacian_eq_fderiv_two, second_comp_linear hv, second_comp_linear hv,
        hT0, opA_sub, mul_sub, ← hop, ← hop]
      rfl
    rw [e, abs_mul, abs_of_pos hμ]
    exact mul_le_mul hμL (hG _ (hmem hy) (him hyi)) (abs_nonneg _) hL0.le
  · have hTx : T x = ((t*x : ℝ) : ℂ) := by
      have : (x:ℂ) = x • (1:ℂ) := by simp
      rw [this, map_smul, hT1]; simp [mul_comm]
    have e : D2 (fun y => v (T y)) x 1 (S b) - D2 (fun y => v (T y)) 0 1 (S b) =
        t * (D2 v ((t*x : ℝ) : ℂ) - D2 v 0) 1 b := by
      rw [second_comp_linear hv, second_comp_linear hv, pull_apply, pull_apply, hTS, hT1, hT0, hTx,
        show ((t:ℝ):ℂ) = t • (1:ℂ) by simp]
      simp only [map_smul, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]; ring
    rw [e, abs_mul, abs_of_pos ht]
    refine mul_le_mul htL (hGb _ ?_) (abs_nonneg _) hL0.le
    rw [abs_mul, abs_of_pos ht]
    have := mul_le_mul htL hx (abs_nonneg _) hL0.le
    linarith

/-- The interior estimate with constant coefficients. -/
theorem interior_const {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ (a : Fin 3 → ℝ), Elliptic l M a →
      ∀ (v : ℂ → ℝ), ContDiff ℝ 2 v → ∀ ε G κ s : ℝ, 0 < s → s ≤ 1 →
      (∀ y ∈ closedBall (0:ℂ) L, ‖D2 v y - D2 v 0‖ ≤ ε) →
      (∀ y ∈ closedBall (0:ℂ) L, |opA a (D2 v y - D2 v 0)| ≤ G) →
      ∀ h : ℂ, ‖h‖ ≤ 1 → (∀ y ∈ closedBall (0:ℂ) s, ‖D2 v y - D2 v 0‖ ≤ κ) →
        (∀ y ∈ closedBall h s, ‖D2 v y - D2 v h‖ ≤ κ) →
        ‖D2 v h - D2 v 0‖ ≤ C * (ε * ‖h‖ + G / s^2 + κ) := by
  obtain ⟨L, hL, HT⟩ := exists_normal_form hl hM
  have hL0 : 0 < L := by linarith
  obtain ⟨C, hC, H⟩ := hessian_variation
  refine ⟨(4*C + 2)*L^3, 4*L, by positivity, by linarith, fun a ha v hv ε G κ s hs hs1 hε hG
    h n1 hκ₁ hκ₂ => ?_⟩
  obtain ⟨T, S, t, c, μ, hTS, hST, hT, hS, ht, htL, hc, hcL, hμ, hμL, hT1, hTi, hSi, hop⟩ := HT a ha
  have h80 : (0:ℂ) ∈ closedBall (0:ℂ) (4*L) := mem_closedBall_self (by positivity)
  have hε0 : 0 ≤ ε := (norm_nonneg (D2 v 0 - D2 v 0)).trans (hε 0 h80)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 h80)
  have hκ0 : 0 ≤ κ := (norm_nonneg (D2 v h - D2 v h)).trans (hκ₂ h (mem_closedBall_self hs.le))
  have hu : ContDiff ℝ 2 fun y => v (T y) := hv.comp T.contDiff
  have hTn (y : ℂ) := T.le_of_opNorm_le hT y
  have hSn (y : ℂ) := S.le_of_opNorm_le hS y
  have hT0 : T 0 = 0 := map_zero T
  have hmem {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 4) : T y ∈ closedBall (0:ℂ) (4*L) := by
    rw [mem_closedBall_zero_iff] at hy ⊢; nlinarith [hTn y]
  have hκ' {h : ℂ} (hκ : ∀ y ∈ closedBall h s, ‖D2 v y - D2 v h‖ ≤ κ) :
      ∀ y ∈ closedBall (S h) (2*(s/(2*L))),
        ‖D2 (fun y => v (T y)) y - D2 (fun y => v (T y)) (S h)‖ ≤ L^2*κ := fun y hy => by
    rw [second_comp_linear hv, second_comp_linear hv, ← pull_sub, hTS]
    refine (pull_norm hT _).trans (mul_le_mul_of_nonneg_left (hκ _ ?_) (by positivity))
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have h1 := hTn (y - S h)
    rw [map_sub, hTS] at h1
    calc _ ≤ L * ‖y - S h‖ := h1
      _ ≤ L * (2*(s/(2*L))) := by gcongr
      _ = s := by field_simp
  have hS0 : S 0 = 0 := map_zero S
  have hκ0' := hκ' hκ₁
  rw [hS0] at hκ0'
  have key := H _ hu (L^2*ε) (L*G) (L^2*κ) (s/(2*L)) (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) (fun y hy => ?_) (fun y hy => ?_)
    (S h) ((hSn _).trans (by linarith)) hκ0' (hκ' hκ₂)
  · have e : D2 v h - D2 v 0 = pull S (D2 (fun y => v (T y)) (S h) - D2 (fun y => v (T y)) 0) := by
      rw [second_comp_linear hv, second_comp_linear hv, hTS, hT0, ← pull_sub]
      ext
      simp only [pull_apply, hTS]
    rw [e]
    refine (pull_norm hS _).trans ?_
    have h1 : ‖S h‖ ≤ ‖h‖ := (hSn _).trans (by linarith [norm_nonneg h])
    have h2 : L*G/(s/(2*L))^2 = 4*L^3*(G/s^2) := by field_simp; ring
    rw [h2] at key
    have hL23 : L^2 ≤ L^3 := by nlinarith [sq_nonneg L]
    have h3 : 0 ≤ C * (L^2*ε * ‖S h‖ + 4*L^3*(G/s^2)) + 2*(L^2*κ) := by positivity
    calc _ ≤ 1 * (C * (L^2*ε * ‖S h‖ + 4*L^3*(G/s^2)) + 2*(L^2*κ)) :=
          mul_le_mul (by norm_num) key (hess_nonneg _) zero_le_one
      _ ≤ 1 * (C * (L^3*ε * ‖h‖ + 4*L^3*(G/s^2)) + 2*(L^3*κ)) := by gcongr
      _ = L^3 * (C*(ε*‖h‖) + 4*C*(G/s^2) + 2*κ) := by ring
      _ ≤ L^3 * ((4*C+2)*(ε*‖h‖) + (4*C+2)*(G/s^2) + (4*C+2)*κ) := by gcongr <;> linarith
      _ = _ := by ring
  · rw [second_comp_linear hv, second_comp_linear hv, ← pull_sub, hT0]
    exact (pull_norm hT _).trans (mul_le_mul_of_nonneg_left (hε _ (hmem hy)) (by positivity))
  · have e : Δ (fun y => v (T y)) y - Δ (fun y => v (T y)) 0 = μ * opA a (D2 v (T y) - D2 v 0) := by
      rw [laplacian_eq_fderiv_two, laplacian_eq_fderiv_two, second_comp_linear hv, second_comp_linear hv,
        hT0, opA_sub, mul_sub, ← hop, ← hop]
      rfl
    rw [e, abs_mul, abs_of_pos hμ]
    exact mul_le_mul hμL (hG _ (hmem hy)) (abs_nonneg _) hL0.le

/-! ### Local functions and traces -/

/-- A function of class `C²` near a compact set agrees there with a function on the plane. -/
theorem exists_global {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) : ∃ V : ℂ → ℝ, ContDiff ℝ 2 V ∧ ∀ y ∈ K, V =ᶠ[𝓝 y] f := by
  obtain ⟨t, ht, hKt, htU⟩ := exists_compact_between hK hU hKU
  obtain ⟨g, hg1, hg0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 2) 𝓘(ℝ, ℂ)
    hK.isClosed hKt
  have hgs : ContDiff ℝ 2 g := g.contMDiff.contDiff
  refine ⟨fun y => g y * f y, contDiff_iff_contDiffAt.mpr fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ U
    · exact hgs.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ht.isClosed.isOpen_compl.mem_nhds fun h => hy (htU h)] with z hz
      rw [hg0 z hz, zero_mul]
  · filter_upwards [Filter.eventually_of_mem (nhds_le_nhdsSet hy hg1) fun _ h => h] with z hz
    rw [hz, one_mul]

theorem scaled_second {u : ℂ → ℝ} {x y : ℂ} {R : ℝ} (hR : 0 < R) (hu : ContDiffAt ℝ 2 u (x + R • y)) :
    D2 (fun y : ℂ => (R^2)⁻¹ * u (x + R • y)) y = D2 u (x + R • y) := by
  have h2 : ContDiffAt ℝ 2 (fun y : ℂ => u (x + R • y)) y :=
    hu.comp y (scaled_contDiff x R).contDiffAt
  have h1 : fderiv ℝ (fun y : ℂ => (R^2)⁻¹ * u (x + R • y)) =ᶠ[𝓝 y]
      fun y => (R^2)⁻¹ • fderiv ℝ (fun y : ℂ => u (x + R • y)) y := by
    filter_upwards [h2.eventually (by simp)] with z hz
    exact fderiv_const_mul (hz.differentiableAt (by simp)) _
  have h3 : DifferentiableAt ℝ (fderiv ℝ fun y : ℂ => u (x + R • y)) y :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [h1.fderiv_eq, fderiv_fun_const_smul h3, fderiv_two_scaled hu, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- The half-square with the flat side, without the other sides. -/
def halfOpen (ρ : ℝ) : Set ℂ := {z | |z.re| < ρ ∧ -ρ < z.im ∧ z.im ≤ 0}

/-- The open half-square. -/
def halfInt (ρ : ℝ) : Set ℂ := {z | |z.re| < ρ ∧ -ρ < z.im ∧ z.im < 0}

theorem isOpen_halfInt (ρ : ℝ) : IsOpen (halfInt ρ) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem halfInt_subset (ρ : ℝ) : halfInt ρ ⊆ halfOpen ρ := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩

/-- A small shift into the half-square. -/
theorem exists_shift {ρ : ℝ} {V : Type*} [NormedAddCommGroup V] {H : ℂ → V}
    (hH : ContinuousOn H (halfOpen ρ)) {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ halfOpen ρ)
    {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ K, z - τ * Complex.I ∈ halfInt ρ ∧ ‖H (z - τ * Complex.I) - H z‖ ≤ ϖ := by
  by_contra hcon
  push Not at hcon
  have hτ (n : ℕ) : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  choose z hz hzz using fun n : ℕ => hcon (1/((n:ℝ)+1)) (hτ n)
  obtain ⟨w, hw, φ, hφ, hl⟩ := hK.tendsto_subseq hz
  have hwS := hKS hw
  have h0 : Tendsto (fun n => ((1/((φ n:ℝ)+1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const Complex.I
    simpa using h2
  have hl2 : Tendsto (fun n => z (φ n) - ((1/((φ n:ℝ)+1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 w) := by
    simpa using hl.sub h0
  have hU : {z : ℂ | |z.re| < ρ ∧ -ρ < z.im} ∈ 𝓝 w :=
    ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds ⟨hwS.1, hwS.2.1⟩
  have hmem : ∀ᶠ n in atTop, z (φ n) - ((1/((φ n:ℝ)+1) : ℝ) : ℂ) * Complex.I ∈ halfInt ρ := by
    filter_upwards [hl2.eventually hU] with n hn
    refine ⟨hn.1, hn.2, ?_⟩
    have h3 := (hKS (hz (φ n))).2.2
    have h4 := hτ (φ n)
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im]
    linarith
  have hc := hH w hwS
  have t1 : Tendsto (fun n => H (z (φ n))) atTop (𝓝 (H w)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl, .of_forall fun n => hKS (hz (φ n))⟩)
  have t2 : Tendsto (fun n => H (z (φ n) - ((1/((φ n:ℝ)+1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (H w)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl2, hmem.mono fun n hn => halfInt_subset ρ hn⟩)
  have t3 := (t2.sub t1).norm
  rw [sub_self, norm_zero] at t3
  obtain ⟨n, h1, h2⟩ := (hmem.and (t3.eventually (gt_mem_nhds hϖ))).exists
  exact absurd (hzz (φ n) h1) (not_lt.mpr h2.le)

/-- A solution in the half-square with the trace of its second derivative. -/
structure HessTrace (ρ : ℝ) (u : ℂ → ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 u (halfInt ρ)
  cont : ContinuousOn H (halfOpen ρ)
  eq : ∀ z ∈ halfInt ρ, H z = D2 u z

/-- **The boundary estimate for traces.** -/
theorem oblique_trace {l M β B : ℝ} (hl : 0 < l) (hM : 0 < M) (hβ : 0 < β) (hB : 0 ≤ B) :
    ∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ (a : Fin 3 → ℝ), Elliptic l M a → ∀ (b : ℂ), β ≤ b.im → ‖b‖ ≤ B →
      ∀ (ρ : ℝ) (u : ℂ → ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ), HessTrace ρ u H →
      ∀ (p : ℂ) (R : ℝ), p.im = 0 → 0 < R →
      (∀ y ∈ closedBall (0:ℂ) L, y.im ≤ 0 → p + R • y ∈ halfOpen ρ) → ∀ ε G κ s : ℝ, 0 < s → s ≤ 1 →
      (∀ y ∈ closedBall (0:ℂ) L, y.im ≤ 0 → ‖H (p + R • y) - H p‖ ≤ ε) →
      (∀ y ∈ closedBall (0:ℂ) L, y.im ≤ 0 → |opA a (H (p + R • y) - H p)| ≤ G) →
      (∀ x : ℝ, |x| ≤ L → |(H (p + R • (x:ℂ)) - H p) 1 b| ≤ G) →
      ∀ h₁ h₂ : ℂ, ‖h₁‖ ≤ 1 → h₁.im ≤ 0 → ‖h₂‖ ≤ 1 → h₂.im ≤ 0 →
        (∀ y ∈ closedBall h₁ s, y.im ≤ 0 → ‖H (p + R • y) - H (p + R • h₁)‖ ≤ κ) →
        (∀ y ∈ closedBall h₂ s, y.im ≤ 0 → ‖H (p + R • y) - H (p + R • h₂)‖ ≤ κ) →
        ‖H (p + R • h₂) - H (p + R • h₁)‖ ≤ C * (ε * ‖h₂ - h₁‖ + G / s + κ) := by
  obtain ⟨C, L, hC, hL, HC⟩ := oblique_const hl hM hβ hB
  refine ⟨C, L + 1, hC, by linarith, fun a ha b hb hbB ρ u H hu p R hp hR hin ε G κ s hs hs1 hε hG hGb
    h₁ h₂ n1 i1 n2 i2 hκ₁ hκ₂ => ?_⟩
  let E := C * (2 * ‖h₂ - h₁‖ + (8*M + 2*B)/s + 2) + 2
  have hE : 0 < E := by positivity
  refine le_of_forall_pos_le_add fun e he => ?_
  let ϖ := e/E
  have hϖ : 0 < ϖ := by positivity
  let A : Set ℂ := closedBall (0:ℂ) (L+1) ∩ {y | y.im ≤ 0}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right isClosed_lowerHalf
  have hcg : Continuous fun y : ℂ => p + R • y := by fun_prop
  obtain ⟨τ, hτ, hsh⟩ := exists_shift (V := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (H := H) hu.cont (hA.image hcg) (by
    rintro _ ⟨y, hy, rfl⟩; exact hin y hy.1 hy.2) hϖ
  let p' := p - τ * Complex.I
  have hpp (y : ℂ) : p' + R • y = p + R • y - τ * Complex.I := by simp only [p']; ring
  have hsh' : ∀ y ∈ A, p' + R • y ∈ halfInt ρ ∧ ‖H (p' + R • y) - H (p + R • y)‖ ≤ ϖ := fun y hy => by
    rw [hpp]; exact hsh _ ⟨y, hy, rfl⟩
  have hcg' : Continuous fun y : ℂ => p' + R • y := by fun_prop
  obtain ⟨V, hV, hVe⟩ := exists_global ((isOpen_halfInt ρ).preimage hcg') hA
    (fun y hy => (hsh' y hy).1) (f := fun y : ℂ => (R^2)⁻¹ * u (p' + R • y))
    (contDiffOn_const.mul (hu.smooth.comp (scaled_contDiff p' R).contDiffOn fun y hy => hy))
  have hVD : ∀ y ∈ A, D2 V y = H (p' + R • y) := fun y hy => by
    rw [(hVe y hy).fderiv.fderiv_eq, scaled_second hR
      (hu.smooth.contDiffAt ((isOpen_halfInt ρ).mem_nhds (hsh' y hy).1)), hu.eq _ (hsh' y hy).1]
  have hA0 : (0:ℂ) ∈ A := ⟨mem_closedBall_self (by linarith), (le_rfl : (0:ℝ) ≤ 0)⟩
  have hdiff : ∀ y ∈ A, ∀ z ∈ A, ‖(D2 V y - D2 V z) - (H (p + R • y) - H (p + R • z))‖ ≤ 2*ϖ := by
    intro y hy z hz
    rw [hVD y hy, hVD z hz, sub_sub_sub_comm]
    exact hess_sub_two (hsh' y hy).2 (hsh' z hz).2
  have hnd : ∀ y ∈ A, ∀ z ∈ A, ∀ N, ‖H (p + R • y) - H (p + R • z)‖ ≤ N → ‖D2 V y - D2 V z‖ ≤ N + 2*ϖ := by
    intro y hy z hz N hN
    have := hess_le_add (D2 V y - D2 V z) (H (p + R • y) - H (p + R • z))
    linarith [hdiff y hy z hz]
  have hsubL {y : ℂ} (hy : y ∈ closedBall (0:ℂ) L) (hyi : y.im ≤ 0) : y ∈ A :=
    ⟨closedBall_subset_closedBall (by linarith) hy, hyi⟩
  have hsubs {h y : ℂ} (nh : ‖h‖ ≤ 1) (hy : y ∈ closedBall h s) (hyi : y.im ≤ 0) : y ∈ A := by
    refine ⟨?_, hyi⟩
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - h) + h‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hp0 : p + R • (0:ℂ) = p := by rw [smul_zero, add_zero]
  have hh₁ : h₁ ∈ A := hsubs n1 (mem_closedBall_self hs.le) i1
  have hh₂ : h₂ ∈ A := hsubs n2 (mem_closedBall_self hs.le) i2
  have hBϖ : 0 ≤ 2*B*ϖ := by positivity
  have hMϖ : 0 ≤ 8*M*ϖ := by positivity
  have key := HC a ha b hb hbB V hV (ε + 2*ϖ) (G + (8*M + 2*B)*ϖ) (κ + 2*ϖ) s hs hs1
    (fun y hy hyi => hnd y (hsubL hy hyi) 0 hA0 _ (by
      rw [hp0]; exact hε y (hsubL hy hyi).1 hyi))
    (fun y hy hyi => ?_) (fun x hx => ?_) h₁ h₂ n1 i1 n2 i2
    (fun y hy hyi => hnd y (hsubs n1 hy hyi) _ hh₁ _ (hκ₁ y hy hyi))
    (fun y hy hyi => hnd y (hsubs n2 hy hyi) _ hh₂ _ (hκ₂ y hy hyi))
  · have h1 : ‖H (p + R • h₂) - H (p + R • h₁)‖ ≤ ‖D2 V h₂ - D2 V h₁‖ + 2*ϖ := by
      have := hess_le_add (H (p + R • h₂) - H (p + R • h₁)) (D2 V h₂ - D2 V h₁)
      rw [hess_sub_rev (H (p + R • h₂) - H (p + R • h₁))] at this
      linarith [hdiff _ hh₂ _ hh₁]
    refine h1.trans ((add_le_add key le_rfl).trans_eq ?_)
    have h2 : e = E * ϖ := by simp only [ϖ]; field_simp
    rw [h2]; simp only [E]; field_simp; ring
  · have hyA := hsubL hy hyi
    have h1 := opA_abs_le (ha.abs_le hl) ((D2 V y - D2 V 0) - (H (p + R • y) - H (p + R • (0:ℂ))))
    have h2 := hG y hyA.1 hyi
    rw [opA_sub, hp0] at h1
    have h3 := hdiff y hyA 0 hA0
    rw [hp0] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4*M by positivity)
    have h5 := abs_sub_abs_le_abs_sub (opA a (D2 V y - D2 V 0)) (opA a (H (p + R • y) - H p))
    linarith
  · have hxA : (x:ℂ) ∈ A := hsubL (by
      rw [mem_closedBall_zero_iff, Complex.norm_real]; exact hx) (by simp)
    have h2 := hGb x (hx.trans (by linarith))
    have h3 := hdiff x hxA 0 hA0
    rw [hp0] at h3
    have h1 := ((D2 V x - D2 V 0) - (H (p + R • (x:ℂ)) - H p)).le_opNorm₂ 1 b
    have h4 : ‖(D2 V x - D2 V 0) - (H (p + R • (x:ℂ)) - H p)‖ * ‖(1:ℂ)‖ * ‖b‖ ≤ 2*ϖ*1*B := by
      gcongr; simp
    have h5 := abs_sub_abs_le_abs_sub ((D2 V x - D2 V 0) 1 b) ((H (p + R • (x:ℂ)) - H p) 1 b)
    have h6 : ((D2 V x - D2 V 0) - (H (p + R • (x:ℂ)) - H p)) 1 b =
      (D2 V x - D2 V 0) 1 b - (H (p + R • (x:ℂ)) - H p) 1 b := rfl
    rw [Real.norm_eq_abs, h6] at h1
    linarith

/-- The interior estimate for local functions. -/
theorem interior_local {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ (a : Fin 3 → ℝ), Elliptic l M a →
      ∀ (ρ : ℝ) (u : ℂ → ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ), HessTrace ρ u H →
      ∀ (p : ℂ) (R : ℝ), 0 < R → (∀ y ∈ closedBall (0:ℂ) L, p + R • y ∈ halfInt ρ) →
      ∀ ε G κ s : ℝ, 0 < s → s ≤ 1 →
      (∀ y ∈ closedBall (0:ℂ) L, ‖H (p + R • y) - H p‖ ≤ ε) →
      (∀ y ∈ closedBall (0:ℂ) L, |opA a (H (p + R • y) - H p)| ≤ G) →
      ∀ h : ℂ, ‖h‖ ≤ 1 → (∀ y ∈ closedBall (0:ℂ) s, ‖H (p + R • y) - H p‖ ≤ κ) →
        (∀ y ∈ closedBall h s, ‖H (p + R • y) - H (p + R • h)‖ ≤ κ) →
        ‖H (p + R • h) - H p‖ ≤ C * (ε * ‖h‖ + G / s^2 + κ) := by
  obtain ⟨C, L, hC, hL, HC⟩ := interior_const hl hM
  refine ⟨C, L + 1, hC, by linarith, fun a ha ρ u H hu p R hR hin ε G κ s hs hs1 hε hG h nh hκ₁ hκ₂ => ?_⟩
  let A : Set ℂ := closedBall (0:ℂ) (L+1)
  have hcg : Continuous fun y : ℂ => p + R • y := by fun_prop
  obtain ⟨V, hV, hVe⟩ := exists_global ((isOpen_halfInt ρ).preimage hcg) (isCompact_closedBall (0:ℂ) (L+1))
    (fun y hy => hin y hy) (f := fun y : ℂ => (R^2)⁻¹ * u (p + R • y))
    (contDiffOn_const.mul (hu.smooth.comp (scaled_contDiff p R).contDiffOn fun y hy => hy))
  have hVD : ∀ y ∈ A, D2 V y = H (p + R • y) := fun y hy => by
    rw [(hVe y hy).fderiv.fderiv_eq, scaled_second hR
      (hu.smooth.contDiffAt ((isOpen_halfInt ρ).mem_nhds (hin y hy))), hu.eq _ (hin y hy)]
  have hV0 : D2 V 0 = H p := by
    rw [hVD 0 (mem_closedBall_self (by linarith)), smul_zero, add_zero]
  have hsubL {y : ℂ} (hy : y ∈ closedBall (0:ℂ) L) : y ∈ A := closedBall_subset_closedBall (by linarith) hy
  have hsubs {h y : ℂ} (nh : ‖h‖ ≤ 1) (hy : y ∈ closedBall h s) : y ∈ A := by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - h) + h‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hhA : h ∈ A := hsubs nh (mem_closedBall_self hs.le)
  have key := HC a ha V hV ε G κ s hs hs1
    (fun y hy => by rw [hVD y (hsubL hy), hV0]; exact hε y (hsubL hy))
    (fun y hy => by rw [hVD y (hsubL hy), hV0]; exact hG y (hsubL hy)) h nh
    (fun y hy => by rw [hVD y (hsubs (by simp) hy), hV0]; exact hκ₁ y hy)
    (fun y hy => by rw [hVD y (hsubs nh hy), hVD h hhA]; exact hκ₂ y hy)
  rwa [hVD h hhA, hV0] at key

end SteklovLean.Costa.InputFree
