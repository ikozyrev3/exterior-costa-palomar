module

public import SteklovLean.Costa.EmbeddingInterfaces
public import SteklovLean.Costa.InputFree.EmbeddingCurve

@[expose] public section

/-!
# The Costa surface is embedded

`costaEmbeddedness` proves the statement `HoffmanMeeks1985CostaEmbeddedness`.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology
open scoped ComplexConjugate

theorem costaQ_mem_disc {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) :
    costaQ z ∈ costaHalfDisc := by
  have h1 := wp_re_nonneg_closed hz h0
  have h2 := wp_im_nonpos_closed hz h0
  have hne := wp_add_ne_zero_closed hz h0
  have hN := normSq_pos.mpr hne
  have he := e₁_re_pos
  have hv : costaQ z = ((1 / normSq (wp z + e₁) : ℝ) : ℂ) * ((wp z - e₁) * conj (wp z + e₁)) := by
    rw [costaQ_eq h0, costaVerticalQuotient, div_eq_iff hne, ofReal_div, normSq_eq_conj_mul_self]
    have : conj (wp z + e₁) ≠ 0 := (map_ne_zero _).mpr hne
    push_cast; field_simp
  constructor
  · rw [costaQ_eq h0, costaVerticalQuotient, norm_div, div_le_one (norm_pos_iff.mpr hne)]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp [e₁_im]; nlinarith
  · rw [hv, im_ofReal_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    simp [e₁_im]; nlinarith

/-- Every point of the open half disc and of its diameter lies on a level circle. -/
theorem exists_level {q : ℂ} (hq : q ∈ costaHalfDisc) :
    ∃ θ ∈ Icc 0 Real.pi, q = levelPoint ‖q‖ θ := by
  have harg : arg (conj q) ∈ Icc 0 Real.pi :=
    ⟨arg_nonneg_iff.mpr (by simpa using hq.2), arg_le_pi _⟩
  refine ⟨arg (conj q), harg, ?_⟩
  have h := norm_mul_exp_arg_mul_I (conj q)
  have h1 := congrArg conj h
  rw [conj_conj, map_mul, conj_ofReal, ← exp_conj, Complex.norm_conj] at h1
  rw [levelPoint]
  conv_lhs => rw [← h1]
  simp

theorem costaX_height {z : ℂ} (h0 : z ≠ 0) : costaX z 2 = costaC * Real.log ‖costaQ z‖ := by
  rw [costaQ_eq h0]; rfl

theorem costaQ_half : costaQ (1/2) = 0 := by
  rw [costaQ_eq (by norm_num), costaVerticalQuotient, show wp (1/2) = e₁ from rfl, sub_self, zero_div]

theorem costaQ_ne_zero {z : ℂ} (hz : z ∈ costaTriangleClosed) (h1 : z ≠ 1/2) : costaQ z ≠ 0 := fun h =>
  h1 (costaQ_injOn hz ⟨by norm_num, by norm_num, by norm_num⟩ (h.trans costaQ_half.symm))

/-- On the unit circle the point is on the diagonal. -/
theorem diagonal_of_norm {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) (h : ‖costaQ z‖ = 1) :
    z.im = z.re := by
  have hne := wp_add_ne_zero_closed hz h0
  rw [costaQ_eq h0, costaVerticalQuotient, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)] at h
  have h1 := congrArg (fun x => x^2) h
  simp only [← normSq_eq_norm_sq, normSq_apply] at h1
  simp [e₁_im] at h1
  have hre : (wp z).re = 0 := by
    have : e₁.re * (wp z).re = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left e₁_re_pos.ne'
  have hom : (wp z).im = 0 → z.im = z.re := fun k => by
    have hw : wp z = wp omega := by rw [wp_omega]; exact Complex.ext hre k
    have hω : omega ∈ costaTriangleClosed \ {0} := by
      rw [omega_eq]
      exact ⟨⟨by norm_num, le_rfl, le_rfl⟩, fun h => by have := congrArg re h; norm_num at this⟩
    rw [wp_injOn_closed ⟨hz, h0⟩ hω hw, omega_eq]
  rcases closed_cases hz with k | k | k | k
  · exact absurd hre (wp_quadrant k).1.ne'
  · exact hom (wp_im_bottom k)
  · exact hom (wp_im_right k)
  · exact k

/-- The signs of the coordinates on the closed triangle. -/
theorem costaX_signs {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) (h1 : z ≠ 1/2) :
    costaX z 0 ≤ 0 ∧ (costaX z 0 = 0 → z.re = 1/2) ∧
    costaX z 1 ≤ 0 ∧ (costaX z 1 = 0 → z.im = 0 ∨ z = omega) ∧
    costaX z 2 ≤ 0 ∧ (costaX z 2 = 0 → z.im = z.re) := by
  have hq := costaQ_mem_disc hz h0
  have hqne := costaQ_ne_zero hz h1
  have hqp := norm_pos_iff.mpr hqne
  have hc := costaC_pos
  have hzp : 0 < z.re := (hz.1.trans hz.2.1).lt_of_ne fun h =>
    h0 (Complex.ext h.symm (le_antisymm (hz.2.1.trans h.ge) hz.1))
  have h3 : costaX z 2 ≤ 0 ∧ (costaX z 2 = 0 → z.im = z.re) := by
    rw [costaX_height h0]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hc.le (Real.log_nonpos hqp.le hq.1), fun h => ?_⟩
    have h4 := (mul_eq_zero.mp h).resolve_left hc.ne'
    refine diagonal_of_norm hz h0 ?_
    rcases Real.log_eq_zero.mp h4 with k | k | k <;> linarith
  rcases hq.1.lt_or_eq with hlt | heq
  · obtain ⟨θ, hθ, he⟩ := exists_level hq
    have hzθ : z = costaQInv (levelPoint ‖costaQ z‖ θ) := by rw [← he, costaQInv_apply hz hq]
    have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
    obtain ⟨y, -, hy⟩ := curve_pi hqp hlt
    have hend : costaX (costaQInv (levelPoint ‖costaQ z‖ Real.pi)) 0 = 0 := by
      rw [hy]; exact costaX_right rfl
    have hm := curve_strictMono hqp hlt
    have a1 : costaX z 0 ≤ 0 ∧ (costaX z 0 = 0 → z.re = 1/2) := by
      rcases hθ.2.eq_or_lt with h | h
      · have hz2 : z = ⟨1/2, y⟩ := by rw [hzθ, h, hy]
        have hzr : z.re = 1/2 := by rw [hz2]
        exact ⟨(costaX_right hzr).le, fun _ => hzr⟩
      · have h5 := hm hθ hπ h
        simp only at h5
        rw [hend, ← hzθ] at h5
        exact ⟨h5.le, fun k => absurd k h5.ne⟩
    have a2 : costaX z 1 ≤ 0 ∧ (costaX z 1 = 0 → z.im = 0 ∨ z = omega) := by
      rcases hθ.1.eq_or_lt with h | h
      · have hi : z.im = 0 := by rw [hzθ, ← h]; exact curve_zero hqp hlt
        exact ⟨(costaX_bottom hi).le, fun _ => .inl hi⟩
      · have h5 := curve_second_neg hqp hlt ⟨h, hθ.2⟩
        rw [← hzθ] at h5
        exact ⟨h5.le, fun k => absurd k h5.ne⟩
    exact ⟨a1.1, a1.2, a2.1, a2.2, h3.1, h3.2⟩
  · have hd := diagonal_of_norm hz h0 heq
    have hz' : z = ⟨z.re, z.re⟩ := Complex.ext rfl hd
    obtain ⟨h4, -⟩ := costaX_diagonal hd
    rcases hz.2.2.eq_or_lt with h | h
    · have hω : z = omega := by rw [hz', h, omega_eq]
      have hx : costaX z = 0 := by rw [hω, costaX_omega]
      exact ⟨by rw [hx]; rfl, fun _ => h, by rw [hx]; rfl, fun _ => .inr hω, h3.1, h3.2⟩
    · have h5 : costaX z 0 < 0 := by rw [hz']; exact costaX_diagonal_neg ⟨hzp, h⟩
      exact ⟨h5.le, fun k => absurd k h5.ne, by rw [h4]; exact h5.le,
        fun k => absurd (h4.symm.trans k) h5.ne, h3.1, h3.2⟩

/-- **Injectivity on the closed triangle.** -/
theorem costaX_injOn_closed {z w : ℂ} (hz : z ∈ costaTriangleClosed) (hz0 : z ≠ 0) (hz1 : z ≠ 1/2)
    (hw : w ∈ costaTriangleClosed) (hw0 : w ≠ 0) (hw1 : w ≠ 1/2) (h : costaX z = costaX w) : z = w := by
  have hq := costaQ_mem_disc hz hz0
  have hq' := costaQ_mem_disc hw hw0
  have hqne := costaQ_ne_zero hz hz1
  have hqne' := costaQ_ne_zero hw hw1
  have hqp := norm_pos_iff.mpr hqne
  have hqp' := norm_pos_iff.mpr hqne'
  have hn : ‖costaQ z‖ = ‖costaQ w‖ := by
    have h2 := congrFun h 2
    rw [costaX_height hz0, costaX_height hw0] at h2
    exact Real.log_injOn_pos hqp hqp' (mul_left_cancel₀ costaC_pos.ne' h2)
  rcases hq.1.lt_or_eq with hlt | heq
  · obtain ⟨θ, hθ, he⟩ := exists_level hq
    obtain ⟨θ', hθ', he'⟩ := exists_level hq'
    rw [← hn] at he'
    have h1 : z = costaQInv (levelPoint ‖costaQ z‖ θ) := by rw [← he, costaQInv_apply hz hq]
    have h2 : w = costaQInv (levelPoint ‖costaQ z‖ θ') := by rw [← he', costaQInv_apply hw hq']
    have h3 : θ = θ' := (curve_strictMono hqp hlt).injOn hθ hθ' (by
      rw [← h1, ← h2]; exact congrFun h 0)
    rw [h1, h2, h3]
  · have hd := diagonal_of_norm hz hz0 heq
    have hd' := diagonal_of_norm hw hw0 (hn ▸ heq)
    have e1 : z = ⟨z.re, z.re⟩ := Complex.ext rfl hd
    have e2 : w = ⟨w.re, w.re⟩ := Complex.ext rfl hd'
    have p1 : 0 < z.re := (hz.1.trans hz.2.1).lt_of_ne fun h =>
      hz0 (Complex.ext h.symm (le_antisymm (hz.2.1.trans h.ge) hz.1))
    have p2 : 0 < w.re := (hw.1.trans hw.2.1).lt_of_ne fun h =>
      hw0 (Complex.ext h.symm (le_antisymm (hw.2.1.trans h.ge) hw.1))
    have h3 : z.re = w.re := costaX_diagonal_mono.injOn ⟨p1, hz.2.2⟩ ⟨p2, hw.2.2⟩ (by
      rw [← e1, ← e2]; exact congrFun h 0)
    rw [e1, e2, h3]

/-- The closed quarter of the square. -/
def costaQuarter : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1/2 ∧ 0 ≤ z.im ∧ z.im ≤ 1/2}

theorem quarter_cases {z : ℂ} (hz : z ∈ costaQuarter) (hr : z ∈ costaRegularParameters) :
    ∃ w ∈ costaTriangleClosed, w ≠ 0 ∧ w ≠ 1/2 ∧ (z = w ∨ z = I * conj w) := by
  have h0 : z ≠ 0 := fun h => hr.1 (by rw [h]; exact squareLattice.zero_mem)
  have h1 : z ≠ 1/2 := fun h => hr.2.1 (by rw [h, sub_self]; exact squareLattice.zero_mem)
  have h2 : z ≠ I/2 := fun h => hr.2.2 (by rw [h, sub_self]; exact squareLattice.zero_mem)
  rcases le_total z.im z.re with h | h
  · exact ⟨z, ⟨hz.2.2.1, h, hz.2.1⟩, h0, h1, .inl rfl⟩
  · have he : z = I * conj (I * conj z) := by apply Complex.ext <;> simp
    refine ⟨I * conj z, ⟨by simpa using hz.1, by simpa using h, by simpa using hz.2.2.2⟩,
      fun k => h0 (by rw [he, k]; simp), fun k => h2 (by rw [he, k]; simp [map_ofNat]; ring), .inr he⟩

theorem quarter_signs {z : ℂ} (hz : z ∈ costaQuarter) (hr : z ∈ costaRegularParameters) :
    costaX z 0 ≤ 0 ∧ costaX z 1 ≤ 0 ∧ (costaX z 0 = 0 → z.re = 0 ∨ z.re = 1/2) ∧
      (costaX z 1 = 0 → z.im = 0 ∨ z.im = 1/2) := by
  obtain ⟨w, hw, h0, h1, h | h⟩ := quarter_cases hz hr
  · rw [h]
    obtain ⟨a, b, c, d, -, -⟩ := costaX_signs hw h0 h1
    exact ⟨a, c, fun k => .inr (b k), fun k => (d k).imp id fun k => by rw [k, omega_eq]⟩
  · obtain ⟨a, b, c, d, -, -⟩ := costaX_signs hw h0 h1
    rw [h, costaX_iota]
    refine ⟨by simpa using c, by simpa using a, fun k => ?_, fun k => ?_⟩
    · have := d (by simpa using k)
      rcases this with k | k
      · left; simpa using k
      · right; rw [k, omega_eq]; simp
    · right; simpa using b (by simpa using k)

theorem quarter_injOn {z w : ℂ} (hz : z ∈ costaQuarter) (hzr : z ∈ costaRegularParameters)
    (hw : w ∈ costaQuarter) (hwr : w ∈ costaRegularParameters) (h : costaX z = costaX w) : z = w := by
  obtain ⟨a, ha, a0, a1, ea⟩ := quarter_cases hz hzr
  obtain ⟨b, hb, b0, b1, eb⟩ := quarter_cases hw hwr
  have sa := (costaX_signs ha a0 a1).2.2.2.2
  have sb := (costaX_signs hb b0 b1).2.2.2.2
  have hdiag {v : ℂ} (hv : v.im = v.re) : I * conj v = v := by apply Complex.ext <;> simp [hv]
  rcases ea with ea | ea <;> rcases eb with eb | eb
  · rw [ea, eb]; rw [ea, eb] at h; exact costaX_injOn_closed ha a0 a1 hb b0 b1 h
  · have h2 := congrFun h 2
    rw [ea, eb, costaX_iota] at h2
    simp at h2
    have za : costaX a 2 = 0 := by linarith [sa.1, sb.1]
    have zb : costaX b 2 = 0 := by linarith [sa.1, sb.1]
    rw [hdiag (sb.2 zb)] at eb
    rw [ea, eb]; rw [ea, eb] at h; exact costaX_injOn_closed ha a0 a1 hb b0 b1 h
  · have h2 := congrFun h 2
    rw [ea, eb, costaX_iota] at h2
    simp at h2
    have za : costaX a 2 = 0 := by linarith [sa.1, sb.1]
    rw [hdiag (sa.2 za)] at ea
    rw [ea, eb]; rw [ea, eb] at h; exact costaX_injOn_closed ha a0 a1 hb b0 b1 h
  · rw [ea, eb, costaX_iota, costaX_iota] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    have : a = b := costaX_injOn_closed ha a0 a1 hb b0 b1 (by
      funext j; fin_cases j
      · exact h1
      · exact h0
      · exact h2)
    rw [ea, eb, this]

/-- Reflection of a point of the square into the quarter. -/
theorem square_cases {z : ℂ} (h1 : |z.re| ≤ 1/2) (h2 : |z.im| ≤ 1/2) (hr : z ∈ costaRegularParameters) :
    ∃ w ∈ costaQuarter, w ∈ costaRegularParameters ∧ w.re = |z.re| ∧ w.im = |z.im| ∧
      costaX z 0 = (if 0 ≤ z.re then 1 else -1) * costaX w 0 ∧
      costaX z 1 = (if 0 ≤ z.im then 1 else -1) * costaX w 1 ∧ costaX z 2 = costaX w 2 := by
  by_cases hx : 0 ≤ z.re <;> by_cases hy : 0 ≤ z.im
  · rw [abs_of_nonneg hx] at h1 ⊢
    rw [abs_of_nonneg hy] at h2 ⊢
    exact ⟨z, ⟨hx, h1, hy, h2⟩, hr, rfl, rfl, by simp [hx], by simp [hy], rfl⟩
  · rw [abs_of_nonneg hx] at h1 ⊢
    rw [abs_of_neg (not_le.mp hy)] at h2 ⊢
    refine ⟨conj z, ⟨by simpa, by simpa using h1, by simp; linarith, by simpa using h2⟩,
      (costaRegularParameters_conj z).mpr hr, by simp, by simp, ?_, ?_, ?_⟩ <;>
      rw [costaX_conj] <;> simp [hx, hy]
  · rw [abs_of_neg (not_le.mp hx)] at h1 ⊢
    rw [abs_of_nonneg hy] at h2 ⊢
    refine ⟨-conj z, ⟨by simp; linarith, by simpa using h1, by simpa, by simpa using h2⟩,
      (costaRegularParameters_neg _).mpr ((costaRegularParameters_conj z).mpr hr), by simp, by simp, ?_, ?_, ?_⟩ <;>
      rw [costaX_neg_conj] <;> simp [hx, hy]
  · rw [abs_of_neg (not_le.mp hx)] at h1 ⊢
    rw [abs_of_neg (not_le.mp hy)] at h2 ⊢
    refine ⟨-z, ⟨by simp; linarith, by simpa using h1, by simp; linarith, by simpa using h2⟩,
      (costaRegularParameters_neg _).mpr hr, by simp, by simp, ?_, ?_, ?_⟩ <;>
      rw [costaX_neg] <;> simp [hx, hy]

/-- Two numbers with the same absolute value at most `1/2`, equal or both `±1/2`, differ by an integer. -/
theorem int_of_abs {x y a b : ℝ} (h : |x| = |y|) (ha : a ≤ 0) (hab : a = b)
    (h0 : a = 0 → |x| = 0 ∨ |x| = 1/2)
    (hs : (if 0 ≤ x then (1:ℝ) else -1) * a = (if 0 ≤ y then (1:ℝ) else -1) * b) :
    ∃ n : ℤ, x - y = n := by
  rcases ha.eq_or_lt with h1 | h1
  · rcases h0 h1 with h2 | h2
    · refine ⟨0, ?_⟩
      rw [abs_eq_zero.mp h2, abs_eq_zero.mp (h.symm.trans h2)]; simp
    · rw [h2] at h
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1/2) |>.mp h2 with k | k <;>
        rcases abs_eq (by norm_num : (0:ℝ) ≤ 1/2) |>.mp h.symm with k' | k' <;> rw [k, k']
      · exact ⟨0, by simp⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by simp⟩
  · refine ⟨0, ?_⟩
    rw [← hab] at hs
    have h3 := mul_right_cancel₀ h1.ne hs
    split_ifs at h3 with k k' k'
    · rw [abs_of_nonneg k, abs_of_nonneg k'] at h; simp [h]
    · norm_num at h3
    · norm_num at h3
    · rw [abs_of_neg (not_le.mp k), abs_of_neg (not_le.mp k')] at h; push_cast; linarith

theorem square_congruent {z w : ℂ} (hz1 : |z.re| ≤ 1/2) (hz2 : |z.im| ≤ 1/2)
    (hzr : z ∈ costaRegularParameters) (hw1 : |w.re| ≤ 1/2) (hw2 : |w.im| ≤ 1/2)
    (hwr : w ∈ costaRegularParameters) (h : costaX z = costaX w) : z - w ∈ squareLattice := by
  obtain ⟨a, ha, har, a1, a2, a3, a4, a5⟩ := square_cases hz1 hz2 hzr
  obtain ⟨b, hb, hbr, b1, b2, b3, b4, b5⟩ := square_cases hw1 hw2 hwr
  have sa := quarter_signs ha har
  have sb := quarter_signs hb hbr
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have habs {s t x y : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hx : x ≤ 0) (hy : y ≤ 0)
      (he : s * x = t * y) : x = y := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
  have hsgn (x : ℝ) : (if 0 ≤ x then (1:ℝ) else -1) = 1 ∨ (if 0 ≤ x then (1:ℝ) else -1) = -1 := by
    split_ifs <;> simp
  rw [a3, b3] at h0
  rw [a4, b4] at h1
  rw [a5, b5] at h2
  have e0 := habs (hsgn _) (hsgn _) sa.1 sb.1 h0
  have e1 := habs (hsgn _) (hsgn _) sa.2.1 sb.2.1 h1
  have hab : a = b := quarter_injOn ha har hb hbr (by
    funext j; fin_cases j
    · exact e0
    · exact e1
    · exact h2)
  obtain ⟨m, hm⟩ := int_of_abs (x := z.re) (y := w.re) (by rw [← a1, ← b1, hab]) sa.1 e0
    (by rw [← a1]; exact sa.2.2.1) h0
  obtain ⟨n, hn⟩ := int_of_abs (x := z.im) (y := w.im) (by rw [← a2, ← b2, hab]) sa.2.1 e1
    (by rw [← a2]; exact sa.2.2.2) h1
  refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
  apply Complex.ext <;> simp [squarePeriods, hm, hn]

theorem exists_square_representative (q : costaRegularTorusOpen) :
    ∃ (z : ℂ) (hz : z ∈ costaRegularParameters), |z.re| ≤ 1/2 ∧ |z.im| ≤ 1/2 ∧
      costaTorusProjection z = q.val ∧ costaEuclideanTorusMap q = costaEuclideanCover z := by
  have hq : costaTorusProjection (Quotient.out q.val) = q.val := Quotient.out_eq q.val
  set y := Quotient.out q.val
  have hl : (((-round y.re : ℤ) : ℂ) + ((-round y.im : ℤ) : ℂ) * I) ∈ squareLattice :=
    PeriodPair.mem_lattice.mpr ⟨-round y.re, -round y.im, by simp [squarePeriods]⟩
  let z := y + (((-round y.re : ℤ) : ℂ) + ((-round y.im : ℤ) : ℂ) * I)
  have hp : costaTorusProjection z = q.val := (costaTorusProjection_add_period y ⟨_, hl⟩).trans hq
  have hz : z ∈ costaRegularParameters := (mem_costaRegularTorusDomain z).mp (by
    change costaTorusProjection z ∈ _
    rw [hp]; exact q.property)
  refine ⟨z, hz, ?_, ?_, hp, ?_⟩
  · simpa [z, sub_eq_add_neg] using abs_sub_round y.re
  · simpa [z, sub_eq_add_neg] using abs_sub_round y.im
  · rw [← costaEuclideanTorusMap_lift hz]
    congr 1
    exact Subtype.ext hp.symm

/-- **The Costa surface is embedded.** -/
theorem costaEmbeddedness : HoffmanMeeks1985CostaEmbeddedness := by
  intro p q h
  obtain ⟨z, hz, z1, z2, zp, ze⟩ := exists_square_representative p
  obtain ⟨w, hw, w1, w2, wp', we⟩ := exists_square_representative q
  rw [ze, we] at h
  have hX : costaX z = costaX w := costaAmbientCoordinates.injective h
  have hl := square_congruent z1 z2 hz w1 w2 hw hX
  apply Subtype.ext
  rw [← zp, ← wp']
  exact QuotientAddGroup.eq_iff_sub_mem.mpr hl

end SteklovLean.Costa
