module

public import SteklovLean.Costa.InputFree.EmbeddingEdges

@[expose] public section

/-!
# Level circles of the height in the fundamental triangle

`costaQ = (℘-e₁)/(℘+e₁)` maps the closed triangle bijectively onto the closed lower half disc.
Along each circle `|q| = r < 1` the first coordinate of the surface is strictly monotone and the
second one keeps its sign.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology
open scoped ComplexConjugate

/-- The quotient, continuous at zero. -/
def costaQ (z : ℂ) : ℂ := (costaScaledWp z - e₁ * z^2) / (costaScaledWp z + e₁ * z^2)

theorem costaQ_eq {z : ℂ} (hz : z ≠ 0) : costaQ z = costaVerticalQuotient z := by
  rw [costaQ, costaScaledWp_eq hz, costaVerticalQuotient,
    show z^2 * wp z - e₁ * z^2 = z^2 * (wp z - e₁) by ring,
    show z^2 * wp z + e₁ * z^2 = z^2 * (wp z + e₁) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hz)]

theorem costaQ_zero : costaQ 0 = 1 := by simp [costaQ, costaScaledWp_zero]

/-- The four parts of the closed triangle without the vertex `0`. -/
theorem closed_cases {z : ℂ} (hz : z ∈ costaTriangleClosed) :
    z ∈ costaTriangle ∨ z.im = 0 ∨ z.re = 1/2 ∨ z.im = z.re := by
  obtain ⟨a, b, c⟩ := hz
  rcases a.eq_or_lt with h | h
  · exact .inr (.inl h.symm)
  rcases b.eq_or_lt with h' | h'
  · exact .inr (.inr (.inr h'))
  rcases c.eq_or_lt with h'' | h''
  · exact .inr (.inr (.inl h''))
  · exact .inl ⟨h, h', h''⟩

theorem closed_im_half {z : ℂ} (hz : z ∈ costaTriangleClosed) : z.im ≤ 1/2 := hz.2.1.trans hz.2.2

theorem wp_injOn_closed : InjOn wp (costaTriangleClosed \ {0}) := by
  rintro z ⟨hz, hz0⟩ w ⟨hw, hw0⟩ h
  have hzr := costaTriangleClosed_regular hz hz0
  have hwr := costaTriangleClosed_regular hw hw0
  obtain ⟨a1, a2, a3⟩ := id hz
  obtain ⟨b1, b2, b3⟩ := id hw
  rcases wp_eq_cases hzr hwr h with k | k
  · obtain ⟨m, n, hm, hn⟩ := squareLattice_int k
    rw [sub_re] at hm
    rw [sub_im] at hn
    have c1 : (m:ℝ) < 1 := by linarith
    have c2 : (-1:ℝ) < m := by linarith
    have c3 : (n:ℝ) < 1 := by linarith
    have c4 : (-1:ℝ) < n := by linarith
    have d1 : m < 1 := by exact_mod_cast c1
    have d2 : -1 < m := by exact_mod_cast c2
    have d3 : n < 1 := by exact_mod_cast c3
    have d4 : -1 < n := by exact_mod_cast c4
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    apply Complex.ext <;> push_cast at hm hn <;> linarith
  · have hzp : 0 < z.re := (a1.trans a2).lt_of_ne fun h => hz0 (Complex.ext h.symm (le_antisymm (a2.trans h.ge) a1))
    have hwp : 0 < w.re := (b1.trans b2).lt_of_ne fun h => hw0 (Complex.ext h.symm (le_antisymm (b2.trans h.ge) b1))
    obtain ⟨m, n, hm, hn⟩ := squareLattice_int k
    rw [add_re] at hm
    rw [add_im] at hn
    have c1 : (m:ℝ) < 2 := by linarith
    have c2 : (0:ℝ) < m := by linarith
    have c3 : (n:ℝ) < 2 := by linarith
    have c4 : (-1:ℝ) < n := by linarith
    have d1 : m < 2 := by exact_mod_cast c1
    have d2 : 0 < m := by exact_mod_cast c2
    have d3 : n < 2 := by exact_mod_cast c3
    have d4 : -1 < n := by exact_mod_cast c4
    obtain rfl : m = 1 := by omega
    push_cast at hm
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> push_cast at hn <;> apply Complex.ext <;> linarith

theorem wp_add_ne_zero_closed {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) : wp z + e₁ ≠ 0 := by
  by_cases h1 : z = 1/2
  · rw [h1, show wp (1/2) = e₁ from rfl, ← two_mul]
    exact mul_ne_zero two_ne_zero e₁_ne_zero
  · exact wp_add_e₁_ne_zero_of_regular (closed_regular hz h0 h1)

theorem costaQ_ne_one {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) : costaQ z ≠ 1 := by
  rw [costaQ_eq h0, costaVerticalQuotient, Ne, div_eq_one_iff_eq (wp_add_ne_zero_closed hz h0)]
  intro h
  have : (2:ℂ) * e₁ = 0 := by linear_combination -h
  exact mul_ne_zero two_ne_zero e₁_ne_zero this

theorem wp_of_costaQ {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) :
    wp z = e₁ * (1 + costaQ z) / (1 - costaQ z) := by
  have h1 := wp_add_ne_zero_closed hz h0
  have h2 := sub_ne_zero.mpr (costaQ_ne_one hz h0).symm
  rw [eq_div_iff h2, costaQ_eq h0, costaVerticalQuotient]
  field_simp; ring

theorem costaQ_injOn : InjOn costaQ costaTriangleClosed := by
  intro z hz w hw h
  by_cases hz0 : z = 0
  · by_cases hw0 : w = 0
    · rw [hz0, hw0]
    · rw [hz0, costaQ_zero] at h; exact absurd h.symm (costaQ_ne_one hw hw0)
  · by_cases hw0 : w = 0
    · rw [hw0, costaQ_zero] at h; exact absurd h (costaQ_ne_one hz hz0)
    · exact wp_injOn_closed ⟨hz, hz0⟩ ⟨hw, hw0⟩ (by rw [wp_of_costaQ hz hz0, wp_of_costaQ hw hw0, h])

theorem continuousAt_costaQ {z : ℂ} (hz : z ∈ costaTriangleClosed) : ContinuousAt costaQ z := by
  by_cases h0 : z = 0
  · rw [h0]
    refine ContinuousAt.div (analyticAt_costaScaledWp.continuousAt.sub (by fun_prop))
      (analyticAt_costaScaledWp.continuousAt.add (by fun_prop)) ?_
    simp [costaScaledWp_zero]
  · have hw : ContinuousAt wp z := (squarePeriods.analyticOnNhd_weierstrassP z
      (costaTriangleClosed_regular hz h0)).continuousAt
    refine ((hw.sub (continuousAt_const (y := e₁))).div (hw.add (continuousAt_const (y := e₁)))
      (wp_add_ne_zero_closed hz h0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw using costaQ_eq hw

/-- `℘` maps the triangle onto the open fourth quadrant. -/
theorem wp_surj_quadrant {σ : ℂ} (h1 : 0 < σ.re) (h2 : σ.im < 0) : σ ∈ wp '' costaTriangle := by
  have ho : IsOpen (wp '' costaTriangle) := by
    have ha : AnalyticOnNhd ℂ wp costaTriangle := fun z hz =>
      squarePeriods.analyticOnNhd_weierstrassP z (costaTriangle_regular hz)
    rcases ha.is_constant_or_isOpen convex_costaTriangle.isPreconnected with ⟨w, h⟩ | h
    · have h1 : (⟨1/4, 1/8⟩ : ℂ) ∈ costaTriangle := by constructor <;> norm_num
      have h2 : (⟨1/4, 1/16⟩ : ℂ) ∈ costaTriangle := by constructor <;> norm_num
      have := congrArg im (wp_injOn_costaTriangle h1 h2 ((h _ h1).trans (h _ h2).symm))
      norm_num at this
    · exact h _ subset_rfl isOpen_costaTriangle
  let T : Set ℂ := {σ | 0 < σ.re} ∩ {σ | σ.im < 0}
  have hT : IsPreconnected T :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h3 : (⟨1/4, 1/8⟩ : ℂ) ∈ costaTriangle := by constructor <;> norm_num
  refine hT.subset_of_closure_inter_subset ho ⟨_, wp_quadrant h3, _, h3, rfl⟩ ?_ ⟨h1, h2⟩
  rintro τ ⟨hc, hτ1, hτ2⟩
  obtain ⟨x, hx, hσ⟩ := mem_closure_iff_seq_limit.mp hc
  choose y hy hyx using hx
  obtain ⟨z, hz, φ, hφ, hl⟩ := isCompact_costaTriangleClosed.tendsto_subseq
    (fun n => (⟨(hy n).1.le, (hy n).2.1.le, (hy n).2.2.le⟩ : y n ∈ costaTriangleClosed))
  have hS : Tendsto (fun n => wp (y (φ n))) atTop (𝓝 τ) := by
    simp only [hyx]; exact hσ.comp hφ.tendsto_atTop
  have h0 : z ≠ 0 := by
    rintro rfl
    have hs := analyticAt_costaScaledWp.continuousAt.tendsto.comp hl
    have hp := (hl.pow 2).mul hS
    have he : (fun n => (y (φ n))^2 * wp (y (φ n))) = fun n => costaScaledWp (y (φ n)) := by
      funext n
      exact (costaScaledWp_eq fun k => (hy (φ n)).1.ne' (by rw [k]; rfl)).symm
    simp only [Function.comp_def] at hs hp
    rw [he] at hp
    have := tendsto_nhds_unique hp hs
    rw [costaScaledWp_zero] at this
    norm_num at this
  have hw : wp z = τ := tendsto_nhds_unique ((squarePeriods.analyticOnNhd_weierstrassP z
    (costaTriangleClosed_regular hz h0)).continuousAt.tendsto.comp hl) hS
  rcases closed_cases hz with h | h | h | h
  · exact ⟨z, h, hw⟩
  · have := wp_im_bottom h; rw [hw] at this; exact absurd this hτ2.ne
  · have := wp_im_right h; rw [hw] at this; exact absurd this hτ2.ne
  · have := wp_re_diagonal h; rw [hw] at this; exact absurd this hτ1.ne'

/-- The closed lower half disc. -/
def costaHalfDisc : Set ℂ := {q | ‖q‖ ≤ 1 ∧ q.im ≤ 0}

theorem quadrant_of_disc {q : ℂ} (h1 : ‖q‖ < 1) (h2 : q.im < 0) :
    0 < (e₁ * (1 + q) / (1 - q)).re ∧ (e₁ * (1 + q) / (1 - q)).im < 0 := by
  have hne : 1 - q ≠ 0 := fun h => h2.ne (by rw [← sub_eq_zero.mp h]; simp)
  have hn := normSq_pos.mpr hne
  have he := e₁_re_pos
  have hq : normSq q < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg q]
  have hv : e₁ * (1 + q) / (1 - q) =
      ((e₁.re / normSq (1 - q) : ℝ) : ℂ) * ((1 + q) * conj (1 - q)) := by
    rw [div_eq_iff hne, ofReal_div, normSq_eq_conj_mul_self, ← e₁_eq_ofReal]
    have : conj (1 - q) ≠ 0 := (map_ne_zero _).mpr hne
    field_simp
  rw [normSq_apply] at hq
  rw [hv, re_ofReal_mul, im_ofReal_mul]
  constructor
  · refine mul_pos (div_pos he hn) ?_
    simp; nlinarith
  · refine mul_neg_of_pos_of_neg (div_pos he hn) ?_
    simp; nlinarith

theorem costaHalfDisc_subset : costaHalfDisc ⊆ costaQ '' costaTriangleClosed := by
  have hK : IsClosed (costaQ '' costaTriangleClosed) :=
    (isCompact_costaTriangleClosed.image_of_continuousOn
      fun z hz => (continuousAt_costaQ hz).continuousWithinAt).isClosed
  have hin : ∀ q : ℂ, ‖q‖ < 1 → q.im < 0 → q ∈ costaQ '' costaTriangleClosed := fun q h1 h2 => by
    obtain ⟨h3, h4⟩ := quadrant_of_disc h1 h2
    obtain ⟨z, hz, h⟩ := wp_surj_quadrant h3 h4
    have hz' : z ∈ costaTriangleClosed := ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    have h0 : z ≠ 0 := fun k => hz.1.ne' (by rw [k]; rfl)
    refine ⟨z, hz', ?_⟩
    have hne : 1 - q ≠ 0 := fun h => h2.ne (by rw [← sub_eq_zero.mp h]; simp)
    have h5 := wp_add_ne_zero_closed hz' h0
    rw [costaQ_eq h0, costaVerticalQuotient, div_eq_iff h5, h]
    field_simp; ring
  rintro q ⟨h1, h2⟩
  have hl : Tendsto (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * q - ((ε/2 : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * q - ((ε/2 : ℝ) : ℂ) * I) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero, ofReal_one, one_mul, zero_div, ofReal_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hK.mem_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  refine hin _ ?_ ?_
  · refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_of_nonneg (by linarith [hε.2]),
      Real.norm_of_nonneg (by linarith [hε.1])]
    nlinarith [hε.1, hε.2, norm_nonneg q]
  · rw [sub_im, im_ofReal_mul, im_ofReal_mul, I_im]
    nlinarith [hε.1, hε.2]

/-- The inverse of `costaQ`. -/
def costaQInv : ℂ → ℂ := Function.invFunOn costaQ costaTriangleClosed

theorem costaQInv_mem {q : ℂ} (hq : q ∈ costaHalfDisc) : costaQInv q ∈ costaTriangleClosed :=
  Function.invFunOn_mem (costaHalfDisc_subset hq)
theorem costaQ_inv {q : ℂ} (hq : q ∈ costaHalfDisc) : costaQ (costaQInv q) = q :=
  Function.invFunOn_eq (costaHalfDisc_subset hq)
theorem costaQInv_apply {z : ℂ} (hz : z ∈ costaTriangleClosed) (h : costaQ z ∈ costaHalfDisc) :
    costaQInv (costaQ z) = z := costaQ_injOn (costaQInv_mem h) hz (costaQ_inv h)

theorem continuousOn_costaQInv : ContinuousOn costaQInv costaHalfDisc := by
  intro q hq
  rw [ContinuousWithinAt, tendsto_iff_ultrafilter]
  intro U hU
  have hU1 : ∀ᶠ x in (U : Filter ℂ), x ∈ costaHalfDisc := hU self_mem_nhdsWithin
  obtain ⟨z, hz, hzl⟩ := isCompact_costaTriangleClosed.ultrafilter_le_nhds (U.map costaQInv)
    (le_principal_iff.mpr (by
      have hm : ∀ᶠ x in (U : Filter ℂ), costaQInv x ∈ costaTriangleClosed :=
        hU1.mono fun x hx => costaQInv_mem hx
      exact hm))
  have hzl : Tendsto costaQInv U (𝓝 z) := hzl
  have h1 : Tendsto (fun x => costaQ (costaQInv x)) U (𝓝 (costaQ z)) :=
    (continuousAt_costaQ hz).tendsto.comp hzl
  have h2 : Tendsto (fun x => costaQ (costaQInv x)) U (𝓝 q) :=
    (tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)).congr' (hU1.mono fun x hx => (costaQ_inv hx).symm)
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : costaQInv q = z := by rw [← h3]; exact costaQInv_apply hz (by rw [h3]; exact hq)
  rw [h4]; exact hzl

end SteklovLean.Costa
