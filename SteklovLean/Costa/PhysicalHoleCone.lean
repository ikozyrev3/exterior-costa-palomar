module

public import SteklovLean.Costa.PhysicalHoleRadialThreshold

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Topology

def costaConePoint (z : ℂ) (t : ℝ) : CostaParameterTorus :=
  costaTorusProjection (omega + t • z)

lemma costaConePoint_inj {x y : ℂ} (hx : ‖x‖ < 1/4) (hy : ‖y‖ < 1/4)
    (he : costaTorusProjection (omega + x) = costaTorusProjection (omega + y)) : x = y := by
  apply add_left_cancel (a := omega)
  exact costaTorusProjection_injOn_quarter_ball omega
    (by simpa [mem_ball,dist_eq_norm] using hx) (by simpa [mem_ball,dist_eq_norm] using hy) he

/-- A uniform chart containing the entire small closed sublevel. On every ray
the boundary is reached just once, and all smaller radii are in the open hole. -/
theorem costaPhysicalHole_cone (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
    ∃ R : ℝ, 0 < R ∧ R ≤ 1/4 ∧
      (∀ q, costaInvariantTorusSaddleScale q ≤ s →
        ∃ z : ℂ, ‖z‖ < R ∧ costaTorusProjection (omega + z) = q) ∧
      (∀ q, costaInvariantTorusSaddleScale q = s ↔ q ∈ frontier (costaPhysicalHoleDomain s)) ∧
      ∀ y : ℂ, ‖y‖ = 1 → ∃ a ∈ Ioo (0:ℝ) R,
        costaInvariantTorusSaddleScale (costaConePoint y a) = s ∧
        ∀ t ∈ Ioo (0:ℝ) R,
          (costaConePoint y t ∈ costaPhysicalHoleDomain s ↔ a ≤ t) ∧
          (costaInvariantTorusSaddleScale (costaConePoint y t) = s → t = a) := by
  obtain ⟨R,d,hR,hd,hrad,hsmall,hray⟩ := costaPhysicalHole_radialThreshold H
  have hN : costaTorusProjection '' ball omega R ∈ 𝓝 (costaTorusProjection omega) :=
    (isCoveringMap_costaTorusProjection.isOpenMap _ isOpen_ball).mem_nhds
      ⟨omega,mem_ball_self hR,rfl⟩
  obtain ⟨b,hb,_,hsub⟩ := costa_saddle_two_sided_sublevel_identification H hN
  refine ⟨min d (min b (costaPhysicalHoleFrontierRadius H)),
    lt_min hd (lt_min hb (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro s hs he
  obtain ⟨he₁,he₂,he₃⟩ := (show s < d ∧ s < b ∧ s < costaPhysicalHoleFrontierRadius H by
    simpa only [lt_min_iff] using he)
  refine ⟨R,hR,hsmall,?_,?_,?_⟩
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := (hsub q (hq.trans he₂.le)).1
    exact ⟨z-omega,by simpa only [mem_ball,dist_eq_norm] using hz,by rw [add_sub_cancel]⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨_,hr,heq⟩ := hsub q (hq.le.trans he₂.le)
      rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs he₃]
      exact ⟨hr,heq.symm.trans hq⟩
    · intro hq
      exact (frontier_le_subset_eq continuous_const costaInvariantTorusSaddleScale_continuous hq).symm
  · intro y hy
    obtain ⟨a,ha,ha',hval,hdom,hg⟩ := hray s hs he₁ y hy
    refine ⟨a,ha,ha',fun t ht => ⟨hdom t ht,?_⟩⟩
    intro heq
    apply (costaEuclideanPosition_radial_strictMonoOn y hy).injOn
      ⟨ht.1,ht.2.trans_le hrad⟩ ⟨ha.1,ha.2.trans_le hrad⟩
    exact ((hg t ht).symm.trans heq).trans hval.symm

/-- The open hole is swept out by the segments from the saddle to the
frontier. All segments stay in the injectivity ball of the projection. -/
theorem costaPhysicalHole_segments (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
      (∀ q ∈ frontier (costaPhysicalHoleDomain s),
        ∃ z : ℂ, ‖z‖ < 1/4 ∧ costaTorusProjection (omega + z) = q ∧
          ∀ t ∈ Ico (0:ℝ) 1, costaConePoint z t ∉ costaPhysicalHoleDomain s) ∧
      ∀ q ∉ costaPhysicalHoleDomain s, ∃ z : ℂ, ‖z‖ < 1/4 ∧
        costaTorusProjection (omega + z) ∈ frontier (costaPhysicalHoleDomain s) ∧
        ∃ t ∈ Ico (0:ℝ) 1, costaConePoint z t = q := by
  obtain ⟨δ,hδ,h⟩ := costaPhysicalHole_cone H
  refine ⟨δ,hδ,?_⟩
  intro s hs hδs
  obtain ⟨R,hR,hsmall,hlift,hfront,hray⟩ := h s hs hδs
  have hzero : costaTorusProjection omega ∉ costaPhysicalHoleDomain s := by
    change ¬ s ≤ costaInvariantTorusSaddleScale (costaTorusProjection omega)
    rw [costaInvariantTorusSaddleScale_saddle]
    exact hs.not_ge
  have hpolar (z : ℂ) (hz : z ≠ 0) :
      ∃ y : ℂ, ‖y‖ = 1 ∧ ‖z‖ • y = z := by
    exact ⟨‖z‖⁻¹ • z,by simp [hz],smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _⟩
  constructor
  · intro q hq
    have he := (hfront q).mpr hq
    obtain ⟨z,hz,rfl⟩ := hlift q he.le
    have hn : z ≠ 0 := by
      intro h
      rw [h,add_zero,costaInvariantTorusSaddleScale_saddle] at he
      exact hs.ne he
    obtain ⟨y,hy,heq⟩ := hpolar z hn
    obtain ⟨a,ha,_,hr⟩ := hray y hy
    have hza := (hr ‖z‖ ⟨norm_pos_iff.mpr hn,hz⟩).2 (by rwa [costaConePoint,heq])
    refine ⟨z,hz.trans_le hsmall,rfl,?_⟩
    intro t ht
    rcases ht.1.eq_or_lt with ht0 | ht0
    · simpa [costaConePoint,← ht0] using hzero
    have ht' : t * ‖z‖ < ‖z‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ht.2
    have hm := (hr (t * ‖z‖) ⟨mul_pos ht0 (norm_pos_iff.mpr hn),ht'.trans hz⟩).1
    rw [costaConePoint,mul_smul,heq,← hza] at hm
    exact fun h => ht'.not_ge (hm.mp h)
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := hlift q (le_of_not_ge hq)
    by_cases hn : z = 0
    · obtain ⟨a,ha,he,_⟩ := hray 1 (by simp)
      refine ⟨a • (1:ℂ),?_,(hfront _).mp he,0,⟨le_rfl,one_pos⟩,?_⟩
      · simpa [norm_smul,abs_of_pos ha.1] using ha.2.trans_le hsmall
      · simp [costaConePoint,hn]
    obtain ⟨y,hy,heq⟩ := hpolar z hn
    obtain ⟨a,ha,he,hr⟩ := hray y hy
    have hlt : ‖z‖ < a := by
      by_contra! h
      have hm := (hr ‖z‖ ⟨norm_pos_iff.mpr hn,hz⟩).1.mpr h
      exact hq (by rwa [costaConePoint,heq] at hm)
    refine ⟨a • y,?_,(hfront _).mp he,‖z‖ / a,
      ⟨div_nonneg (norm_nonneg _) ha.1.le,(div_lt_one ha.1).mpr hlt⟩,?_⟩
    · simpa [norm_smul,abs_of_pos ha.1,hy] using ha.2.trans_le hsmall
    · rw [costaConePoint,smul_smul,div_mul_cancel₀ _ ha.1.ne',heq]

end SteklovLean.Costa
