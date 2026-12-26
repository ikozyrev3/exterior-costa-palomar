module

public import SteklovLean.Costa.RescaledMovingHoleBounds

@[expose] public section

/-! Every sufficiently small physical-hole level meets every radial ray of the
saddle blow-up. The scale of the intersection is controlled by the actual
first-order Costa immersion asymptotics. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open Set Metric Filter
open scoped Topology

/-- For every fixed tolerance, each sufficiently small physical Costa boundary
meets every ray from the saddle. The intersection has rescaled radius within
the corresponding first-order bounds. Both the level set and the torus
projection are the actual Costa ones. -/
theorem costaPhysicalHoleBoundary_meets_every_saddle_ray
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (δ : ℝ)
    (hδ : 0 < δ) (hδlt : δ < 1) :
    ∃ ε₀ R : ℝ, 0 < ε₀ ∧ 0 < R ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ t : ℝ, 0 < t ∧
          1 / (1 + δ) ≤ Real.pi * t / ε ∧
          Real.pi * t / ε ≤ 1 / (1 - δ) ∧
          ∃ q : CostaParameterTorus,
            q ∈ frontier (costaPhysicalHoleDomain ε) ∧
              q = costaTorusProjection (omega + t • y) := by
  obtain ⟨R, hR, hscale⟩ := costaEuclideanPositionScale_exists_radius
  obtain ⟨r, hr, hrelative⟩ := Metric.eventually_nhds_iff.mp
    (costaEuclideanPositionScale_eventually_relative δ hδ)
  let T : ℝ := R / 2
  let ε₀ : ℝ := min (costaPhysicalHoleFrontierRadius hHM)
    (min (Real.pi * R / 4) (Real.pi * r / 2))
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hTR : T < R := by dsimp [T]; linarith
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (costaPhysicalHoleFrontierRadius_pos hHM)
      (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, R, hε₀, hR, ?_⟩
  intro ε hε hε₀' y hy
  have hεfront : ε < costaPhysicalHoleFrontierRadius hHM :=
    lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεT : ε < Real.pi * R / 4 :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεr : ε < Real.pi * r / 2 :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _) (min_le_right _ _))
  let γ : ℝ → ℂ := fun s => omega + s • y
  have hγcont : Continuous γ := by fun_prop
  have hγdist (s : ℝ) (hs : 0 ≤ s) : ‖γ s - omega‖ = s := by
    calc
      ‖γ s - omega‖ = ‖s • y‖ := by simp [γ]
      _ = |s| * ‖y‖ := norm_smul _ _
      _ = s := by rw [abs_of_nonneg hs, hy]; ring
  have hγmem (s : ℝ) (hs : s ∈ Icc 0 T) : γ s ∈ ball omega R := by
    rw [Metric.mem_ball, dist_eq_norm, hγdist s hs.1]
    exact lt_of_le_of_lt hs.2 hTR
  have hcoverContinuous : ContinuousOn costaEuclideanCover (ball omega R) := by
    intro z hz
    exact (contDiffAt_costaEuclideanCover (hscale z hz).1).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun s => ‖costaEuclideanCover (γ s)‖
  have hg : ContinuousOn g (Icc 0 T) := by
    dsimp [g]
    exact continuous_norm.continuousOn.comp'
      (hcoverContinuous.comp' hγcont.continuousOn hγmem)
      (fun _ _ => Set.mem_univ _)
  have hgzero : g 0 = 0 := by simp [g, γ, costaEuclideanCover_omega]
  have hgT : ε < g T := by
    have hlow := (hscale (γ T) (hγmem T ⟨le_of_lt hTpos, le_rfl⟩)).2.1
    have hlow' : (Real.pi / 2) * T ≤ g T := by
      simpa [g, hγdist T (le_of_lt hTpos)] using hlow
    have hTvalue : Real.pi * R / 4 ≤ g T := by
      dsimp [T] at hlow'
      nlinarith
    exact lt_of_lt_of_le hεT hTvalue
  have hTnonneg : 0 ≤ T := le_of_lt hTpos
  have hbetween : ε ∈ Icc (g 0) (g T) := by
    rw [mem_Icc, hgzero]
    exact ⟨hε.le, hgT.le⟩
  obtain ⟨t, ht, hroot⟩ := intermediate_value_Icc hTnonneg hg hbetween
  have htlo := ht.1
  have hrootCover : ‖costaEuclideanCover (γ t)‖ = ε := by
    simpa [g] using hroot
  have hrad : ‖γ t - omega‖ = t := hγdist t htlo
  have hcoarse : (Real.pi / 2) * t ≤ ε := by
    calc
      (Real.pi / 2) * t = (Real.pi / 2) * ‖γ t - omega‖ := by rw [hrad]
      _ ≤ ‖costaEuclideanCover (γ t)‖ := (hscale (γ t) (hγmem t ht)).2.1
      _ = ε := hrootCover
  have htle : t ≤ 2 * ε / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith [hcoarse]
  have ht_small : t < r := by
    apply lt_of_le_of_lt htle
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [hεr]
  have hzrel : γ t ∈ ball omega r := by
    rw [Metric.mem_ball, dist_eq_norm, hrad]
    exact ht_small
  have hrel := hrelative (by simpa [Metric.mem_ball, dist_eq_norm] using hzrel)
  have hrelScaled :
      (1 - δ) * Real.pi * t ≤ ε ∧ ε ≤ (1 + δ) * Real.pi * t := by
    simpa [hrad, hrootCover] using hrel
  have hplus : 0 < 1 + δ := by linarith
  have hminus : 0 < 1 - δ := sub_pos.mpr hδlt
  have hratioLo : 1 / (1 + δ) ≤ Real.pi * t / ε := by
    apply (le_div_iff₀ hε).2
    have hraw : ε / (1 + δ) ≤ Real.pi * t := by
      apply (div_le_iff₀ hplus).2
      nlinarith [hrelScaled.2]
    calc
      (1 / (1 + δ)) * ε = ε / (1 + δ) := by field_simp
      _ ≤ Real.pi * t := hraw
  have hratioHi : Real.pi * t / ε ≤ 1 / (1 - δ) := by
    apply (div_le_iff₀ hε).2
    have hraw : Real.pi * t ≤ ε / (1 - δ) := by
      apply (le_div_iff₀ hminus).2
      nlinarith [hrelScaled.1]
    calc
      Real.pi * t ≤ ε / (1 - δ) := hraw
      _ = (1 / (1 - δ)) * ε := by field_simp
  have htnz : t ≠ 0 := by
    intro ht0
    subst t
    simp [g, γ, costaEuclideanCover_omega] at hroot
    linarith
  have htpos : 0 < t := lt_of_le_of_ne htlo (Ne.symm htnz)
  have hzreg : γ t ∈ costaRegularParameters := (hscale (γ t) (hγmem t ht)).1
  have htorusreg : costaTorusProjection (γ t) ∈ costaRegularTorusDomain :=
    (mem_costaRegularTorusDomain (γ t)).mpr hzreg
  have hpos : costaTorusPositionNorm (costaTorusProjection (γ t)) = ε := by
    rw [costaTorusPositionNorm_coe hzreg, hrootCover]
  have hfront : costaTorusProjection (γ t) ∈
      frontier (costaPhysicalHoleDomain ε) := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront]
    exact ⟨htorusreg, hpos⟩
  exact ⟨t, htpos, hratioLo, hratioHi,
    ⟨costaTorusProjection (γ t), hfront, rfl⟩⟩


/-- After selecting a point on the true physical boundary along each saddle
ray, the rest of that ray up to any fixed rescaled radius `a > 1` lies in the
actual moving-hole interior. This uses strict radial monotonicity of the
computed Costa position and the exact local equality of the article scale
with that position. -/
theorem costaPhysicalHoleInteriorLift_radial_segment_after_boundary
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a : ℝ) (ha : 1 < a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ t : ℝ, 0 < t ∧ t < a * ε / Real.pi ∧
        |Real.pi * t / ε - 1| < a - 1 ∧
        ∃ q : CostaParameterTorus,
          q ∈ frontier (costaPhysicalHoleDomain ε) ∧
            q = costaTorusProjection (omega + t • y) ∧
        ∀ s : ℝ, t < s → s ≤ a * ε / Real.pi →
          omega + s • y ∈ costaPhysicalHoleInteriorLift ε := by
  let δ : ℝ := (a - 1) / (2 * a)
  have ha0 : 0 < a := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity : 0 < 2 * a)]
    nlinarith [ha]
  have hratio : 1 / (1 - δ) < a := by
    have hden : 0 < 1 - δ := sub_pos.mpr hδlt
    rw [div_lt_iff₀ hden]
    dsimp [δ]
    have ha' : a ≠ 0 := ne_of_gt ha0
    field_simp [ha']
    nlinarith [ha]
  obtain ⟨εray, Rray, hεraypos, hRraypos, hray⟩ :=
    costaPhysicalHoleBoundary_meets_every_saddle_ray
    hHM δ hδ hδlt
  obtain ⟨Rscale, hRscale, hposition⟩ := costaEuclideanPositionScale_exists_radius
  let Rrad := costaEuclideanPositionSqRadialRadius
  have hRrad : 0 < Rrad := costaEuclideanPositionSqRadialRadius_pos
  let ε₀ := min εray (min (costaArticleScaleRadius hHM)
    (min (Real.pi * Rscale / (2 * a))
      (min (Real.pi * Rrad / (2 * a)) (2 * costaArticleScaleRadius hHM / a))))
  have harticle : 0 < costaArticleScaleRadius hHM := costaArticleScaleRadius_pos hHM
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, Rrad]
    exact lt_min hεraypos
      (lt_min (costaArticleScaleRadius_pos hHM)
        (lt_min (by positivity)
          (lt_min (by positivity)
            (div_pos (mul_pos (by norm_num) harticle) ha0))))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀' y hy
  have hεray : ε < εray := lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεarticle : ε < costaArticleScaleRadius hHM :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεscale : ε < Real.pi * Rscale / (2 * a) :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεrad : ε < Real.pi * Rrad / (2 * a) :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hεsmall : ε < 2 * costaArticleScaleRadius hHM / a :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))))
  have houterScale : a * ε / Real.pi < Rscale := by
    apply (div_lt_iff₀ Real.pi_pos).2
    have hm := mul_lt_mul_of_pos_left hεscale (by positivity : 0 < 2 * a)
    have heq : (2 * a) * (Real.pi * Rscale / (2 * a)) = Real.pi * Rscale := by
      field_simp
    nlinarith [hm, heq]
  have houterRad : a * ε / Real.pi < Rrad := by
    apply (div_lt_iff₀ Real.pi_pos).2
    have hm := mul_lt_mul_of_pos_left hεrad (by positivity : 0 < 2 * a)
    have heq : (2 * a) * (Real.pi * Rrad / (2 * a)) = Real.pi * Rrad := by
      field_simp
    nlinarith [hm, heq]
  obtain ⟨t, ht, hlo, hhi, ⟨q, hqfront, hqeq⟩⟩ := hray ε hε hεray y hy
  have htouter : t < a * ε / Real.pi := by
    have hratio' := (lt_of_le_of_lt hhi hratio)
    apply (lt_div_iff₀ Real.pi_pos).2
    have hm := (div_lt_iff₀ hε).mp hratio'
    nlinarith [hm]
  have hδltHalf : δ < 1 / 2 := by
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * a)]
    nlinarith [ha]
  have hreciprocalLower : 1 - δ ≤ 1 / (1 + δ) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 + δ)).2
    nlinarith [sq_nonneg δ]
  have hreciprocalUpper : 1 / (1 - δ) ≤ 1 + 2 * δ := by
    apply (div_le_iff₀ (sub_pos.mpr hδlt)).2
    have hfactor : 0 ≤ δ * (1 - 2 * δ) :=
      mul_nonneg hδ.le (sub_nonneg.mpr (by linarith))
    nlinarith [hfactor]
  have hratioLower : 1 - δ ≤ Real.pi * t / ε :=
    le_trans hreciprocalLower hlo
  have hratioUpper : Real.pi * t / ε ≤ 1 + 2 * δ :=
    le_trans hhi hreciprocalUpper
  have habs : |Real.pi * t / ε - 1| ≤ 2 * δ := by
    rw [abs_le]
    constructor <;> linarith [hratioLower, hratioUpper]
  have h2δlt : 2 * δ < a - 1 := by
    calc
      2 * δ = (a - 1) / a := by
        dsimp [δ]
        field_simp [ne_of_gt ha0]
      _ < a - 1 := div_lt_self (sub_pos.mpr ha) ha
  have hclose : |Real.pi * t / ε - 1| < a - 1 := lt_of_le_of_lt habs h2δlt
  let γ : ℝ → ℂ := fun r => omega + r • y
  have hγdist (r : ℝ) (hr : 0 ≤ r) : ‖γ r - omega‖ = r := by
    calc
      ‖γ r - omega‖ = ‖r • y‖ := by simp [γ]
      _ = |r| * ‖y‖ := norm_smul _ _
      _ = r := by rw [abs_of_nonneg hr, hy]; ring
  have hrootRegular : γ t ∈ costaRegularParameters := by
    have hsphere := costaPhysicalHoleDomain_frontier_subset_sphere hHM ε hεarticle hqfront
    have hproj : costaTorusProjection (γ t) ∈ costaRegularTorusDomain := by
      rw [← hqeq]
      exact hsphere.1
    exact (mem_costaRegularTorusDomain (γ t)).mp hproj
  have hrootPosition : ‖costaEuclideanCover (γ t)‖ = ε := by
    have hsphere := costaPhysicalHoleDomain_frontier_subset_sphere hHM ε hεarticle hqfront
    have hp := hsphere.2
    rw [hqeq, costaTorusPositionNorm_coe hrootRegular] at hp
    exact hp
  have hmono : StrictMonoOn
      (fun r : ℝ => ‖costaEuclideanCover (γ r)‖ ^ 2) (Ioo 0 Rrad) := by
    simpa only [γ] using costaEuclideanPositionSq_radial_strictMonoOn y hy
  refine ⟨t, ht, htouter, hclose, q, hqfront, hqeq, ?_⟩
  intro s hts hsouter
  have hspos : 0 < s := lt_trans ht hts
  have hsRad : s ∈ Ioo 0 Rrad := ⟨hspos, lt_of_le_of_lt hsouter houterRad⟩
  have htRad : t ∈ Ioo 0 Rrad := ⟨ht, lt_trans htouter houterRad⟩
  have hsq : ε ^ 2 < ‖costaEuclideanCover (γ s)‖ ^ 2 := by
    simpa [hrootPosition] using hmono htRad hsRad hts
  have hpositionLower : ε < ‖costaEuclideanCover (γ s)‖ := by
    by_contra hn
    have hle : ‖costaEuclideanCover (γ s)‖ ≤ ε := le_of_not_gt hn
    have hmul := mul_le_mul hle hle (norm_nonneg _) hε.le
    nlinarith [hsq]
  have hzball : γ s ∈ ball omega Rscale := by
    rw [Metric.mem_ball, dist_eq_norm, hγdist s hspos.le]
    exact lt_of_le_of_lt hsouter houterScale
  have hzdata := hposition (γ s) hzball
  have hpositionUpperStrict : ‖costaEuclideanCover (γ s)‖ < 6 * costaArticleScaleRadius hHM := by
    have hupper := hzdata.2.2
    rw [hγdist s hspos.le] at hupper
    have hsmul := mul_le_mul_of_nonneg_left hsouter (by positivity : 0 ≤ (3 * Real.pi / 2))
    have hεmul := mul_lt_mul_of_pos_left hεsmall (by positivity : 0 < 3 * a / 2)
    have hupper' : (3 * Real.pi / 2) * (a * ε / Real.pi) < 3 * costaArticleScaleRadius hHM := by
      field_simp at hεmul ⊢
      nlinarith
    calc
      ‖costaEuclideanCover (γ s)‖ ≤ (3 * Real.pi / 2) * s := hupper
      _ ≤ (3 * Real.pi / 2) * (a * ε / Real.pi) := hsmul
      _ < 3 * costaArticleScaleRadius hHM := hupper'
      _ ≤ 6 * costaArticleScaleRadius hHM := by nlinarith [harticle]
  have hpositionUpper : ‖costaEuclideanCover (γ s)‖ ≤ 6 * costaArticleScaleRadius hHM :=
    hpositionUpperStrict.le
  let qreg : costaRegularTorusOpen := ⟨costaTorusProjection (γ s),
    (mem_costaRegularTorusDomain (γ s)).mpr hzdata.1⟩
  have hmap : costaEuclideanTorusMap qreg = costaEuclideanCover (γ s) := by
    dsimp [qreg]
    exact costaEuclideanTorusMap_lift hzdata.1
  have hpositionUpperMap : ‖costaEuclideanTorusMap qreg‖ ≤
      6 * costaArticleScaleRadius hHM := by
    rw [hmap]
    exact hpositionUpper
  have hscaleEq := (costaArticleScaleRadius_physical hHM qreg hpositionUpperMap).2
  have hinvariant : ε < costaInvariantTorusSaddleScale qreg.val := by
    rw [hscaleEq, hmap]
    exact hpositionLower
  have hopen : IsOpen {q : CostaParameterTorus | ε < costaInvariantTorusSaddleScale q} :=
    isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
  have hsubset : {q : CostaParameterTorus | ε < costaInvariantTorusSaddleScale q} ⊆
      costaPhysicalHoleDomain ε := by
    intro q' hq'
    change ε < costaInvariantTorusSaddleScale q' at hq'
    exact le_of_lt hq'
  have hinside : costaTorusProjection (γ s) ∈ interior (costaPhysicalHoleDomain ε) :=
    hopen.subset_interior_iff.mpr hsubset hinvariant
  change γ s ∈ costaPhysicalHoleInteriorLift ε
  exact hinside

/-- Any interior point of a sufficiently small moving hole lies beyond the
true boundary crossing on its outgoing saddle ray. Thus the entire remaining
segment to a fixed outer radius stays in the physical interior, without
assuming that the domain is star-shaped: the proof uses the actual strict
radial monotonicity of the Costa position norm. -/
theorem costaPhysicalHoleInteriorLift_radial_segment_from_interior
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a : ℝ) (ha : 1 < a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ y : ℂ, ‖y‖ = 1 → ∀ t : ℝ, 0 < t → t < a * ε / Real.pi →
        omega + t • y ∈ costaPhysicalHoleInteriorLift ε →
        ∀ s : ℝ, t < s → s ≤ a * ε / Real.pi →
          omega + s • y ∈ costaPhysicalHoleInteriorLift ε := by
  obtain ⟨εray, hεray, hrays⟩ :=
    costaPhysicalHoleInteriorLift_radial_segment_after_boundary hHM a ha
  obtain ⟨Rscale, hRscale, hposition⟩ := costaEuclideanPositionScale_exists_radius
  let Rrad := costaEuclideanPositionSqRadialRadius
  have hRrad : 0 < Rrad := costaEuclideanPositionSqRadialRadius_pos
  have ha0 : 0 < a := by linarith [ha]
  let ρ := costaArticleScaleRadius hHM
  let ε₀ := min εray (min ρ
    (min (Real.pi * Rrad / (2 * a)) (Real.pi * Rscale / (2 * a))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, ρ, Rrad]
    exact lt_min hεray (lt_min (costaArticleScaleRadius_pos hHM)
      (lt_min (by positivity) (by positivity)))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀' y hy t ht htouter hstart s hts hsouter
  have hεray' : ε < εray := lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hεarticle : ε < ρ :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεrad : ε < Real.pi * Rrad / (2 * a) :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεscale : ε < Real.pi * Rscale / (2 * a) :=
    lt_of_lt_of_le hε₀' (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have houterRad : a * ε / Real.pi < Rrad := by
    apply (div_lt_iff₀ Real.pi_pos).2
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mp hεrad
    nlinarith
  have houterScale : a * ε / Real.pi < Rscale := by
    apply (div_lt_iff₀ Real.pi_pos).2
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mp hεscale
    nlinarith
  obtain ⟨t₀, ht₀, ht₀outer, _, q, hfront, hqeq, hsegment⟩ :=
    hrays ε hε hεray' y hy
  let γ : ℝ → ℂ := fun r => omega + r • y
  have hγdist (r : ℝ) (hr : 0 ≤ r) : ‖γ r - omega‖ = r := by
    calc
      ‖γ r - omega‖ = ‖r • y‖ := by simp [γ]
      _ = |r| * ‖y‖ := norm_smul _ _
      _ = r := by rw [abs_of_nonneg hr, hy]; ring
  have htRad : t ∈ Ioo 0 Rrad := ⟨ht, lt_trans htouter houterRad⟩
  have ht₀Rad : t₀ ∈ Ioo 0 Rrad :=
    ⟨ht₀, lt_trans ht₀outer houterRad⟩
  have htScale : t ∈ Ioo 0 Rscale := ⟨ht, lt_trans htouter houterScale⟩
  have hγball : γ t ∈ ball omega Rscale := by
    rw [Metric.mem_ball, dist_eq_norm, hγdist t ht.le]
    exact htScale.2
  have hregular := (hposition (γ t) hγball).1
  have hstartDomain : costaTorusProjection (γ t) ∈
      interior (costaPhysicalHoleDomain ε) := by
    change costaTorusProjection (omega + t • y) ∈
      interior (costaPhysicalHoleDomain ε) at hstart
    simpa [γ] using hstart
  have hdomain : costaTorusProjection (γ t) ∈ costaPhysicalHoleDomain ε :=
    interior_subset hstartDomain
  let qreg : costaRegularTorusOpen :=
    ⟨costaTorusProjection (γ t), (mem_costaRegularTorusDomain (γ t)).mpr hregular⟩
  have hnormMap : ε ≤ ‖costaEuclideanTorusMap qreg‖ :=
    (costaPhysicalHoleDomain_regular_iff hHM ε hεarticle qreg).mp hdomain
  have hnormStart : ε ≤ ‖costaEuclideanCover (γ t)‖ := by
    rw [← costaEuclideanTorusMap_lift hregular]
    exact hnormMap
  have hrootSphere := costaPhysicalHoleDomain_frontier_subset_sphere
    hHM ε hεarticle hfront
  have hrootProjection : costaTorusProjection (γ t₀) ∈ costaRegularTorusDomain := by
    change costaTorusProjection (omega + t₀ • y) ∈ costaRegularTorusDomain
    rw [← hqeq]
    exact hrootSphere.1
  have hrootRegular : γ t₀ ∈ costaRegularParameters := by
    exact (mem_costaRegularTorusDomain (γ t₀)).mp hrootProjection
  have hnormRoot : ‖costaEuclideanCover (γ t₀)‖ = ε := by
    have hp := hrootSphere.2
    rw [hqeq, costaTorusPositionNorm_coe hrootRegular] at hp
    exact hp
  have hmono := costaEuclideanPositionSq_radial_strictMonoOn y hy
  have htAfter : t₀ < t := by
    by_contra hn
    have hle : t ≤ t₀ := le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hsq := hmono htRad ht₀Rad hlt
      change ‖costaEuclideanCover (γ t)‖ ^ 2 <
        ‖costaEuclideanCover (γ t₀)‖ ^ 2 at hsq
      have hnormStartSq : ε ^ 2 ≤ ‖costaEuclideanCover (γ t)‖ ^ 2 := by
        have hm := mul_le_mul hnormStart hnormStart hε.le
          (norm_nonneg (costaEuclideanCover (γ t)))
        nlinarith
      rw [hnormRoot] at hsq
      nlinarith
    · subst t
      have hstartAtRoot : costaTorusProjection (γ t₀) ∈
          interior (costaPhysicalHoleDomain ε) := by
        simpa [γ] using hstartDomain
      rw [← hqeq] at hstartAtRoot
      exact hfront.2 hstartAtRoot
  exact hsegment s (lt_trans htAfter hts) hsouter

/-- Rescaled points in a bounded part of the true moving-hole interior cannot
remain inside the limiting unit disk. The lower radius is quantitative: for
every relative-position tolerance `δ`, it is at least `1 / (1 + δ)` once the
physical hole is small enough. -/
theorem costaPhysicalHoleInteriorLift_rescaled_radius_lower_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (δ : ℝ) (hδ : 0 < δ)
    (B : ℝ) (hB : 0 < B) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ,
      ‖y‖ ≤ B →
      omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε →
      1 / (1 + δ) ≤ ‖y‖ := by
  obtain ⟨R, hR, hscale⟩ := costaEuclideanPositionScale_exists_radius
  obtain ⟨rδ, hrδ, hrelative⟩ := Metric.eventually_nhds_iff.mp
    (costaEuclideanPositionScale_eventually_relative δ hδ)
  let r := min R rδ
  have hr : 0 < r := lt_min hR hrδ
  let ρ := costaArticleScaleRadius hHM
  let ε₀ := min (Real.pi * r / (2 * B)) (ρ / 2)
  have hρ : 0 < ρ := costaArticleScaleRadius_pos hHM
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀, ρ]
    exact lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀' y hyB hyinside
  have hεr : ε < Real.pi * r / (2 * B) :=
    lt_of_lt_of_le hε₀' (min_le_left _ _)
  have hερ : ε < ρ := by
    have hsmall : ε < ρ / 2 := lt_of_lt_of_le hε₀' (min_le_right _ _)
    dsimp [ρ] at hsmall ⊢
    linarith
  let z := omega + (ε / Real.pi) • y
  have hcoef : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have hdist : ‖z - omega‖ = (ε / Real.pi) * ‖y‖ := by
    calc
      ‖z - omega‖ = ‖((ε / Real.pi : ℝ) : ℂ) * y‖ := by simp [z]
      _ = ‖((ε / Real.pi : ℝ) : ℂ)‖ * ‖y‖ := norm_mul _ _
      _ = (ε / Real.pi) * ‖y‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcoef]
  have hdistSmall : ‖z - omega‖ < r := by
    rw [hdist]
    have hmul := mul_le_mul_of_nonneg_left hyB (le_of_lt hcoef)
    have hquot : (ε / Real.pi) * B = ε * B / Real.pi := by ring
    rw [hquot] at hmul
    have hεbound : ε * B / Real.pi < r / 2 := by
      apply (div_lt_iff₀ Real.pi_pos).2
      have := (lt_div_iff₀ (by positivity : 0 < 2 * B)).mp hεr
      nlinarith
    linarith
  have hzR : z ∈ ball omega R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hdistSmall (min_le_left R rδ)
  have hzδ : z ∈ ball omega rδ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hdistSmall (min_le_right R rδ)
  have hzreg := (hscale z hzR).1
  have hprojInterior : costaTorusProjection z ∈
      interior (costaPhysicalHoleDomain ε) := by
    change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε) at hyinside
    exact hyinside
  have hprojDomain : costaTorusProjection z ∈ costaPhysicalHoleDomain ε :=
    interior_subset hprojInterior
  let qreg : costaRegularTorusOpen :=
    ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hzreg⟩
  have hposition : ε ≤ ‖costaEuclideanTorusMap qreg‖ :=
    (costaPhysicalHoleDomain_regular_iff hHM ε hερ qreg).mp hprojDomain
  have hmap : costaEuclideanTorusMap qreg = costaEuclideanCover z :=
    costaEuclideanTorusMap_lift hzreg
  have hupper := (hrelative (y := z) (by simpa [Metric.mem_ball] using hzδ)).2
  have hupper' : ‖costaEuclideanCover z‖ ≤
      (1 + δ) * ε * ‖y‖ := by
    rw [hdist] at hupper
    have hcoef' : (1 + δ) * Real.pi * ((ε / Real.pi) * ‖y‖) =
        (1 + δ) * ε * ‖y‖ := by
      field_simp [Real.pi_ne_zero]
    rw [hcoef'] at hupper
    exact hupper
  have hεupper : ε ≤ (1 + δ) * ε * ‖y‖ := by
    rw [hmap] at hposition
    exact le_trans hposition hupper'
  have hscaled : ε * 1 ≤ ε * ((1 + δ) * ‖y‖) := by
    calc
      ε * 1 = ε := by ring
      _ ≤ (1 + δ) * ε * ‖y‖ := hεupper
      _ = ε * ((1 + δ) * ‖y‖) := by ring
  have hcancel := (mul_le_mul_iff_of_pos_left hε).mp hscaled
  apply (div_le_iff₀ (by linarith : 0 < 1 + δ)).2
  simpa [mul_comm] using hcancel

/-- Along any bounded sequence of actual moving-interior points whose hole
scales tend to zero, the rescaled radii have lower limit at least one. -/
theorem costaPhysicalHoleInteriorLift_rescaled_radius_liminf_ge_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (B : ℝ) (hB : 0 < B)
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (y : ℕ → ℂ)
    (hyBound : ∀ᶠ n in atTop, ‖y n‖ ≤ B)
    (hyinside : ∀ᶠ n in atTop,
      omega + (ε n / Real.pi) • y n ∈ costaPhysicalHoleInteriorLift (ε n)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, 1 - η ≤ ‖y n‖ := by
  intro η hη
  obtain ⟨ε₀, hε₀, hradius⟩ :=
    costaPhysicalHoleInteriorLift_rescaled_radius_lower_bound hHM η hη B hB
  have hεsmall : ∀ᶠ n in atTop, ε n < ε₀ :=
    hε.eventually (Iio_mem_nhds hε₀)
  filter_upwards [hεsmall, hyBound, hyinside] with n hsmall hyB hyin
  have hrescaled := hradius (ε n) (hεpos n) hsmall (y n) hyB hyin
  have hone : 1 - η ≤ 1 / (1 + η) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 + η)).2
    nlinarith [sq_nonneg η]
  exact hone.trans hrescaled

end SteklovLean.Costa
