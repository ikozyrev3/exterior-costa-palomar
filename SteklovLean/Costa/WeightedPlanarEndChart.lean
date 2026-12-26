module

public import SteklovLean.Costa.FlatTorusLocalMetric
public import SteklovLean.Costa.PlanarInversionChart
public import SteklovLean.Costa.WeightedPlanarEndJet

@[expose] public section

noncomputable section
open Filter Metric Set
open scoped Topology NNReal
set_option maxHeartbeats 1200000
namespace SteklovLean.Costa

set_option linter.style.haveILetI false

/-- On a fixed closed disk of the actual compactified planar-end chart, the
article source Hessian has a Holder pullback bound uniform in every sufficiently
small hole parameter.  The disk lies in the physical-hole carrier because the
invariant saddle scale is positive at the planar puncture.  Its article weight
has a fixed positive lower bound, and the quotient metric agrees with the
covering-plane metric on the chosen quarter-ball, which gives uniform coverage
of the source's local quotient radius.  This establishes the weighted source
estimate on the genuine Costa chart; identifying that pullback with the
Hessian of the corrected graph height is a separate chain-rule step. -/
theorem exists_costaPlanarEndWeightedHessian_holderWith
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ c : ℝ) (K : ℝ≥0), 0 < ρ ∧ 0 < ε₀ ∧ 0 < c ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
          LipschitzWith K q ∧
          (∀ x, c ≤ costaPhysicalHoleWeight hHM ε (q x)) ∧
          (∀ x y, x ≠ y →
            dist (q x) (q y) < costaPhysicalHoleWeight hHM ε (q x) / (8 * Real.pi)) ∧
          (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
          (∀ x, (q x).val = costaTorusProjection (costaPlanarInversionChart.symm x)) ∧
          ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
            HolderWith (Real.toNNReal
              (‖u‖ / c ^ (1 + (α : ℝ)) * (K : ℝ) ^ (α : ℝ))) α
              (fun x => scaledLocalHolderToContinuous α
                (costaPhysicalHoleWeight hHM ε)
                (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (q x)) := by
  let σ : ℂ → ℝ := fun z => costaInvariantTorusSaddleScale
    (costaTorusProjection (costaPlanarInversionChart.symm z))
  have hzeroNe : costaTorusProjection (0 : ℂ) ≠ costaTorusProjection omega := by
    intro h
    have hm : (0 : ℂ) - omega ∈ squareLattice :=
      QuotientAddGroup.eq_iff_sub_mem.mp h
    have hneg : -omega ∈ squareLattice := by simpa using hm
    exact omega_not_mem_squareLattice (by simpa using squareLattice.neg_mem hneg)
  let s₀ : ℝ := σ 0
  have hs₀ : 0 < s₀ := by
    dsimp [s₀, σ]
    exact costaInvariantTorusSaddleScale_pos _ (by simpa [costaPlanarInversionChart_symm_zero] using hzeroNe)
  have hqcont : ContinuousAt
      (fun z : ℂ => costaTorusProjection (costaPlanarInversionChart.symm z)) 0 :=
    isCoveringMap_costaTorusProjection.continuous.continuousAt.comp
      contDiffAt_costaPlanarInversionChart_symm.continuousAt
  have hσcont : ContinuousAt σ 0 :=
    costaInvariantTorusSaddleScale_continuous.continuousAt.comp hqcont
  have hσzero : σ 0 = s₀ := rfl
  have hsEv : ∀ᶠ z in 𝓝 (0 : ℂ), s₀ / 2 < σ z := by
    have hhalf : s₀ / 2 < σ 0 := by rw [hσzero]; linarith
    exact hσcont.eventually (Ioi_mem_nhds hhalf)
  have hsymmQuarterEv : ∀ᶠ z in 𝓝 (0 : ℂ),
      costaPlanarInversionChart.symm z ∈ Metric.ball (0 : ℂ) (1 / 4 : ℝ) := by
    simpa [costaPlanarInversionChart_symm_zero] using
      contDiffAt_costaPlanarInversionChart_symm.continuousAt.eventually
        (Metric.ball_mem_nhds (costaPlanarInversionChart.symm 0) (by norm_num))
  have hC1 : ContDiffAt ℝ 1 (costaPlanarInversionChart.symm : ℂ → ℂ) 0 :=
    contDiffAt_costaPlanarInversionChart_symm.of_le (by norm_num)
  obtain ⟨K, S, hS, hLip⟩ := hC1.exists_lipschitzOnWith
  let N : Set ℂ := S ∩ (costaPlanarInversionChart.target ∩
    ({z | s₀ / 2 < σ z} ∩ {z | costaPlanarInversionChart.symm z ∈
      Metric.ball (0 : ℂ) (1 / 4 : ℝ)}))
  have hN : N ∈ 𝓝 (0 : ℂ) := by
    exact inter_mem hS (inter_mem
      (costaPlanarInversionChart.open_target.mem_nhds zero_mem_costaPlanarInversionChart_target)
      (inter_mem hsEv hsymmQuarterEv))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  let ε₀ : ℝ := s₀ / 2
  let c : ℝ := min ε₀ (3 * costaArticleScaleRadius hHM)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min hε₀ (by positivity [costaArticleScaleRadius_pos hHM])
  let ρ : ℝ := min (r / 2) (c / (64 * Real.pi * ((K : ℝ) + 1)))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    apply lt_min
    · linarith
    · positivity
  have hρr : ρ < r := by
    have hρr' : ρ ≤ r / 2 := by dsimp [ρ]; exact min_le_left _ _
    linarith
  have hρscale : ρ ≤ c / (64 * Real.pi * ((K : ℝ) + 1)) := by
    dsimp [ρ]
    exact min_le_right _ _
  have hKratio : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (K : ℝ) + 1)).2
    linarith
  have hlocalSmall : (K : ℝ) * (2 * ρ) < c / (8 * Real.pi) := by
    have hρscale2 : 2 * ρ ≤ 2 * (c / (64 * Real.pi * ((K : ℝ) + 1))) := by
      linarith
    calc
      (K : ℝ) * (2 * ρ) ≤
          (K : ℝ) * (2 * (c / (64 * Real.pi * ((K : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left hρscale2 (by positivity)
      _ = (c / (32 * Real.pi)) * ((K : ℝ) / ((K : ℝ) + 1)) := by
        field_simp
        ring
      _ ≤ c / (32 * Real.pi) :=
        mul_le_of_le_one_right (by positivity) hKratio
      _ < c / (8 * Real.pi) := by
        have hpos : 0 < c / (8 * Real.pi) := div_pos hc (by positivity)
        calc
          c / (32 * Real.pi) = (1 / 4 : ℝ) * (c / (8 * Real.pi)) := by field_simp; ring
          _ < 1 * (c / (8 * Real.pi)) :=
            mul_lt_mul_of_pos_right (by norm_num : (1 / 4 : ℝ) < 1) hpos
          _ = c / (8 * Real.pi) := by ring
  refine ⟨ρ, ε₀, c, K, hρ, hε₀, hc, ?_⟩
  intro ε hε hεsmall
  let D := Metric.closedBall (0 : ℂ) ρ
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) ρ)
  have hxball (x : D) : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    change dist (x : ℂ) 0 < r
    have hx := x.property
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx' : ‖(x : ℂ)‖ ≤ ρ := hx
    simpa [dist_eq_norm] using lt_of_le_of_lt hx' hρr
  have hxN (x : D) : (x : ℂ) ∈ N := hball (hxball x)
  have hxdata (x : D) : (x : ℂ) ∈ S ∧
      (x : ℂ) ∈ costaPlanarInversionChart.target ∧ ε₀ < σ x ∧
        costaPlanarInversionChart.symm x ∈ Metric.ball (0 : ℂ) (1 / 4 : ℝ) := by
    simpa [N, ε₀, and_assoc] using hxN x
  have hdomain (x : D) : costaTorusProjection
      (costaPlanarInversionChart.symm x) ∈ costaPhysicalHoleDomain ε := by
    change ε ≤ σ x
    have hsc := (hxdata x).2.2.1
    exact le_of_lt (hεsmall.trans (by simpa [ε₀] using hsc))
  have hsymmOn : ContinuousOn costaPlanarInversionChart.symm D :=
    costaPlanarInversionChart.continuousOn_symm.mono (by
      intro z hz
      have hzball : z ∈ Metric.ball (0 : ℂ) r := by
        change dist z 0 < r
        have hz' : dist z 0 ≤ ρ := by
          change z ∈ Metric.closedBall (0 : ℂ) ρ at hz
          simpa only [Metric.mem_closedBall] using hz
        exact lt_of_le_of_lt hz' hρr
      exact (((hball hzball).2).1)
    )
  have hsymm : Continuous (fun x : D => costaPlanarInversionChart.symm x) :=
    continuousOn_iff_continuous_domRestrict.mp hsymmOn
  have hbase : Continuous
      (fun x : D => costaTorusProjection (costaPlanarInversionChart.symm x)) :=
    isCoveringMap_costaTorusProjection.continuous.comp hsymm
  let q : C(D, CostaPhysicalHoleCarrier ε) :=
    ⟨fun x => ⟨costaTorusProjection (costaPlanarInversionChart.symm x), hdomain x⟩,
      hbase.subtype_mk (fun x => hdomain x)⟩
  have hqLip : LipschitzWith K q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (costaTorusProjection (costaPlanarInversionChart.symm x))
      (costaTorusProjection (costaPlanarInversionChart.symm y)) ≤
        (K : ℝ) * dist x y
    calc
      dist (costaTorusProjection (costaPlanarInversionChart.symm x))
          (costaTorusProjection (costaPlanarInversionChart.symm y)) =
        dist (costaPlanarInversionChart.symm x) (costaPlanarInversionChart.symm y) :=
          costaTorusProjection_dist_eq_on_quarter_ball 0 (hxdata x).2.2.2 (hxdata y).2.2.2
      _ ≤ (K : ℝ) * dist x y := hLip.dist_le_mul _ (hxdata x).1 _ (hxdata y).1
  have hweight (x : D) : c ≤ costaPhysicalHoleWeight hHM ε (q x) := by
    change c ≤ costaArticleSaddleWeight hHM (q x).val
    have hsx : ε₀ < costaInvariantTorusSaddleScale (q x).val := by
      change ε₀ < σ x
      exact (hxdata x).2.2.1
    have hmin : min ε₀ (3 * costaArticleScaleRadius hHM) ≤
        min (costaInvariantTorusSaddleScale (q x).val) (3 * costaArticleScaleRadius hHM) :=
      min_le_min_right _ hsx.le
    change c ≤ costaScaleProfile (costaArticleScaleRadius hHM)
      (costaArticleScaleRadius_pos hHM) (costaInvariantTorusSaddleScale (q x).val)
    dsimp [c]
    exact hmin.trans (costaScaleProfile_bounds (costaArticleScaleRadius hHM)
      (costaArticleScaleRadius_pos hHM) _
      (costaInvariantTorusSaddleScale_bounds (q x).val).1).1
  have hdiam (x y : D) : dist x y ≤ 2 * ρ := by
    change dist (x : ℂ) (y : ℂ) ≤ 2 * ρ
    calc
      dist (x : ℂ) (y : ℂ) ≤
          dist (x : ℂ) (0 : ℂ) + dist (0 : ℂ) (y : ℂ) :=
        dist_triangle (x : ℂ) (0 : ℂ) (y : ℂ)
      _ ≤ ρ + ρ := by
        rw [dist_comm (0 : ℂ) (y : ℂ)]
        have hxρ : dist (x : ℂ) (0 : ℂ) ≤ ρ := by
          have hxprop : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := by
            exact x.property
          exact Metric.mem_closedBall.mp hxprop
        have hyρ : dist (y : ℂ) (0 : ℂ) ≤ ρ := by
          have hyprop : (y : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := by
            exact y.property
          exact Metric.mem_closedBall.mp hyprop
        exact add_le_add hxρ hyρ
      _ = 2 * ρ := by ring
  have hlocal (x y : D) (_ : x ≠ y) :
      dist (q x) (q y) < costaPhysicalHoleWeight hHM ε (q x) / (8 * Real.pi) := by
    have hdist := hqLip.dist_le_mul x y
    calc
      dist (q x) (q y) ≤ (K : ℝ) * dist x y := hdist
      _ ≤ (K : ℝ) * (2 * ρ) := mul_le_mul_of_nonneg_left (hdiam x y) (by positivity)
      _ < c / (8 * Real.pi) := hlocalSmall
      _ ≤ costaPhysicalHoleWeight hHM ε (q x) / (8 * Real.pi) :=
        div_le_div_of_nonneg_right (hweight x) (by positivity)
  have hInterior (x : D) : (q x).val ∈ interior (costaPhysicalHoleDomain ε) := by
    have hsx : ε < costaInvariantTorusSaddleScale (q x).val := by
      change ε < σ x
      exact hεsmall.trans (by simpa [ε₀] using (hxdata x).2.2.1)
    have hsub : {p : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale p} ⊆ costaPhysicalHoleDomain ε := by
      intro p hp
      change ε < costaInvariantTorusSaddleScale p at hp
      exact le_of_lt hp
    exact (isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous).subset_interior_iff.mpr
      hsub hsx
  refine ⟨q, hqLip, hweight, hlocal, hInterior, (fun x => rfl), ?_⟩
  intro α u
  exact costaWeightedSourceHessian_pullback_holderWith hHM ε hε α u q K hqLip c hc
    hweight hlocal

end SteklovLean.Costa
