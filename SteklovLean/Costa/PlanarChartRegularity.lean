module

public import SteklovLean.Costa.HessianComposition
public import SteklovLean.Costa.PlanarHeight
public import SteklovLean.Costa.WeightedPlanarEndChart
public import SteklovLean.Costa.WeightedSourceRegularity

@[expose] public section

noncomputable section
open Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000
namespace SteklovLean.Costa

/-- The actual planar-end inverse chart and its base height are both C² on a
common fixed disk about the compactification point.  This follows by taking
the two neighborhoods supplied by their C² germs at the point and restricting
to a smaller closed disk. -/
theorem exists_costaPlanarChart_C2_disk :
    ∃ ρ : ℝ, 0 < ρ ∧
      ContDiffOn ℝ 2 (costaPlanarInversionChart.symm : ℂ → ℂ)
        (Metric.closedBall (0 : ℂ) ρ) ∧
      ContDiffOn ℝ 2 costaPlanarChartHeight (Metric.closedBall (0 : ℂ) ρ) := by
  have hSymm : ContDiffAt ℝ 2 (costaPlanarInversionChart.symm : ℂ → ℂ) 0 :=
    contDiffAt_costaPlanarInversionChart_symm.of_le (by norm_num)
  have hHeight : ContDiffAt ℝ 2 costaPlanarChartHeight 0 :=
    contDiffAt_costaPlanarChartHeight.of_le (by norm_num)
  obtain ⟨Us, hUs, hSymmOn⟩ := hSymm.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨Uh, hUh, hHeightOn⟩ := hHeight.contDiffOn (m := 2) le_rfl (by simp)
  have hN : Us ∩ Uh ∈ 𝓝 (0 : ℂ) := inter_mem hUs hUh
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hclosed : Metric.closedBall (0 : ℂ) ρ ⊆ Us ∩ Uh := by
    intro z hz
    have hzball : z ∈ Metric.ball (0 : ℂ) r := by
      change dist z 0 < r
      have hz' : dist z 0 ≤ r / 2 := by
        change z ∈ Metric.closedBall (0 : ℂ) ρ at hz
        change dist z 0 ≤ r / 2 at hz
        exact hz
      linarith
    exact hball hzball
  refine ⟨ρ, hρ, hSymmOn.mono (fun z hz => (hclosed hz).1),
    hHeightOn.mono (fun z hz => (hclosed hz).2)⟩


/-- Exact second-order chain rule for the weighted source in the actual
compactified planar-end chart. The first term is the article's weighted
physical Hessian evaluated on the chart directions; the second is the
physical source gradient applied to the chart acceleration. -/
theorem costaPlanarEndWeightedSource_chart_hessian_chain_rule
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (D : Set ℂ) (q : C(D, CostaPhysicalHoleCarrier ε))
    (hqval : ∀ x, (q x).val = costaTorusProjection
      (costaPlanarInversionChart.symm x))
    (hInterior : ∀ x : D, costaTorusProjection
      (costaPlanarInversionChart.symm x) ∈ interior (costaPhysicalHoleDomain ε))
    (hChart : ∀ x : D, ContDiffAt ℝ 2
      (costaPlanarInversionChart.symm : ℂ → ℂ) (x : ℂ))
    (x : D) (v w : ℂ) :
    let F := openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    fderiv ℝ (fun z => fderiv ℝ (F ∘ costaPlanarInversionChart.symm) z v) x w =
      scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (q x)
        (fderiv ℝ costaPlanarInversionChart.symm x w)
        (fderiv ℝ costaPlanarInversionChart.symm x v) +
      u.val.2.1 (q x)
        (fderiv ℝ (fun z => fderiv ℝ costaPlanarInversionChart.symm z v) x w) := by
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let wgt := costaPhysicalHoleWeight hHM ε
  let F : ℂ → ℝ := openLiftReading S π
    (localWeightedHolderScalarMultiplier wgt u.val.1)
  let ψ : ℂ → ℂ := costaPlanarInversionChart.symm
  let z : costaPhysicalHoleInteriorLift ε := ⟨ψ x, hInterior x⟩
  have hπq : π z = q x := by
    apply Subtype.ext
    change costaTorusProjection (ψ x) = (q x).val
    exact (hqval x).symm
  have hFreg : ContDiffOn ℝ 2 F S := by
    simpa [F, S, π, wgt] using costaPhysicalHoleWeightedSource_contDiffOn
      hHM ε hε α u
  have hFAt : ContDiffAt ℝ 2 F (ψ x) :=
    hFreg.contDiffAt ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds z.property)
  have hchain := fderiv_hessian_slice_comp (f := F) (g := ψ) (x := x)
    hFAt (hChart x) v w
  have hgrad : fderiv ℝ F (ψ x) = u.val.2.1 (q x) := by
    have h := weightedOpenC2Graph_fderiv α wgt
      (costaPhysicalHoleWeight_pos hHM ε hε) S π u z
    simpa [F, S, π, wgt, hπq] using h
  have hsecond : fderiv ℝ (fderiv ℝ F) (ψ x) =
      scaledLocalHolderToContinuous α wgt (costaPhysicalHoleWeight_pos hHM ε hε)
        u.val.2.2 (q x) := by
    have h := weightedOpenC2Graph_second_fderiv α wgt
      (costaPhysicalHoleWeight_pos hHM ε hε) S
      (costaPhysicalHoleInteriorLift_isOpen ε) π u z
    simpa [F, S, π, wgt, hπq] using h
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (ψ x) :=
    (hFAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L (fderiv ℝ ψ x w))
    (fderiv_clm_apply hdf (differentiableAt_const (fderiv ℝ ψ x v)))
  have hz : fderiv ℝ (fun _ : ℂ => fderiv ℝ ψ x v) (ψ x) = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (fderiv ℝ ψ x v) (ψ x)).fderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply] at he
  rw [hz] at he
  simp only [zero_apply, map_zero, zero_add] at he
  change fderiv ℝ (fun z => fderiv ℝ (F ∘ ψ) z v) x w = _
  calc
    _ = fderiv ℝ (fun y => fderiv ℝ F y (fderiv ℝ ψ x v))
          (ψ x) (fderiv ℝ ψ x w) +
        fderiv ℝ F (ψ x)
          (fderiv ℝ (fun z => fderiv ℝ ψ z v) x w) := hchain
    _ = scaledLocalHolderToContinuous α wgt
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (q x)
          (fderiv ℝ ψ x w) (fderiv ℝ ψ x v) +
        u.val.2.1 (q x)
          (fderiv ℝ (fun z => fderiv ℝ ψ z v) x w) := by
      rw [he, hsecond, hgrad]

/-- The article source norm controls its actual physical value pointwise on
the entire physical-hole carrier. -/
theorem costaPhysicalHoleWeightedSource_value_abs_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    |u.val.1 q| ≤ ‖u‖ := by
  have hnorm := (weightedOpenC2Graph_norm_iff α
    (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    u ‖u‖ (norm_nonneg u)).mp le_rfl
  simpa only [Real.norm_eq_abs] using hnorm.1 q

/-- The article source norm controls the actual physical gradient covector
pointwise on the entire physical-hole carrier. -/
theorem costaPhysicalHoleWeightedSource_gradient_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    ‖u.val.2.1 q‖ ≤ ‖u‖ := by
  have hnorm := (weightedOpenC2Graph_norm_iff α
    (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    u ‖u‖ (norm_nonneg u)).mp le_rfl
  exact hnorm.2.1 q

/-- The article source norm controls the weighted norm of its actual physical
Hessian everywhere on the physical-hole carrier. -/
theorem costaPhysicalHoleWeightedSource_weighted_hessian_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    costaPhysicalHoleWeight hHM ε q *
      ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤ ‖u‖ := by
  have hnorm := (weightedOpenC2Graph_norm_iff α
    (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    u ‖u‖ (norm_nonneg u)).mp le_rfl
  exact hnorm.2.2.1 q

/-- A positive lower bound for the article weight converts its weighted source
Hessian control into an ordinary pointwise operator-norm bound. -/
theorem costaPhysicalHoleWeightedSource_hessian_norm_le_of_weight_lower
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (c : ℝ) (hc : 0 < c) (q : CostaPhysicalHoleCarrier ε)
    (hweight : c ≤ costaPhysicalHoleWeight hHM ε q) :
    ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤ ‖u‖ / c := by
  have hweighted := costaPhysicalHoleWeightedSource_weighted_hessian_norm_le
    hHM ε hε α u q
  have hmul : c * ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤ ‖u‖ := by
    calc
      c * ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤
        costaPhysicalHoleWeight hHM ε q *
          ‖scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ :=
          mul_le_mul_of_nonneg_right hweight
            (norm_nonneg (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q))
      _ ≤ ‖u‖ := hweighted
  exact (le_div_iff₀ hc).2 (by nlinarith [hmul])


/-- The actual weighted source readout is C² after pullback to one fixed disk
in the compactified planar-end chart, uniformly for all sufficiently small
holes.  The chart disk is contained in the strict interior of the physical
hole domain, so this is regularity of the genuine open-lift source rather than
an extension across the moving boundary. -/
theorem costaPlanarEndWeightedSource_contDiffOn_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ : ℝ), 0 < ρ ∧ 0 < ε₀ ∧
      ContDiffOn ℝ 2 (costaPlanarInversionChart.symm : ℂ → ℂ)
        (Metric.closedBall (0 : ℂ) ρ) ∧
      ContDiffOn ℝ 2 costaPlanarChartHeight (Metric.closedBall (0 : ℂ) ρ) ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
          (∀ x, (q x).val = costaTorusProjection (costaPlanarInversionChart.symm x)) ∧
          (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
          ContDiffOn ℝ 2
            (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
              (costaPhysicalHoleInteriorReading ε)
              (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                u.val.1) (costaPlanarInversionChart.symm z))
            (Metric.closedBall (0 : ℂ) ρ) ∧
          ∀ (x : Metric.closedBall (0 : ℂ) ρ) (v w : ℂ),
            fderiv ℝ (fun z => fderiv ℝ
              (openLiftReading (costaPhysicalHoleInteriorLift ε)
                (costaPhysicalHoleInteriorReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                  u.val.1) ∘ costaPlanarInversionChart.symm) z v) x w =
              scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
                (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
                (q x)
                (fderiv ℝ costaPlanarInversionChart.symm x w)
                (fderiv ℝ costaPlanarInversionChart.symm x v) +
              u.val.2.1 (q x)
                (fderiv ℝ (fun z => fderiv ℝ costaPlanarInversionChart.symm z v) x w) := by
  obtain ⟨ρchart, hρchart, hSymm, hHeight⟩ := exists_costaPlanarChart_C2_disk
  obtain ⟨ρweight, ε₀, c, K, hρweight, hε₀, hc, hdata⟩ :=
    exists_costaPlanarEndWeightedHessian_holderWith hHM
  let ρ : ℝ := min ρchart ρweight / 2
  have hrmin : 0 < min ρchart ρweight := lt_min hρchart hρweight
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρchartLe : ρ ≤ ρchart := by
    have hmin := min_le_left ρchart ρweight
    dsimp [ρ]
    linarith
  have hρweightLe : ρ ≤ ρweight := by
    have hmin := min_le_right ρchart ρweight
    dsimp [ρ]
    linarith
  have hρchartLt : ρ < ρchart := by
    have hmin := min_le_left ρchart ρweight
    dsimp [ρ]
    linarith
  have hchartSubset : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.closedBall (0 : ℂ) ρchart := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact hz.trans hρchartLe
  have hweightSubset : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.closedBall (0 : ℂ) ρweight := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact hz.trans hρweightLe
  have hHeight' : ContDiffOn ℝ 2 costaPlanarChartHeight
      (Metric.closedBall (0 : ℂ) ρ) := hHeight.mono hchartSubset
  have hSymm' : ContDiffOn ℝ 2 (costaPlanarInversionChart.symm : ℂ → ℂ)
      (Metric.closedBall (0 : ℂ) ρ) := hSymm.mono hchartSubset
  have hSymmBall : ContDiffOn ℝ 2 (costaPlanarInversionChart.symm : ℂ → ℂ)
      (Metric.ball (0 : ℂ) ρchart) := hSymm.mono Metric.ball_subset_closedBall
  have hChartAt (x : Metric.closedBall (0 : ℂ) ρ) :
      ContDiffAt ℝ 2 (costaPlanarInversionChart.symm : ℂ → ℂ) (x : ℂ) := by
    apply hSymmBall.contDiffAt
    apply isOpen_ball.mem_nhds
    change dist (x : ℂ) 0 < ρchart
    exact (Metric.mem_closedBall.mp x.property).trans_lt hρchartLt
  refine ⟨ρ, ε₀, hρ, hε₀, hSymm', hHeight', ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨q, _, _, _, hInterior, hqval, _⟩ :=
    hdata ε hε hεsmall
  have hmap : MapsTo costaPlanarInversionChart.symm
      (Metric.closedBall (0 : ℂ) ρ) (costaPhysicalHoleInteriorLift ε) := by
    intro z hz
    change costaTorusProjection (costaPlanarInversionChart.symm z) ∈
      interior (costaPhysicalHoleDomain ε)
    let x : Metric.closedBall (0 : ℂ) ρweight := ⟨z, hweightSubset hz⟩
    have hi := hInterior x
    have heq : (q x).val = costaTorusProjection (costaPlanarInversionChart.symm z) := by
      simpa [x] using hqval x
    rw [← heq]
    exact hi
  have hchart : ContDiffOn ℝ 2 (costaPlanarInversionChart.symm : ℂ → ℂ)
      (Metric.closedBall (0 : ℂ) ρ) := hSymm.mono hchartSubset
  have hsource := costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  have hsourceOn : ContDiffOn ℝ 2
      (fun z => openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (costaPlanarInversionChart.symm z)) (Metric.closedBall (0 : ℂ) ρ) :=
    hsource.comp hchart hmap
  let D := Metric.closedBall (0 : ℂ) ρ
  let Dw := Metric.closedBall (0 : ℂ) ρweight
  let inc : D → Dw := fun x => ⟨x, hweightSubset x.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk
    (fun x => hweightSubset x.property)
  let qsmall : C(D, CostaPhysicalHoleCarrier ε) :=
    ⟨fun x => q (inc x), q.continuous.comp hinc⟩
  have hqsmall (x : D) : (qsmall x).val =
      costaTorusProjection (costaPlanarInversionChart.symm x) := by
    simpa [qsmall, inc] using hqval (inc x)
  have hInteriorSmall (x : D) : costaTorusProjection
      (costaPlanarInversionChart.symm x) ∈ interior (costaPhysicalHoleDomain ε) := by
    have hi := hInterior (inc x)
    rw [← hqsmall x]
    exact hi
  refine ⟨qsmall, hqsmall, ?_, hsourceOn, ?_⟩
  · intro x
    rw [hqsmall x]
    exact hInteriorSmall x
  · intro x v w
    exact costaPlanarEndWeightedSource_chart_hessian_chain_rule hHM ε hε α u D
      qsmall hqsmall hInteriorSmall hChartAt x v w


end SteklovLean.Costa
