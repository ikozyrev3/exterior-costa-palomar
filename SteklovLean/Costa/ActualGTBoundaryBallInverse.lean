module

public import SteklovLean.Costa.ActualGTReconstructedHessianBoundaryBall

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- The physical ball around an assembled boundary chart admits an inverse
into its inner GT square, with a uniform explicit inverse Lipschitz bound. -/
theorem costaActualGTChart_innerBoundaryBall_inverse
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) :
    let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
      W.rho_pos W.delta_pos W.rho_eq W.delta_small
      W.gamma t₀ W.chart W.level_closed
    ∃ inverse : CostaPhysicalHoleCarrier ε → CostaGTPlane,
      (∀ q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi)),
        inverse q ∈ costaGTInnerHalfSquare ∧ carrier (inverse q) = q) ∧
      LipschitzOnWith (Real.toNNReal (4 * Real.pi / (ε * W.rho))) inverse
        (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) := by
  dsimp only
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  let D : ℝ := 4 * Real.pi / (ε * W.rho)
  let outerSubtype := {p : CostaGTPlane // p ∈ costaGTOuterHalfSquare}
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  letI : Nonempty outerSubtype := ⟨⟨0, hzero⟩⟩
  let carrierOuter : outerSubtype → CostaPhysicalHoleCarrier ε :=
    fun p => carrier p.1
  let inverse : CostaPhysicalHoleCarrier ε → outerSubtype :=
    @Function.invFun outerSubtype (CostaPhysicalHoleCarrier ε)
      ⟨⟨0, hzero⟩⟩ carrierOuter
  let inverseVal : CostaPhysicalHoleCarrier ε → CostaGTPlane :=
    fun q => (inverse q).1
  have hscaleMul : Real.pi * costaSaddleScaleRadius ≤ 4 * (1 / 8 : ℝ) :=
    mul_le_mul Real.pi_le_four costaSaddleScaleRadius_le
      costaSaddleScaleRadius_pos.le (by norm_num)
  have hscaleRho : costaSaddleScaleRho ≤ 1 := by
    dsimp [costaSaddleScaleRho]
    nlinarith [hscaleMul]
  have hεle : ε ≤ 1 := by
    have hεsmall : ε < 1 := lt_of_lt_of_le W.scale_lt
      (le_trans (costaArticleScaleRadius_le hHM) hscaleRho)
    linarith
  have hsecond : ∀ t : ℝ, ‖deriv (deriv W.gamma) t‖ ≤ 2 := W.acceleration_bound
  have hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv W.chart.graphFunction x‖ ≤ 1 :=
    W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth hsecond t₀ W.speed_lower
  have hanti (p q : CostaGTPlane)
      (hp : p ∈ costaGTOuterHalfSquare) (hq : q ∈ costaGTOuterHalfSquare) :
      dist p q ≤ D * dist (carrier p) (carrier q) := by
    simpa only [carrier, D] using
      costaGTPhysicalArticleCarrierMap_antilipschitzOn
        ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq
        W.delta_small W.gamma t₀ W.chart W.speed_lower W.speed_upper
        hgraphSlope W.level_closed p hp q hq
  have hcenter : (carrier 0).val = costaTorusProjection
      (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega
        (0 : CostaGTPlane)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center W.gamma t₀ W.chart]
    rfl
  have hcarrierOuter_injective : Function.Injective carrierOuter := by
    intro p q hpq
    apply Subtype.ext
    apply dist_eq_zero.mp
    have hdist := hanti p.1 q.1 p.2 q.2
    have hphysicalZero : dist (carrierOuter p) (carrierOuter q) = 0 := by
      rw [hpq]
      exact dist_self _
    rw [hphysicalZero, mul_zero] at hdist
    exact le_antisymm hdist (dist_nonneg)
  have hballDistance (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      dist q.val (costaTorusProjection
        (costaArticleGraphAffineMap W.gamma t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane))) < ε * W.rho / (512 * Real.pi) := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, hcenter] using hq
  have hballRange (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      ∃ p : outerSubtype, carrierOuter p = q := by
    obtain ⟨p, hpInner, hmap⟩ :=
      costaGTPhysicalArticleCarrierMap_contains_inner_boundary_ball
        ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq
        W.delta_small W.gamma t₀ W.chart W.speed_lower W.speed_upper
        hgraphSlope W.level_closed q (hballDistance q hq)
    have hpOuter : p ∈ costaGTOuterHalfSquare := by
      change p.1 ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ∧
        p.2 ∈ Icc (-(1 / 64 : ℝ)) 0 at hpInner
      change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
        p.2 ∈ Icc (-(1 / 32 : ℝ)) 0
      rcases hpInner with ⟨hpX, hpY⟩
      constructor
      · constructor <;> linarith [hpX.1, hpX.2]
      · constructor <;> linarith [hpY.1, hpY.2]
    refine ⟨⟨p, hpOuter⟩, ?_⟩
    simpa only [carrierOuter, carrier] using hmap
  have hInvEq (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      carrierOuter (inverse q) = q :=
    Function.invFun_eq (hballRange q hq)
  have hInvInner (q : CostaPhysicalHoleCarrier ε)
      (hq : q ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      inverseVal q ∈ costaGTInnerHalfSquare := by
    obtain ⟨p, hpInner, hmap⟩ :=
      costaGTPhysicalArticleCarrierMap_contains_inner_boundary_ball
        ε W.rho W.delta hε hεle W.rho_pos W.rho_le W.delta_pos W.rho_eq
        W.delta_small W.gamma t₀ W.chart W.speed_lower W.speed_upper
        hgraphSlope W.level_closed q (hballDistance q hq)
    have hpOuter : p ∈ costaGTOuterHalfSquare := by
      change p.1 ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ∧
        p.2 ∈ Icc (-(1 / 64 : ℝ)) 0 at hpInner
      change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
        p.2 ∈ Icc (-(1 / 32 : ℝ)) 0
      rcases hpInner with ⟨hpX, hpY⟩
      constructor
      · constructor <;> linarith [hpX.1, hpX.2]
      · constructor <;> linarith [hpY.1, hpY.2]
    have hmap' : carrierOuter ⟨p, hpOuter⟩ = q := by
      simpa only [carrierOuter, carrier] using hmap
    have hsame : inverse q = ⟨p, hpOuter⟩ :=
      hcarrierOuter_injective ((hInvEq q hq).trans hmap'.symm)
    simpa only [inverseVal, hsame] using hpInner
  have hD : 0 < D := by
    change 0 < 4 * Real.pi / (ε * W.rho)
    exact div_pos (by positivity) (mul_pos hε W.rho_pos)
  have hInvLipschitz : LipschitzOnWith (Real.toNNReal D) inverseVal
      (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq q' hq'
    have h := hanti (inverse q).1 (inverse q').1 (inverse q).2 (inverse q').2
    have hmap₁ : carrier ((inverse q).1) = q := hInvEq q hq
    have hmap₂ : carrier ((inverse q').1) = q' := hInvEq q' hq'
    have h' : dist (inverseVal q) (inverseVal q') ≤ D * dist q q' := by
      simpa only [inverseVal, carrierOuter, hmap₁, hmap₂] using h
    have hDcoe : (Real.toNNReal D : ℝ) = D := Real.coe_toNNReal D hD.le
    calc
      dist (inverseVal q) (inverseVal q') ≤ D * dist q q' := h'
      _ = (Real.toNNReal D : ℝ) * dist q q' := by rw [hDcoe]
  refine ⟨inverseVal, ?_, ?_⟩
  · intro q hq
    exact ⟨hInvInner q hq, hInvEq q hq⟩
  · simpa [D] using hInvLipschitz

/-- The Hessian read on the physical lift agrees with its intrinsic carrier
field on every point of an assembled closed chart. -/
theorem costaActualGTChart_physicalHessian_reading_eq_carrier
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    costaActualGTPhysicalHessianReading hHM ε hε α u
      (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p) =
    costaActualGTPhysicalHessianCarrierField hHM ε hε α u
      (costaGTPhysicalArticleCarrierMap ε W.rho W.delta W.rho_pos W.delta_pos
        W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed p) := by
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  have hz := costaGTPhysicalArticleMap_mem_closedLift ε W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed p hp
  have hr : costaPhysicalHoleClosedReading ε ⟨ψ p,hz⟩ =
      costaGTPhysicalArticleCarrierMap ε W.rho W.delta W.rho_pos W.delta_pos
        W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed p := by
    apply Subtype.ext
    simp only [costaGTPhysicalArticleCarrierMap, dite_eq_left hp]
    rfl
  change openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε)
    (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2) (ψ p) = _
  rw [openLiftReading_mem _ _ _ ⟨ψ p,hz⟩, hr]
  rfl

/-- A Hölder estimate for any fixed scaling of the physical Hessian in the
inner chart transfers to the actual carrier field on the boundary ball. -/
theorem costaActualGTChart_physicalHessian_holder_boundaryBall_transfer
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (t : ℝ) (L : ℝ≥0)
    (hchart : HolderOnWith L α (fun p => t •
      costaActualGTPhysicalHessianReading hHM ε hε α u
        (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p)) costaGTInnerHalfSquare) :
    let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
      W.rho_pos W.delta_pos W.rho_eq W.delta_small
      W.gamma t₀ W.chart W.level_closed
    HolderOnWith (L * (Real.toNNReal (4 * Real.pi / (ε * W.rho))) ^ (α : ℝ)) α
      (fun q => t • costaActualGTPhysicalHessianCarrierField hHM ε hε α u q)
      (ball (carrier 0) (ε * W.rho / (512 * Real.pi))) := by
  dsimp only
  let carrier := costaGTPhysicalArticleCarrierMap ε W.rho W.delta
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  obtain ⟨inv,hinv,hlip⟩ := costaActualGTChart_innerBoundaryBall_inverse hHM ε hε α K u t₀ W
  have hcomp := hchart.comp hlip.holderOnWith (by intro q hq; exact (hinv q hq).1)
  have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx,hy⟩
    constructor
    · constructor <;> linarith [hx.1,hx.2]
    · constructor <;> linarith [hy.1,hy.2]
  intro q hq q' hq'
  have hread (z) (hz : z ∈ ball (carrier 0) (ε * W.rho / (512 * Real.pi))) :
      costaActualGTPhysicalHessianReading hHM ε hε α u
        (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (inv z)) =
      costaActualGTPhysicalHessianCarrierField hHM ε hε α u z := by
    rw [costaActualGTChart_physicalHessian_reading_eq_carrier hHM ε hε α K u t₀ W
      (inv z) (hsub (hinv z hz).1), (hinv z hz).2]
  have hh := hcomp.edist_le hq hq'
  simpa only [Function.comp_def, one_mul, mul_one, hread q hq, hread q' hq'] using hh

end SteklovLean.Costa
