module

public import SteklovLean.Costa.MeridianUniformBoundaryQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Conditional quadratic-data Hessian bounds on weight-scaled balls throughout the actual
low-weight Costa collar, with the true physical carrier and weight. -/
theorem costaMeridian_actualLowWeightCollar_uniformHessian_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ ρ c θ : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < θ ∧ ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ A > 0, ∃ B > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε α u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ∀ q : CostaPhysicalHoleCarrier ε, costaPhysicalHoleWeight H ε q ≤ (1+θ)*ε →
      (∀ z ∈ ball q (c*costaPhysicalHoleWeight H ε q),
        (ε*ρ^2) * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u z‖ ≤ A*(‖u.val.1‖+M*‖u‖^2+ε)) ∧
      HolderOnWith (Real.toNNReal (B*(‖u.val.1‖+M*‖u‖^2+ε)) *
        (Real.toNNReal (4*Real.pi/(ε*ρ)))^(α : ℝ)) α
        (fun z => (ε*ρ^2) • costaActualGTPhysicalHessianCarrierField H ε hε α u z)
        (ball q (c*costaPhysicalHoleWeight H ε q)) := by
  obtain ⟨ρ,hρ,η,hη,δ,hδ,M,hM,A,hA,B,hB,hPoint⟩ :=
    costaMeridian_actualBoundary_uniformHessian_quadratic_data H D ha α hα hα1 O
  let σ : ℝ := ρ / (2048 * Real.pi)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨θ, εProximity, hθ, hεProximity, hProximity⟩ :=
    costaPhysicalHoleCarrier_near_boundary_of_weight_near_level H σ hσ
  let c : ℝ := ρ / (2048 * Real.pi * (1 + θ))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨ρ,c,θ,hρ,hc,hθ,η,hη,min δ εProximity,lt_min hδ hεProximity,M,hM,A,hA,B,hB,?_⟩
  intro ε hε hεsmall hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc q hweight
  have hεBoundary' : ε < δ := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεProximity' : ε < εProximity := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨p, hpfront, hqp⟩ := hProximity ε hε hεProximity' q hweight
  have hclosed : closure (costaPhysicalHoleDomain ε) = costaPhysicalHoleDomain ε :=
    closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)
  have hpDomain : p ∈ costaPhysicalHoleDomain ε :=
    hclosed ▸ frontier_subset_closure hpfront
  let qB : CostaPhysicalHoleCarrier ε := ⟨p, hpDomain⟩
  have hqBdist : dist q qB < ρ * ε / (2048 * Real.pi) := by
    have hdist : dist q qB < σ * ε := by
      change dist q.val p < σ * ε
      exact hqp
    calc
      dist q qB < σ * ε := hdist
      _ = ρ * ε / (2048 * Real.pi) := by dsimp [σ]; ring
  have hCombined := hPoint ε hε hεBoundary' hr hcut u hu hres hbc qB hpfront
  let Rsmall : ℝ := ρ * ε / (2048 * Real.pi)
  have hRsmall : 0 < Rsmall := by dsimp [Rsmall]; positivity
  have hradius : c * costaPhysicalHoleWeight H ε q ≤ Rsmall := by
    have hc' : 0 ≤ c := hc.le
    calc
      c * costaPhysicalHoleWeight H ε q ≤ c * ((1 + θ) * ε) :=
        mul_le_mul_of_nonneg_left hweight hc'
      _ = Rsmall := by dsimp [c, Rsmall]; field_simp
  have hlarge : 2 * Rsmall < ε * ρ / (512 * Real.pi) := by
    have htemp :
        (2 * (ρ * ε)) / (2048 * Real.pi) <
          (ε * ρ) / (512 * Real.pi) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_pos (mul_pos hρ hε) Real.pi_pos]
    dsimp [Rsmall]
    calc
      2 * (ρ * ε / (2048 * Real.pi)) =
          (2 * (ρ * ε)) / (2048 * Real.pi) := by ring
      _ < (ε * ρ) / (512 * Real.pi) := htemp
  have hballSubset :
      ball q (c * costaPhysicalHoleWeight H ε q) ⊆
        ball qB (ε * ρ / (512 * Real.pi)) := by
    intro x hx
    have hxq : dist x q < c * costaPhysicalHoleWeight H ε q :=
      Metric.mem_ball.mp hx
    have htriangle : dist x qB ≤ dist x q + dist q qB := dist_triangle x q qB
    apply Metric.mem_ball.mpr
    calc
      dist x qB ≤ dist x q + dist q qB := htriangle
      _ < Rsmall + Rsmall := add_lt_add_of_lt_of_lt (hxq.trans_le hradius) hqBdist
      _ = 2 * Rsmall := by ring
      _ < ε * ρ / (512 * Real.pi) := hlarge
  exact ⟨fun x hx => hCombined.1 x (hballSubset hx), hCombined.2.mono hballSubset⟩

end SteklovLean.Costa
