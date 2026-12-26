module

public import SteklovLean.Costa.ActualGTJacobiEquation
public import SteklovLean.Costa.BoundedWeightedHoleJacobi
public import SteklovLean.Costa.HolderHessianNearField
public import SteklovLean.Costa.SaddleArticleSquaredLevelHessian

@[expose] public section

/-! Local Hölder control of the actual Costa Jacobi forcing in the fixed GT
square. The physical point map is kept on the true cover and is shown to be
uniformly Lipschitz from the flattened square to the quotient carrier. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa

open Set
open Metric
open scoped NNReal Topology ContDiff

/-- The non-strict collar identifies the closed physical domain with the
below-graph side on the entire closed GT square. -/
theorem costaGTPhysicalArticleMap_mem_closedLift
    (ε ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    costaGTPhysicalArticleMap γ t₀ ε ρ c p ∈ costaPhysicalHoleClosedLift ε := by
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  rcases hp with ⟨hp₁, hp₂⟩
  have hp₁abs : |p.1| ≤ 1 / 32 := abs_le.mpr hp₁
  have hxabs : |ρ * p.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
        mul_le_mul hρle hp₁abs (by norm_num) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hx : ρ * p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := abs_le.mp hxabs
  have hstrip :
      |(ρ * p.2 + c.graphFunction (ρ * p.1)) - c.graphFunction (ρ * p.1)| ≤ δ := by
    have hp₂abs : |p.2| ≤ 1 / 32 := by
      exact abs_le.mpr ⟨hp₂.1, hp₂.2.trans (by norm_num)⟩
    rw [show (ρ * p.2 + c.graphFunction (ρ * p.1)) -
      c.graphFunction (ρ * p.1) = ρ * p.2 by ring, abs_mul, abs_of_pos hρ]
    rw [hρeq]
    calc
      16 * δ * |p.2| ≤ 16 * δ * (1 / 32) :=
        mul_le_mul_of_nonneg_left hp₂abs (by positivity)
      _ ≤ δ := by nlinarith
  have hbelow : ρ * p.2 + c.graphFunction (ρ * p.1) ≤ c.graphFunction (ρ * p.1) := by
    nlinarith [hρ, hp₂.2]
  have hlevel := (hclosed (ρ * p.1) hx _ hstrip).2 hbelow
  change ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
    (costaGTPhysicalArticleMap γ t₀ ε ρ c p)
  simpa [costaGTPhysicalArticleMap, costaArticleGraphAffineMap] using hlevel

/-- The true GT-square physical points, viewed in the compact quotient carrier.
Outside the square the map is assigned its center value; all estimates below
are on the closed square, where the actual collar proves membership. -/
def costaGTPhysicalArticleCarrierMap
    (ε ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x)) : CostaGTPlane → CostaPhysicalHoleCarrier ε := by
  let center : CostaPhysicalHoleCarrier ε :=
    ⟨costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c 0), by
      have h0 : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
        change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
          (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
        norm_num
      exact costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
        γ t₀ c hclosed 0 h0⟩
  classical
  exact fun p => if hp : p ∈ costaGTOuterHalfSquare then
    ⟨costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c p),
      costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
        γ t₀ c hclosed p hp⟩ else center

/-- Exact scale-sensitive Lipschitz control for the genuine physical chart.
The factor records the article scale ε and the graph scale ρ; the proof
retains the actual tangent-normal frame and graph function. -/
theorem costaGTPhysicalArticleMap_lipschitzOn_scaled
    (ε ρ : ℝ) (hε : 0 < ε)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1) :
    LipschitzOnWith (Real.toNNReal (12 * ε * ρ / Real.pi))
      (costaGTPhysicalArticleMap γ t₀ ε ρ c)
      costaGTOuterHalfSquare := by
  let J : Set ℝ := closedBall 0 (1 / 32 : ℝ)
  have hgraphDiff : ∀ x : ℝ, x ∈ J → DifferentiableAt ℝ c.graphFunction x := by
    intro x hx
    have hxTarget : x ∈ c.parameterChart.target := by
      exact c.target_uniform_radius (by simpa [J] using hx)
    exact (c.graph_smooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hxTarget)).differentiableAt (by simp)
  have hgraphDerivBound : ∀ x : ℝ, x ∈ J →
      ‖deriv c.graphFunction x‖₊ ≤ (1 : NNReal) := by
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact hgraphSlope x (by simpa [J] using hx)
  have hgraphLip : LipschitzOnWith 1 c.graphFunction J := by
    change LipschitzOnWith 1 c.graphFunction (closedBall 0 (1 / 32 : ℝ))
    exact (convex_closedBall 0 (1 / 32 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
      (by
        intro x hx
        exact hgraphDiff x (by simpa [J] using hx))
      (by
        intro x hx
        exact hgraphDerivBound x (by simpa [J] using hx))
  have hxscaled (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ρ * p.1 ∈ J := by
    rcases hp with ⟨hp₁, hp₂⟩
    have hpabs : |p.1| ≤ 1 / 32 := abs_le.mpr hp₁
    have hscaled : |ρ * p.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hpabs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    change ρ * p.1 ∈ closedBall 0 (1 / 32 : ℝ)
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hscaled
  have hgraphDifference (p q : CostaGTPlane)
      (hp : p ∈ costaGTOuterHalfSquare) (hq : q ∈ costaGTOuterHalfSquare) :
      ‖c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)‖ ≤
        ρ * ‖p - q‖ := by
    have hLip := hgraphLip.dist_le_mul (ρ * p.1) (hxscaled p hp)
      (ρ * q.1) (hxscaled q hq)
    have hfirst : |p.1 - q.1| ≤ ‖p - q‖ := by
      have h := norm_fst_le (p - q)
      simpa [Real.norm_eq_abs] using h
    calc
      ‖c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)‖ =
          dist (c.graphFunction (ρ * p.1)) (c.graphFunction (ρ * q.1)) := by
            rw [dist_eq_norm]
      _ ≤ dist (ρ * p.1) (ρ * q.1) := by simpa using hLip
      _ = ‖ρ * p.1 - ρ * q.1‖ := by rw [dist_eq_norm]
      _ = ρ * ‖p.1 - q.1‖ := by
        rw [show ρ * p.1 - ρ * q.1 = ρ * (p.1 - q.1) by ring,
          norm_mul, Real.norm_eq_abs, abs_of_pos hρ]
      _ ≤ ρ * ‖p - q‖ := mul_le_mul_of_nonneg_left hfirst hρ.le
  let hcoordinates : CostaGTPlane → CostaGTPlane :=
    fun p => (ρ * p.1, ρ * p.2 + c.graphFunction (ρ * p.1))
  have hpair (a b : ℝ) : ‖(a, b)‖ ≤ |a| + |b| := by
    calc
      ‖(a, b)‖ = ‖(a, 0) + (0, b)‖ := by congr 1; ext <;> simp
      _ ≤ ‖(a, 0)‖ + ‖(0, b)‖ := norm_add_le _ _
      _ = |a| + |b| := by simp [Real.norm_eq_abs]
  have hcoordinateDifference (p q : CostaGTPlane)
      (hp : p ∈ costaGTOuterHalfSquare) (hq : q ∈ costaGTOuterHalfSquare) :
      ‖hcoordinates p - hcoordinates q‖ ≤ 3 * ρ * ‖p - q‖ := by
    have hfirst : |p.1 - q.1| ≤ ‖p - q‖ := by
      have h := norm_fst_le (p - q)
      simpa [Real.norm_eq_abs] using h
    have hsecond : |p.2 - q.2| ≤ ‖p - q‖ := by
      have h := norm_snd_le (p - q)
      simpa [Real.norm_eq_abs] using h
    have hgraph := hgraphDifference p q hp hq
    have hdecomp : hcoordinates p - hcoordinates q =
        (ρ * (p.1 - q.1), 0) +
          (0, ρ * (p.2 - q.2) +
            (c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1))) := by
      ext <;> simp [hcoordinates] <;> ring
    have habs :
        |ρ * (p.2 - q.2) +
            (c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1))| ≤
          ρ * |p.2 - q.2| + ρ * ‖p - q‖ := by
      calc
        _ ≤ |ρ * (p.2 - q.2)| +
            |c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)| := abs_add_le _ _
        _ = ρ * |p.2 - q.2| +
            ‖c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)‖ := by
              rw [abs_mul, abs_of_pos hρ, Real.norm_eq_abs]
        _ ≤ _ := add_le_add le_rfl hgraph
    calc
      _ = ‖(ρ * (p.1 - q.1),
          ρ * (p.2 - q.2) +
            (c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)))‖ := by
              rw [hdecomp]
              simp
      _ ≤ |ρ * (p.1 - q.1)| +
          |ρ * (p.2 - q.2) +
            (c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1))| := hpair _ _
      _ ≤ ρ * |p.1 - q.1| +
          (ρ * |p.2 - q.2| + ρ * ‖p - q‖) := by
            rw [abs_mul, abs_of_pos hρ]
            nlinarith [habs]
      _ ≤ ρ * ‖p - q‖ + (ρ * ‖p - q‖ + ρ * ‖p - q‖) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hfirst hρ.le)
              (add_le_add (mul_le_mul_of_nonneg_left hsecond hρ.le) le_rfl)
      _ = 3 * ρ * ‖p - q‖ := by ring
  have vnonneg : 0 ≤ ‖deriv γ t₀‖ := norm_nonneg _
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let frame : (ℝ × ℝ) →L[ℝ] ℂ := costaArticleGraphFrameLinearMap v u n
  have hu : ‖u‖ = 1 := c.tangent_direction_unit
  have hn : ‖n‖ = 1 := c.normal_direction_unit
  have hframe : ‖frame‖ ≤ 4 := by
    calc
      ‖frame‖ ≤ 2 * |v| := costaArticleGraphFrameLinearMap_norm_le v u n hu.le hn.le
      _ ≤ 4 := by dsimp [v]; rw [abs_of_nonneg vnonneg]; nlinarith [hspeed]
  have hscale_nonneg : 0 ≤ 12 * ε * ρ / Real.pi := by positivity
  have hscale_coe :
      (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) = 12 * ε * ρ / Real.pi :=
    Real.coe_toNNReal _ hscale_nonneg
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hmapFormula (z : CostaGTPlane) :
      costaGTPhysicalArticleMap γ t₀ ε ρ c z =
        omega + (ε / Real.pi) • γ t₀ + (ε / Real.pi) • frame (hcoordinates z) := by
    change omega + (ε / Real.pi) • γ t₀ +
        (ε / Real.pi) • frame
          (ρ * z.1, ρ * z.2 + c.graphFunction (ρ * z.1)) =
      omega + (ε / Real.pi) • γ t₀ + (ε / Real.pi) • frame (hcoordinates z)
    rfl
  have hmap : costaGTPhysicalArticleMap γ t₀ ε ρ c p -
      costaGTPhysicalArticleMap γ t₀ ε ρ c q =
      (ε / Real.pi) • frame (hcoordinates p - hcoordinates q) := by
    rw [hmapFormula p, hmapFormula q]
    calc
      _ = (ε / Real.pi) • frame (hcoordinates p) -
          (ε / Real.pi) • frame (hcoordinates q) := by abel
      _ = (ε / Real.pi) • (frame (hcoordinates p) - frame (hcoordinates q)) := by
          rw [← smul_sub]
      _ = (ε / Real.pi) • frame (hcoordinates p - hcoordinates q) := by
          rw [← map_sub]
  exact (calc
    dist (costaGTPhysicalArticleMap γ t₀ ε ρ c p)
        (costaGTPhysicalArticleMap γ t₀ ε ρ c q) =
      ‖costaGTPhysicalArticleMap γ t₀ ε ρ c p -
        costaGTPhysicalArticleMap γ t₀ ε ρ c q‖ := by rw [dist_eq_norm]
    _ = ‖(ε / Real.pi) • frame (hcoordinates p - hcoordinates q)‖ := by rw [hmap]
    _ = (ε / Real.pi) * ‖frame (hcoordinates p - hcoordinates q)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
    _ ≤ (ε / Real.pi) * (‖frame‖ * ‖hcoordinates p - hcoordinates q‖) :=
      mul_le_mul_of_nonneg_left (frame.le_opNorm _) (by positivity)
    _ ≤ (ε / Real.pi) * (4 * (3 * ρ * ‖p - q‖)) := by
      have hframeTerm := mul_le_mul_of_nonneg_right hframe
        (norm_nonneg (hcoordinates p - hcoordinates q))
      have hcoordTerm := mul_le_mul_of_nonneg_left
        (hcoordinateDifference p q hp hq) (by norm_num : 0 ≤ (4 : ℝ))
      exact mul_le_mul_of_nonneg_left
        (le_trans hframeTerm hcoordTerm)
        (by positivity)
    _ = (12 * ε * ρ / Real.pi) * ‖p - q‖ := by
      rw [show (ε / Real.pi) * (4 * (3 * ρ * ‖p - q‖)) =
        (12 * ε * ρ / Real.pi) * ‖p - q‖ by ring]
    _ = (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) * dist p q := by
      rw [hscale_coe, dist_eq_norm])

/-- Coarse unit-Lipschitz form of the scaled physical-chart estimate. -/
theorem costaGTPhysicalArticleMap_lipschitzOn
    (ε ρ : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1) :
    LipschitzOnWith 1 (costaGTPhysicalArticleMap γ t₀ ε ρ c)
      costaGTOuterHalfSquare := by
  have hscaled := costaGTPhysicalArticleMap_lipschitzOn_scaled ε ρ hε hρ hρle
    γ t₀ c hspeed hgraphSlope
  have hscale : (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    apply (div_le_iff₀ Real.pi_pos).2
    have hnum : 12 * ε * ρ ≤ 3 / 2 := by
      calc
        12 * ε * ρ ≤ 12 * ε * (1 / 8) := by gcongr
        _ ≤ 3 / 2 := by nlinarith [hεle]
    nlinarith [Real.pi_gt_three]
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  calc
    dist (costaGTPhysicalArticleMap γ t₀ ε ρ c p)
        (costaGTPhysicalArticleMap γ t₀ ε ρ c q) ≤
        (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) * dist p q :=
      hscaled.dist_le_mul p hp q hq
    _ ≤ 1 * dist p q := mul_le_mul_of_nonneg_right hscale (dist_nonneg)

/-- Passing from the true physical chart to the quotient carrier preserves the
exact scale-sensitive Lipschitz constant on the closed GT square. The collar
makes quotient values elements of the actual physical-hole carrier. -/
theorem costaGTPhysicalArticleCarrierMap_lipschitzOn_scaled
    (ε ρ δ : ℝ) (hε : 0 < ε)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x)) :
    LipschitzOnWith (Real.toNNReal (12 * ε * ρ / Real.pi))
      (costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hclosed)
      costaGTOuterHalfSquare := by
  have hphysical := costaGTPhysicalArticleMap_lipschitzOn_scaled
    ε ρ hε hρ hρle γ t₀ c hspeed hgraphSlope
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  simp only [costaGTPhysicalArticleCarrierMap, dif_pos hp, dif_pos hq,
    Subtype.dist_eq]
  calc
    dist (costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c p))
        (costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c q))
        ≤ dist (costaGTPhysicalArticleMap γ t₀ ε ρ c p)
        (costaGTPhysicalArticleMap γ t₀ ε ρ c q) := by
            simpa only [NNReal.coe_one, one_mul] using
              LipschitzWith.dist_le_mul costaTorusProjection_lipschitz
                (costaGTPhysicalArticleMap γ t₀ ε ρ c p)
                (costaGTPhysicalArticleMap γ t₀ ε ρ c q)
    _ ≤ (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) * dist p q :=
      hphysical.dist_le_mul p hp q hq


/-- The right-hand side of the true flattened Jacobi equation, extended to
the closed square through the actual physical-hole carrier. Its values on the
open square are exactly the source in the actual GT equation. -/
def costaGTActualJacobiEquationSource
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    CostaGTPlane → ℝ := fun p =>
      (ρ * ‖deriv γ t₀‖) ^ 2 * ((ε / Real.pi) ^ 2 / ε) *
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
          (costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
            γ t₀ c hclosed p)


/-- On the open GT square, the carrier-valued source is the exact physical
interior reading occurring in the flattened Jacobi equation. -/
theorem costaGTActualJacobiEquationSource_eq_physicalInteriorReading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
    costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u p =
      (ρ * ‖deriv γ t₀‖) ^ 2 * ((ε / Real.pi) ^ 2 / ε) *
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
          (costaPhysicalHoleInteriorReading ε
            ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p,
              costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
                hδsmall γ t₀ c hinterior p hp⟩) := by
  have hpOuter : p ∈ costaGTOuterHalfSquare := interior_subset hp
  have hcarrier :
      costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hclosed p =
        costaPhysicalHoleInteriorReading ε
          ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p,
            costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
              hδsmall γ t₀ c hinterior p hp⟩ := by
    apply Subtype.ext
    simp only [costaPhysicalHoleInteriorReading]
    simp only [costaGTPhysicalArticleCarrierMap]
    split_ifs
    · rfl
  simp only [costaGTActualJacobiEquationSource]
  rw [hcarrier]


/-- Direct weighted-target transport to the GT square. The local Holder scale
of the physical target is exactly the article weight, so the epsilon powers
from the equation and the chart cancel against the target weight. The only
remaining analytic quantity is the norm of the actual weighted Jacobi output. -/
theorem costaGTActualJacobiEquationSource_weightedTarget_dist_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (p q : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
    (hq : q ∈ costaGTOuterHalfSquare) :
    dist
        (costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
          γ t₀ c hclosed α u p)
        (costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
          γ t₀ c hclosed α u q) ≤
      (((1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ (α : ℝ)) *
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖) *
        dist p q ^ (α : ℝ) := by
  have hfront : ε < costaPhysicalHoleFrontierRadius hHM :=
    lt_of_lt_of_le hερ (costa_exists_real_physical_boundary_normal_forms hHM).choose_spec.2.1
  have hεscale : ε < costaArticleScaleRadius hHM :=
    hfront.trans_le (costaPhysicalHoleFrontierRadius_le hHM)
  let carrier := costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hclosed
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let J := costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
  let w := costaPhysicalHoleWeight hHM ε
  let scale : ℝ := (ρ * ‖deriv γ t₀‖) ^ 2 * ((ε / Real.pi) ^ 2 / ε)
  let chartScale : ℝ := 12 * ε * ρ / Real.pi
  let exponent : ℝ := (α : ℝ)
  have hchart : LipschitzOnWith (Real.toNNReal chartScale) carrier costaGTOuterHalfSquare := by
    simpa only [carrier, chartScale] using
      costaGTPhysicalArticleCarrierMap_lipschitzOn_scaled ε ρ δ hε hρ hρle hδ
        hρeq hδsmall γ t₀ c hspeed hgraphSlope hclosed
  have hchartNonneg : 0 ≤ chartScale := by dsimp [chartScale]; positivity
  have hchartCoe : (Real.toNNReal chartScale : ℝ) = chartScale :=
    Real.coe_toNNReal _ hchartNonneg
  have hdiam (x y : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare)
      (hy : y ∈ costaGTOuterHalfSquare) : dist x y ≤ 1 / 16 := by
    rw [dist_eq_norm]
    apply (norm_prod_le_iff).2
    constructor
    · rw [Real.norm_eq_abs]
      rcases hx with ⟨hx, _⟩
      rcases hy with ⟨hy, _⟩
      have hxlo := hx.1
      have hxhi := hx.2
      have hylo := hy.1
      have hyhi := hy.2
      change |x.1 - y.1| ≤ 1 / 16
      rw [abs_le]
      constructor <;> linarith
    · rw [Real.norm_eq_abs]
      rcases hx with ⟨_, hx⟩
      rcases hy with ⟨_, hy⟩
      have hxlo := hx.1
      have hxhi := hx.2
      have hylo := hy.1
      have hyhi := hy.2
      change |x.2 - y.2| ≤ 1 / 16
      rw [abs_le]
      constructor <;> linarith
  have hlocal (x y : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare)
      (hy : y ∈ costaGTOuterHalfSquare) :
      dist (carrier x) (carrier y) < w (carrier x) / (8 * Real.pi) := by
    have hmap := hchart.dist_le_mul x hx y hy
    rw [hchartCoe] at hmap
    have hweight := costaPhysicalHoleWeight_lower_bound hHM ε hεscale (carrier x)
    calc
      dist (carrier x) (carrier y) ≤ chartScale * dist x y := hmap
      _ ≤ chartScale * (1 / 16) := mul_le_mul_of_nonneg_left (hdiam x y hx hy) hchartNonneg
      _ = 3 * ε * ρ / (4 * Real.pi) := by dsimp [chartScale]; ring
      _ ≤ 3 * ε / (32 * Real.pi) := by
        calc
          3 * ε * ρ / (4 * Real.pi) ≤ 3 * ε * (1 / 8) / (4 * Real.pi) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hρle (by positivity)) (by positivity)
          _ = 3 * ε / (32 * Real.pi) := by ring
      _ < ε / (8 * Real.pi) := by
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * Real.pi)
          (by positivity : (0 : ℝ) < 8 * Real.pi)]
        nlinarith [mul_pos hε Real.pi_pos]
      _ ≤ w (carrier x) / (8 * Real.pi) := div_le_div_of_nonneg_right hweight (by positivity)
  have hnormTarget : 0 ≤ ‖target‖ := norm_nonneg target
  have hpowWeight (z : CostaPhysicalHoleCarrier ε) :
      ε ^ (1 + exponent) ≤ w z ^ (1 + exponent) := by
    apply Real.rpow_le_rpow hε.le (costaPhysicalHoleWeight_lower_bound hHM ε hεscale z)
    dsimp [exponent]
    positivity
  have hscaleNonneg : 0 ≤ scale := by dsimp [scale]; positivity
  have hJdistance (x y : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare)
      (hy : y ∈ costaGTOuterHalfSquare) :
      ‖J (carrier x) - J (carrier y)‖ ≤
        (‖target‖ * dist (carrier x) (carrier y) ^ exponent) /
          (ε ^ (1 + exponent)) := by
    by_cases heq : carrier x = carrier y
    · rw [heq]
      simp only [sub_self, norm_zero]
      positivity
    · let pair : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
          (fun z => w z / (8 * Real.pi)) :=
        ⟨(carrier x, (carrier x, carrier y)), ⟨heq, by
          constructor
          · have hp : 0 < w (carrier x) / (8 * Real.pi) :=
              div_pos (costaPhysicalHoleWeight_pos hHM ε hε (carrier x)) (by positivity)
            simpa using hp
          · simpa [dist_comm] using hlocal x y hx hy⟩⟩
      have hpair := scaledLocalHolderSpace_pair_bound α w
        (costaPhysicalHoleWeight_pos hHM ε hε) target pair
      have hread : scaledLocalHolderToContinuous α w
          (costaPhysicalHoleWeight_pos hHM ε hε) target =
            costaWeightedHoleJacobiContinuousOperator hHM ε hε α u := by
        change costaPhysicalHoleHolderTargetToContinuous hHM ε hε α target = J
        exact costaWeightedHoleJacobi_read hHM ε hε hερ α hα u
      rw [hread] at hpair
      have htargetSemi : ‖target.val.2‖ ≤ ‖target‖ := by
        change ‖target.val.2‖ ≤ max ‖target.val.1‖ ‖target.val.2‖
        exact le_max_right _ _
      have hpair' : w (carrier x) ^ (1 + exponent) *
          ‖J (carrier x) - J (carrier y)‖ ≤
          ‖target‖ * dist (carrier x) (carrier y) ^ exponent := by
        simpa [pair, exponent] using
          (hpair.trans (mul_le_mul_of_nonneg_right htargetSemi
            (Real.rpow_nonneg dist_nonneg _)))
      have hεpair : ε ^ (1 + exponent) *
          ‖J (carrier x) - J (carrier y)‖ ≤
          ‖target‖ * dist (carrier x) (carrier y) ^ exponent := by
        exact (mul_le_mul_of_nonneg_right (hpowWeight (carrier x))
          (norm_nonneg _)).trans hpair'
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hε _)).2
      simpa only [mul_comm] using hεpair
  have hsourceDist (x y : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare)
      (hy : y ∈ costaGTOuterHalfSquare) :
      dist (scale * J (carrier x)) (scale * J (carrier y)) ≤
        (((1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ exponent) * ‖target‖) *
          dist x y ^ exponent := by
    have hmap := hchart.dist_le_mul x hx y hy
    rw [hchartCoe] at hmap
    have hdistPow : dist (carrier x) (carrier y) ^ exponent ≤
        (chartScale * dist x y) ^ exponent :=
      Real.rpow_le_rpow (dist_nonneg) hmap α.coe_nonneg
    have hdistPow' : (chartScale * dist x y) ^ exponent =
        chartScale ^ exponent * dist x y ^ exponent :=
      Real.mul_rpow hchartNonneg (dist_nonneg)
    have hweightε : 0 < ε ^ (1 + exponent) := Real.rpow_pos_of_pos hε _
    have hscaleFormula : scale = (ρ * ‖deriv γ t₀‖) ^ 2 * ε / Real.pi ^ 2 := by
      dsimp [scale]
      field_simp [ne_of_gt hε, ne_of_gt Real.pi_pos]
    have hchartPower : chartScale ^ exponent =
        ε ^ exponent * (12 * ρ / Real.pi) ^ exponent := by
      dsimp [chartScale]
      rw [show 12 * ε * ρ / Real.pi = ε * (12 * ρ / Real.pi) by ring,
        Real.mul_rpow hε.le (by positivity)]
    have hpowAdd : ε ^ (1 + exponent) = ε * ε ^ exponent := by
      rw [Real.rpow_add hε, Real.rpow_one]
    have hgeom : (ρ * ‖deriv γ t₀‖) ^ 2 ≤ 1 / 16 := by
      have hv : 0 ≤ ρ * ‖deriv γ t₀‖ := mul_nonneg hρ.le (norm_nonneg _)
      have hvle : ρ * ‖deriv γ t₀‖ ≤ 1 / 4 := by
        calc
          ρ * ‖deriv γ t₀‖ ≤ (1 / 8) * 2 :=
            mul_le_mul hρle hspeed (by norm_num) (by positivity)
          _ = 1 / 4 := by norm_num
      nlinarith [sq_nonneg (1 / 4 - ρ * ‖deriv γ t₀‖)]
    have hrhoPower : (12 * ρ / Real.pi) ^ exponent ≤ (3 / (2 * Real.pi)) ^ exponent := by
      apply Real.rpow_le_rpow (by positivity)
      · calc
          12 * ρ / Real.pi ≤ (3 / 2) / Real.pi :=
            div_le_div_of_nonneg_right (by nlinarith [hρle]) Real.pi_pos.le
          _ = 3 / (2 * Real.pi) := by ring
      · exact α.coe_nonneg
    have hscaleDist :
        |scale| * ((‖target‖ * dist (carrier x) (carrier y) ^ exponent) /
          (ε ^ (1 + exponent))) ≤
          (((1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ exponent) * ‖target‖) *
            dist x y ^ exponent := by
      have hquot :
          (‖target‖ * dist (carrier x) (carrier y) ^ exponent) /
              (ε ^ (1 + exponent)) ≤
            (‖target‖ * (chartScale * dist x y) ^ exponent) /
              (ε ^ (1 + exponent)) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hweightε)
        exact mul_le_mul_of_nonneg_left hdistPow hnormTarget
      have hfirst : (ρ * ‖deriv γ t₀‖) ^ 2 / Real.pi ^ 2 ≤
          1 / (16 * Real.pi ^ 2) := by
        calc
          (ρ * ‖deriv γ t₀‖) ^ 2 / Real.pi ^ 2 ≤ (1 / 16) / Real.pi ^ 2 :=
            div_le_div_of_nonneg_right hgeom (by positivity)
          _ = 1 / (16 * Real.pi ^ 2) := by ring
      have hcoefLe :
          ((ρ * ‖deriv γ t₀‖) ^ 2 / Real.pi ^ 2) *
              (12 * ρ / Real.pi) ^ exponent ≤
            (1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ exponent :=
        mul_le_mul hfirst hrhoPower (by positivity) (by positivity)
      have hfactor : 0 ≤ ‖target‖ * dist x y ^ exponent :=
        mul_nonneg hnormTarget (Real.rpow_nonneg dist_nonneg _)
      calc
        |scale| * ((‖target‖ * dist (carrier x) (carrier y) ^ exponent) /
            (ε ^ (1 + exponent))) ≤
          |scale| * ((‖target‖ * (chartScale * dist x y) ^ exponent) /
            (ε ^ (1 + exponent))) := mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
        _ = (((ρ * ‖deriv γ t₀‖) ^ 2 / Real.pi ^ 2) *
            (12 * ρ / Real.pi) ^ exponent) *
            (‖target‖ * dist x y ^ exponent) := by
          rw [abs_of_nonneg hscaleNonneg, hdistPow', hchartPower, hpowAdd, hscaleFormula]
          field_simp [ne_of_gt hε, ne_of_gt Real.pi_pos,
            ne_of_gt (Real.rpow_pos_of_pos hε exponent)]
        _ ≤ ((1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ exponent) *
            (‖target‖ * dist x y ^ exponent) := mul_le_mul_of_nonneg_right hcoefLe hfactor
        _ = _ := by ring
    have hdistSource :
        dist (scale * J (carrier x)) (scale * J (carrier y)) =
          |scale| * ‖J (carrier x) - J (carrier y)‖ := by
      rw [Real.dist_eq, show scale * J (carrier x) - scale * J (carrier y) =
        scale * (J (carrier x) - J (carrier y)) by ring, abs_mul]
      rw [Real.norm_eq_abs]
    calc
      dist (scale * J (carrier x)) (scale * J (carrier y)) =
          |scale| * ‖J (carrier x) - J (carrier y)‖ := hdistSource
      _ ≤ |scale| * ((‖target‖ * dist (carrier x) (carrier y) ^ exponent) /
          (ε ^ (1 + exponent))) :=
        mul_le_mul_of_nonneg_left (hJdistance x y hx hy) (abs_nonneg _)
      _ ≤ (((1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ exponent) *
          ‖target‖) * dist x y ^ exponent := hscaleDist
  have hsourceDef (x : CostaGTPlane) :
      costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u x = scale * J (carrier x) := rfl
  have hbound := hsourceDist p q hp hq
  simpa only [hsourceDef p, hsourceDef q, target, exponent] using hbound

/-- The metric estimate above is stated as a Holder bound on the full closed
GT half-square, with its uniform coefficient in the standard Mathlib form. -/
theorem costaGTActualJacobiEquationSource_weightedTarget_holderOn
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    HolderOnWith
      (Real.toNNReal (((1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ (α : ℝ)) *
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖))
      α
      (costaGTActualJacobiEquationSource hHM ε ρ δ hε hρ hδ hρeq hδsmall
        γ t₀ c hclosed α u)
      costaGTOuterHalfSquare := by
  let C : ℝ := ((1 / (16 * Real.pi ^ 2)) * (3 / (2 * Real.pi)) ^ (α : ℝ)) *
    ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro p hp q hq
  rw [edist_dist, edist_dist, ENNReal.ofNNReal_toNNReal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) α.coe_nonneg,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal
    (by
      simpa only [C] using
        costaGTActualJacobiEquationSource_weightedTarget_dist_bound hHM ε ρ δ
          hε hρ hρle hδ hρeq hδsmall hερ γ t₀ c hspeed hgraphSlope hclosed
          α hα u p q hp hq)

end SteklovLean.Costa
