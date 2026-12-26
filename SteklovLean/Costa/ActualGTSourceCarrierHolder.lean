module

public import SteklovLean.Costa.ActualGTSourceHolder

@[expose] public section

/-! Quantitative inverse control for the actual GT chart in the physical
quotient metric. The estimate retains the true tangent-normal frame and graph. -/

noncomputable section
set_option maxHeartbeats 8000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology ContDiff

theorem costaArticleGraphFrame_lower_bound
    (v : ℝ) (u n : ℂ) (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (horth : inner ℝ u n = 0) (hv : (1 / 2 : ℝ) ≤ v)
    (z : ℝ × ℝ) :
    (1 / 2 : ℝ) * ‖z‖ ≤
      ‖costaArticleGraphFrameLinearMap v u n z‖ := by
  let F := costaArticleGraphFrameLinearMap v u n
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  have hnn : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have horth' : inner ℝ n u = 0 := by
    rw [real_inner_comm]
    exact horth
  have hfirst : inner ℝ u (F z) = v * z.1 := by
    rw [costaArticleGraphFrameLinearMap_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, huu, horth]
    ring
  have hsecond : inner ℝ n (F z) = v * z.2 := by
    rw [costaArticleGraphFrameLinearMap_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth', hnn]
    ring
  have hb1 : |v * z.1| ≤ ‖F z‖ := by
    calc
      |v * z.1| = |inner ℝ u (F z)| := by rw [hfirst]
      _ ≤ ‖u‖ * ‖F z‖ := abs_real_inner_le_norm u (F z)
      _ = ‖F z‖ := by rw [hu]; norm_num
  have hb2 : |v * z.2| ≤ ‖F z‖ := by
    calc
      |v * z.2| = |inner ℝ n (F z)| := by rw [hsecond]
      _ ≤ ‖n‖ * ‖F z‖ := abs_real_inner_le_norm n (F z)
      _ = ‖F z‖ := by rw [hn]; norm_num
  have hvnonneg : 0 ≤ v := by linarith
  have hz1 : |z.1| ≤ 2 * ‖F z‖ := by
    rw [abs_mul, abs_of_nonneg hvnonneg] at hb1
    nlinarith [mul_le_mul_of_nonneg_right hv (abs_nonneg z.1)]
  have hz2 : |z.2| ≤ 2 * ‖F z‖ := by
    rw [abs_mul, abs_of_nonneg hvnonneg] at hb2
    nlinarith [mul_le_mul_of_nonneg_right hv (abs_nonneg z.2)]
  have hnorm : ‖z‖ = max |z.1| |z.2| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  rw [hnorm]
  have hmax := max_le hz1 hz2
  nlinarith

theorem costaGTOuterHalfSquare_dist_le
    (p q : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
    (hq : q ∈ costaGTOuterHalfSquare) : dist p q ≤ 1 / 16 := by
  rw [dist_eq_norm]
  apply (norm_prod_le_iff).2
  constructor
  · rw [Real.norm_eq_abs]
    rcases hp with ⟨hp₁, _⟩
    rcases hq with ⟨hq₁, _⟩
    change |p.1 - q.1| ≤ 1 / 16
    rw [abs_le]
    constructor <;> linarith [hp₁.1, hp₁.2, hq₁.1, hq₁.2]
  · rw [Real.norm_eq_abs]
    rcases hp with ⟨_, hp₂⟩
    rcases hq with ⟨_, hq₂⟩
    change |p.2 - q.2| ≤ 1 / 16
    rw [abs_le]
    constructor <;> linarith [hp₂.1, hp₂.2, hq₂.1, hq₂.2]

/-- The image of an actual GT half-square contains a uniform physical ball
around its boundary center. The radius is proportional to the true article
scale `epsilon * rho`; the proof uses the quotient metric, the actual
tangent-normal frame, and the below-graph side of the physical collar. -/
theorem costaGTPhysicalArticleCarrierMap_contains_boundary_ball
    (ε ρ δ : ℝ) (hε : 0 < ε)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x)) :
    ∀ q : CostaPhysicalHoleCarrier ε,
      dist q.val (costaTorusProjection
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane))) <
          ε * ρ / (128 * Real.pi) →
      ∃ p ∈ costaGTOuterHalfSquare,
        costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
          γ t₀ c hclosed p = q := by
  let A := costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
  let κ : ℝ := ε / Real.pi
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let frame : (ℝ × ℝ) →L[ℝ] ℂ := costaArticleGraphFrameLinearMap v u n
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hgraphLip : LipschitzOnWith 1 c.graphFunction
      (closedBall 0 (1 / 32 : ℝ)) := by
    have hdifferentiable : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
        DifferentiableAt ℝ c.graphFunction x := by
      intro x hx
      have hxTarget : x ∈ c.parameterChart.target :=
        c.target_uniform_radius (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
      exact (c.graph_smooth.contDiffAt
        (c.parameterChart.open_target.mem_nhds hxTarget)).differentiableAt (by simp)
    have hderivative : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
        ‖deriv c.graphFunction x‖₊ ≤ 1 := by
      intro x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact hgraphSlope x hx
    exact (convex_closedBall 0 (1 / 32 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
      hdifferentiable hderivative
  intro q hq
  have hqdist : dist q.val (costaTorusProjection (A 0)) <
      ε * ρ / (128 * Real.pi) := by
    simpa only [A] using hq
  obtain ⟨z, hzproj, hzdist⟩ :=
    costaTorusProjection_exists_lift_in_ball q.val (A 0) hqdist
  let w : ℂ := (Real.pi / ε) • (z - A 0)
  let coords : ℝ × ℝ := costaBoundaryProjectionVectorCoordinates γ t₀ w
  let x : ℝ := coords.1
  let r : ℝ := coords.2
  have hspeedpos : 0 < ‖deriv γ t₀‖ := by linarith
  have hframeCoords : frame coords = w := by
    rw [costaArticleGraphFrameLinearMap_apply]
    have hrec := costaBoundaryProjectionVectorCoordinates_reconstruct
      γ t₀ hspeedpos w
    simpa [coords, frame, v, u, n, smul_eq_mul, smul_smul,
      mul_comm, mul_left_comm, mul_assoc] using hrec.symm
  have hAformula (p : ℝ × ℝ) : A p = A 0 + κ • frame p := by
    change (omega + κ • γ t₀) + (κ • frame) p =
      ((omega + κ • γ t₀) + (κ • frame) 0) + κ • frame p
    simp
  have hAz : A (x, r) = z := by
    rw [hAformula, hframeCoords]
    change A 0 + κ • ((Real.pi / ε) • (z - A 0)) = z
    have hscalar : κ * (Real.pi / ε) = 1 := by
      dsimp [κ]
      field_simp [ne_of_gt hε]
    rw [smul_smul, hscalar, one_smul]
    abel
  have hframeLower (a : ℝ × ℝ) : (1 / 2 : ℝ) * ‖a‖ ≤ ‖frame a‖ := by
    simpa [frame, v, u, n] using
      costaArticleGraphFrame_lower_bound v u n c.tangent_direction_unit
        c.normal_direction_unit c.tangent_normal_orthogonal hspeed a
  have hcoordBound : ‖coords‖ < ρ / 64 := by
    have hraw : ‖z - A 0‖ < ε * ρ / (128 * Real.pi) := by
      simpa [dist_eq_norm, dist_comm] using hzdist
    have hw : ‖w‖ < ρ / 128 := by
      have hnorm : ‖w‖ = (Real.pi / ε) * ‖z - A 0‖ := by
        change ‖(Real.pi / ε : ℝ) • (z - A 0)‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hε)]
      rw [hnorm]
      calc
        (Real.pi / ε) * ‖z - A 0‖ <
            (Real.pi / ε) * (ε * ρ / (128 * Real.pi)) :=
          mul_lt_mul_of_pos_left hraw (div_pos Real.pi_pos hε)
        _ = ρ / 128 := by field_simp [ne_of_gt hε]
    have h := hframeLower coords
    rw [hframeCoords] at h
    nlinarith
  have hxBound : |x| < ρ / 64 := by
    have h := norm_fst_le coords
    dsimp [x]
    simpa [Real.norm_eq_abs] using h.trans_lt hcoordBound
  have hrBound : |r| < ρ / 64 := by
    have h := norm_snd_le coords
    dsimp [r]
    simpa [Real.norm_eq_abs] using h.trans_lt hcoordBound
  have hxball : x ∈ closedBall 0 (1 / 32 : ℝ) := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    simp only [sub_zero]
    exact le_of_lt (calc
      |x| < ρ / 64 := hxBound
      _ ≤ 1 / 32 := by nlinarith [hρle])
  have hgraph0 : c.graphFunction 0 = 0 :=
    CostaBoundaryProjectionFlatteningChart.graph_value_center γ t₀ c
  have hgraphBound : |c.graphFunction x| ≤ |x| := by
    have h := hgraphLip.dist_le_mul x hxball 0 (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      simp)
    simpa [Real.dist_eq, hgraph0] using h
  have hgap : |r - c.graphFunction x| ≤ ρ / 32 := by
    calc
      |r - c.graphFunction x| ≤ |r| + |c.graphFunction x| := abs_sub _ _
      _ ≤ ρ / 64 + |x| := add_le_add hrBound.le hgraphBound
      _ ≤ ρ / 32 := by nlinarith [hxBound]
  have hgapδ : |r - c.graphFunction x| ≤ δ := by
    apply le_trans hgap
    rw [hρeq]
    nlinarith [hδ]
  have hxIcc : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ) := by
    have hxabs : |x| ≤ 1 / 32 := by
      rw [Metric.mem_closedBall, Real.dist_eq] at hxball
      simpa [abs_le] using hxball
    exact abs_le.mp hxabs
  have hlevel : ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
      (A (x, r)) := by
    change ε ≤ costaInvariantTorusSaddleScale (costaTorusProjection (A (x, r)))
    rw [hAz, hzproj]
    exact q.property
  have hbelow : r ≤ c.graphFunction x := (hclosed x hxIcc r hgapδ).mp hlevel
  let p : CostaGTPlane := (x / ρ, (r - c.graphFunction x) / ρ)
  have hp : p ∈ costaGTOuterHalfSquare := by
    have hp₁ : |x / ρ| ≤ 1 / 32 := by
      rw [abs_div, abs_of_pos hρ]
      apply (div_le_iff₀ hρ).2
      nlinarith [hxBound]
    have hp₂ : |(r - c.graphFunction x) / ρ| ≤ 1 / 32 := by
      rw [abs_div, abs_of_pos hρ]
      apply (div_le_iff₀ hρ).2
      nlinarith [hgap]
    change p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32 : ℝ) ∧
      p.2 ∈ Icc (-(1 / 32 : ℝ)) 0
    constructor
    · exact abs_le.mp (by simpa [p] using hp₁)
    · constructor
      · exact (abs_le.mp (by simpa [p] using hp₂)).1
      · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbelow) hρ.le
  have hmap : costaGTPhysicalArticleMap γ t₀ ε ρ c p = A (x, r) := by
    have hp₁ : ρ * p.1 = x := by
      dsimp [p]
      field_simp [ne_of_gt hρ]
    have hp₂ : ρ * p.2 + c.graphFunction (ρ * p.1) = r := by
      rw [hp₁]
      dsimp [p]
      field_simp [ne_of_gt hρ]
      ring
    have hp₂' : ρ * p.2 + c.graphFunction x = r := by
      simpa only [hp₁] using hp₂
    change A (ρ * p.1, ρ * p.2 + c.graphFunction (ρ * p.1)) = A (x, r)
    rw [hp₁, hp₂']
  refine ⟨p, hp, ?_⟩
  apply Subtype.ext
  simp only [costaGTPhysicalArticleCarrierMap, dif_pos hp]
  rw [hmap, hAz, hzproj]

/-- The actual physical GT chart has a quantitative inverse-distance bound on
the closed reference square. The quotient metric agrees with the covering
metric here because the image diameter is below the lattice injectivity
radius. -/
theorem costaGTPhysicalArticleCarrierMap_antilipschitzOn
    (ε ρ δ : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hchartSpeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x)) :
    ∀ p ∈ costaGTOuterHalfSquare, ∀ q ∈ costaGTOuterHalfSquare,
      dist p q ≤ (4 * Real.pi / (ε * ρ)) *
        dist
          (costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
            γ t₀ c hclosed p)
          (costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
            γ t₀ c hclosed q) := by
  let carrier := costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
    γ t₀ c hclosed
  let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let frame : (ℝ × ℝ) →L[ℝ] ℂ := costaArticleGraphFrameLinearMap v u n
  let coords : CostaGTPlane → ℝ × ℝ := fun z =>
    (ρ * z.1, ρ * z.2 + c.graphFunction (ρ * z.1))
  have hgraphLip : LipschitzOnWith 1 c.graphFunction
      (closedBall 0 (1 / 32 : ℝ)) := by
    have hdifferentiable : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
        DifferentiableAt ℝ c.graphFunction x := by
      intro x hx
      have hxTarget : x ∈ c.parameterChart.target :=
        c.target_uniform_radius (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
      exact (c.graph_smooth.contDiffAt
        (c.parameterChart.open_target.mem_nhds hxTarget)).differentiableAt (by simp)
    have hderivative : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
        ‖deriv c.graphFunction x‖₊ ≤ 1 := by
      intro x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact hgraphSlope x hx
    exact (convex_closedBall 0 (1 / 32 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
      hdifferentiable hderivative
  have hcoordinates (p q : CostaGTPlane)
      (hp : p ∈ costaGTOuterHalfSquare) (hq : q ∈ costaGTOuterHalfSquare) :
      ‖p - q‖ ≤ (2 / ρ) * ‖coords p - coords q‖ := by
    have hp₁ : |p.1| ≤ 1 / 32 := abs_le.mpr hp.1
    have hq₁ : |q.1| ≤ 1 / 32 := abs_le.mpr hq.1
    have hscaledP : ρ * p.1 ∈ closedBall 0 (1 / 32 : ℝ) := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      simp only [sub_zero]
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hp₁ (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hscaledQ : ρ * q.1 ∈ closedBall 0 (1 / 32 : ℝ) := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      simp only [sub_zero]
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |q.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hq₁ (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hgraph : ‖c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)‖ ≤
        ρ * ‖p.1 - q.1‖ := by
      have h := hgraphLip.dist_le_mul (ρ * p.1) hscaledP
        (ρ * q.1) hscaledQ
      rw [dist_eq_norm, dist_eq_norm] at h
      have harg : ρ * p.1 - ρ * q.1 = ρ * (p.1 - q.1) := by ring
      simpa [harg, norm_mul, Real.norm_of_nonneg hρ.le] using h
    let N : ℝ := ‖coords p - coords q‖
    have hN : 0 ≤ N := norm_nonneg _
    have hxcoord : ρ * (p.1 - q.1) = (coords p - coords q).1 := by
      simp [coords]; ring
    have hycoord : ρ * (p.2 - q.2) = (coords p - coords q).2 -
        (c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)) := by
      simp [coords]; ring
    have hfirst : ρ * |p.1 - q.1| ≤ N := by
      have hf := norm_fst_le (coords p - coords q)
      change |(coords p - coords q).1| ≤ N at hf
      rw [← hxcoord, abs_mul, abs_of_pos hρ] at hf
      exact hf
    have hsecondCoord : |(coords p - coords q).2| ≤ N := by
      have hs := norm_snd_le (coords p - coords q)
      simpa [Real.norm_eq_abs] using hs
    have hgraphBound : ‖c.graphFunction (ρ * p.1) -
        c.graphFunction (ρ * q.1)‖ ≤ N := hgraph.trans hfirst
    have hsecond : ρ * |p.2 - q.2| ≤ 2 * N := by
      have hrewrite : |ρ * (p.2 - q.2)| =
          |(coords p - coords q).2 -
            (c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1))| := by
        exact congrArg abs hycoord
      calc
        ρ * |p.2 - q.2| = |ρ * (p.2 - q.2)| := by
          rw [abs_mul, abs_of_pos hρ]
        _ ≤ |(coords p - coords q).2| +
            |c.graphFunction (ρ * p.1) - c.graphFunction (ρ * q.1)| := by
          rw [hrewrite]
          exact abs_sub _ _
        _ ≤ N + N := add_le_add hsecondCoord (by simpa [Real.norm_eq_abs] using hgraphBound)
        _ = 2 * N := by ring
    apply (norm_prod_le_iff).2
    constructor
    · rw [Real.norm_eq_abs]
      have hmul : ρ * |p.1 - q.1| ≤ 2 * N := hfirst.trans (by nlinarith [hN])
      calc
        |p.1 - q.1| = (ρ * |p.1 - q.1|) * ρ⁻¹ := by
          field_simp [ne_of_gt hρ]
        _ ≤ (2 * N) * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hρ.le)
        _ = (2 / ρ) * N := by ring
    · rw [Real.norm_eq_abs]
      calc
        |p.2 - q.2| = (ρ * |p.2 - q.2|) * ρ⁻¹ := by
          field_simp [ne_of_gt hρ]
        _ ≤ (2 * N) * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right hsecond (inv_nonneg.mpr hρ.le)
        _ = (2 / ρ) * N := by ring
  have hu : ‖u‖ = 1 := c.tangent_direction_unit
  have hn : ‖n‖ = 1 := c.normal_direction_unit
  have horth : inner ℝ u n = 0 := c.tangent_normal_orthogonal
  have hframeLower (z : ℝ × ℝ) : (1 / 2 : ℝ) * ‖z‖ ≤ ‖frame z‖ := by
    simpa [frame, v, u, n] using costaArticleGraphFrame_lower_bound v u n hu hn horth hspeed z
  have hmapFormula (p : CostaGTPlane) :
      ψ p = omega + (ε / Real.pi) • γ t₀ +
        (ε / Real.pi) • frame (coords p) := by
    simp only [ψ, costaGTPhysicalArticleMap, costaArticleGraphAffineMap,
      costaArticleGraphFrameLinearMap, coords, frame, v, u, n]
    rfl
  have hmapDifference (p q : CostaGTPlane) : ψ p - ψ q =
      (ε / Real.pi) • frame (coords p - coords q) := by
    rw [hmapFormula p, hmapFormula q]
    calc
      _ = (ε / Real.pi) • frame (coords p) -
          (ε / Real.pi) • frame (coords q) := by abel
      _ = (ε / Real.pi) • (frame (coords p) - frame (coords q)) := by rw [← smul_sub]
      _ = _ := by rw [← map_sub]
  intro p hp q hq
  have hrawLip := costaGTPhysicalArticleMap_lipschitzOn_scaled
    ε ρ hε hρ hρle γ t₀ c hchartSpeed hgraphSlope
  have hrawDistance : dist (ψ p) (ψ q) ≤
      (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) * dist p q := by
    simpa only [ψ] using hrawLip.dist_le_mul p hp q hq
  have hrawScale : (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) =
      12 * ε * ρ / Real.pi := by
    apply Real.coe_toNNReal
    positivity
  have hrawSmall : dist (ψ p) (ψ q) ≤ 1 / 2 := by
    calc
      dist (ψ p) (ψ q) ≤
          (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) * dist p q := hrawDistance
      _ = (12 * ε * ρ / Real.pi) * dist p q := by rw [hrawScale]
      _ ≤ (12 * ε * ρ / Real.pi) * (1 / 16) :=
          mul_le_mul_of_nonneg_left (costaGTOuterHalfSquare_dist_le p q hp hq) (by positivity)
      _ = 3 * ε * ρ / (4 * Real.pi) := by ring
      _ ≤ 3 / (32 * Real.pi) := by
          calc
            3 * ε * ρ / (4 * Real.pi) ≤ 3 * (1 / 8) / (4 * Real.pi) := by
              apply div_le_div_of_nonneg_right
              · have heρ : ε * ρ ≤ 1 / 8 :=
                  calc
                    ε * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hεle hρ.le
                    _ = ρ := by ring
                    _ ≤ 1 / 8 := hρle
                nlinarith [heρ]
              · positivity
            _ = 3 / (32 * Real.pi) := by ring
      _ ≤ 1 / 2 := by
          apply (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * Real.pi)).2
          nlinarith [Real.pi_gt_three]
  have hrawNorm : ‖ψ p - ψ q‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hrawSmall
  have hquotient : dist (costaTorusProjection (ψ p))
      (costaTorusProjection (ψ q)) = dist (ψ p) (ψ q) :=
    costaTorusProjection_dist_eq_of_norm_sub_le hrawNorm
  have hcarrier : dist (carrier p) (carrier q) = dist (ψ p) (ψ q) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dif_pos hp, dif_pos hq,
      Subtype.dist_eq]
    exact hquotient
  have hcoordinateFrame :
      ‖coords p - coords q‖ ≤ 2 * ‖frame (coords p - coords q)‖ := by
    have h := hframeLower (coords p - coords q)
    nlinarith
  have hmapNorm : dist (ψ p) (ψ q) =
      (ε / Real.pi) * ‖frame (coords p - coords q)‖ := by
    rw [dist_eq_norm, hmapDifference, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε Real.pi_pos)]
  have hcoordsBound : ‖p - q‖ ≤
      (4 / ρ) * ‖frame (coords p - coords q)‖ := by
    calc
      ‖p - q‖ ≤ (2 / ρ) * ‖coords p - coords q‖ := hcoordinates p q hp hq
      _ ≤ (2 / ρ) * (2 * ‖frame (coords p - coords q)‖) :=
        mul_le_mul_of_nonneg_left hcoordinateFrame (by positivity)
      _ = _ := by ring
  rw [hcarrier, hmapNorm]
  calc
    dist p q = ‖p - q‖ := by rw [dist_eq_norm]
    _ ≤ (4 / ρ) * ‖frame (coords p - coords q)‖ := hcoordsBound
    _ = (4 * Real.pi / (ε * ρ)) *
        ((ε / Real.pi) * ‖frame (coords p - coords q)‖) := by
          field_simp [ne_of_gt hε, ne_of_gt hρ]


end SteklovLean.Costa
