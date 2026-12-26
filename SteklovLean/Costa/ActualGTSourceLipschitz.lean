module

public import SteklovLean.Costa.ActualGTSourceHolder

@[expose] public section

/-! Uniform first-derivative and Holder control of the actual normalized
Costa source on one fixed GT half-square. The estimate is measured by the
article source norm and is independent of the shrinking hole radius. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal ContDiff Topology

/-- The actual normalized source has a first-derivative bound on the open
flattened GT square. The factor `epsilon` in the physical chart cancels the
normalization `epsilon⁻¹`; the remaining constant is the genuine chart scale. -/
theorem costaActualGTWeightedSourceLocalSolution_fderiv_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
    ‖fderiv ℝ
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c) p‖ ≤
        (12 * ρ / Real.pi) * ‖u‖ := by
  let solution := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let G := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) f
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hψlip : LipschitzOnWith (Real.toNNReal (12 * ε * ρ / Real.pi))
      ψ costaGTOuterHalfSquare := by
    simpa only [ψ] using costaGTPhysicalArticleMap_lipschitzOn_scaled
      ε ρ hε hρ hρle γ t₀ c hspeed hgraphSlope
  have hpOuter : p ∈ costaGTOuterHalfSquare := interior_subset hp
  have houterNhd : costaGTOuterHalfSquare ∈ 𝓝 p :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hp) interior_subset
  have hψbound : ‖fderiv ℝ ψ p‖ ≤ Real.toNNReal (12 * ε * ρ / Real.pi) :=
    norm_fderiv_le_of_lipschitzOn ℝ houterNhd hψlip
  have hpX : ρ * p.1 ∈ c.parameterChart.target := by
    apply c.target_uniform_radius
    have hpabs : |p.1| ≤ 1 / 32 := by
      have hp' : p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := hpOuter.1
      exact abs_le.mpr hp'
    have hscaled : |ρ * p.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hpabs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hscaled
  let v : ℝ := ‖deriv γ t₀‖
  let tangent : ℂ := v⁻¹ • deriv γ t₀
  let normal : ℂ := Complex.I * tangent
  let frame : (ℝ × ℝ) →L[ℝ] ℂ := costaArticleGraphFrameLinearMap v tangent normal
  let A : (ℝ × ℝ) → ℂ := costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
  let coords : CostaGTPlane → ℝ × ℝ := fun q =>
    (ρ * q.1, ρ * q.2 + c.graphFunction (ρ * q.1))
  have hA : ContDiff ℝ ∞ A := by
    let K : (ℝ × ℝ) →L[ℝ] ℂ := (ε / Real.pi) • frame
    change ContDiff ℝ ∞ ((fun _ : ℝ × ℝ => omega + (ε / Real.pi) • γ t₀) +
      fun q => K q)
    exact contDiff_const.add K.contDiff
  have hcoordAt : ContDiffAt ℝ ∞ coords p := by
    have hxi : ContDiffAt ℝ ∞ (fun q : CostaGTPlane => ρ * q.1) p := by
      fun_prop
    have hgraph : ContDiffAt ℝ ∞ c.graphFunction (ρ * p.1) :=
      c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds hpX)
    have hgraphComp : ContDiffAt ℝ ∞ (fun q : CostaGTPlane =>
        c.graphFunction (ρ * q.1)) p := hgraph.comp p hxi
    have heta : ContDiffAt ℝ ∞
        (fun q : CostaGTPlane => ρ * q.2 + c.graphFunction (ρ * q.1)) p := by
      exact (ContDiffAt.add (by fun_prop) hgraphComp)
    change ContDiffAt ℝ ∞ (fun q : CostaGTPlane =>
      (ρ * q.1, ρ * q.2 + c.graphFunction (ρ * q.1))) p
    exact hxi.prodMk heta
  have hψAt : ContDiffAt ℝ ∞ ψ p := by
    change ContDiffAt ℝ ∞ (A ∘ coords) p
    exact hA.contDiffAt.comp p hcoordAt
  have hψderiv : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
    (hψAt.differentiableAt (by simp)).hasFDerivAt
  let z : costaPhysicalHoleInteriorLift ε := ⟨ψ p,
    costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq hδsmall
      γ t₀ c hinterior p hp⟩
  let q : CostaPhysicalHoleCarrier ε := costaPhysicalHoleInteriorReading ε z
  have hFderiv : HasFDerivAt G (u.val.2.1 q) (ψ p) := by
    dsimp [G, f, q, z]
    exact weightedOpenC2Graph_first_derivative α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u ⟨ψ p, by
        exact costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq hδsmall
          γ t₀ c hinterior p hp⟩
  have hvalue (r : CostaGTPlane) (hr : r ∈ costaGTOuterHalfSquareInterior) :
      solution r = ε⁻¹ * G (ψ r) := by
    change costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c r = _
    rw [costaActualGTWeightedSourceLocalSolution_eq_rescaledReadout
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hinterior r hr]
    simp only [costaPhysicalHoleRescaledJacobiReadout, G, ψ]
    rw [← costaGTPhysicalArticleMap_eq_rescaledCoordinate γ t₀ ε ρ c r]
  have heq : solution =ᶠ[𝓝 p] fun r => ε⁻¹ * G (ψ r) := by
    filter_upwards [isOpen_interior.mem_nhds hp] with r hr
    exact hvalue r hr
  have hderiv := (hFderiv.comp p hψderiv).const_mul ε⁻¹
  have hsolutionDeriv := hderiv.congr_of_eventuallyEq heq
  have hformula : fderiv ℝ solution p =
      ε⁻¹ • ((u.val.2.1 q).comp (fderiv ℝ ψ p)) := hsolutionDeriv.fderiv
  have hsourceGradient : ‖u.val.2.1 q‖ ≤ ‖u‖ := by
    have hnorm := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u ‖u‖ (norm_nonneg u)).mp le_rfl
    exact hnorm.2.1 q
  have hmapnorm : (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) =
      12 * ε * ρ / Real.pi := by
    apply Real.coe_toNNReal
    positivity
  have hεnorm : ‖ε⁻¹‖ = ε⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  rw [hformula, norm_smul, hεnorm]
  calc
    ε⁻¹ * ‖(u.val.2.1 q).comp (fderiv ℝ ψ p)‖ ≤
        ε⁻¹ * (‖u.val.2.1 q‖ * ‖fderiv ℝ ψ p‖) := by
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹ * (‖u‖ * (12 * ε * ρ / Real.pi)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hε.le)
          rw [hmapnorm] at hψbound
          exact mul_le_mul hsourceGradient hψbound (norm_nonneg _) (norm_nonneg _)
    _ = (12 * ρ / Real.pi) * ‖u‖ := by
          field_simp [ne_of_gt hε]

/-- Quantitative Holder control of the actual normalized solution on the
fixed GT square. Its constant is independent of epsilon and linear in the
article source norm. -/
theorem costaActualGTWeightedSourceLocalSolution_holderOnWith
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hspeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x)) :
    HolderOnWith (Real.toNNReal ((12 * ρ / Real.pi) * ‖u‖)) α
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
      costaGTOuterHalfSquare := by
  let solution := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  have hsolution : ContDiffOn ℝ 2 solution costaGTOuterHalfSquare := by
    simpa only [solution] using costaActualGTWeightedSource_contDiffOn
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior
  have hdiff : ∀ p ∈ costaGTOuterHalfSquareInterior, DifferentiableAt ℝ solution p := by
    intro p hp
    have hAt : ContDiffAt ℝ 2 solution p :=
      (hsolution.mono interior_subset p hp).contDiffAt (isOpen_interior.mem_nhds hp)
    exact hAt.differentiableAt (by norm_num)
  have hderivBound (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
      ‖fderiv ℝ solution p‖ ≤ (12 * ρ / Real.pi) * ‖u‖ :=
    costaActualGTWeightedSourceLocalSolution_fderiv_norm_le hHM ε hε α u γ t₀ ρ δ c
      hρ hδ hρeq hδsmall hspeed hgraphSlope hinterior p hp
  have hderivBoundNN (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
      ‖fderiv ℝ solution p‖₊ ≤ Real.toNNReal ((12 * ρ / Real.pi) * ‖u‖) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal]
    · exact hderivBound p hp
    · positivity
  have hLipInterior : LipschitzOnWith
      (Real.toNNReal ((12 * ρ / Real.pi) * ‖u‖)) solution
      costaGTOuterHalfSquareInterior :=
    costaGTOuterHalfSquare_convex.interior.lipschitzOnWith_of_nnnorm_fderiv_le
      hdiff hderivBoundNN
  have hcontinuous : ContinuousOn solution
      (closure costaGTOuterHalfSquareInterior) := by
    rw [costaGTOuterHalfSquareInterior_closure]
    exact contDiffOn_zero.mp (hsolution.of_le (by norm_num))
  have hLip := hLipInterior.closure hcontinuous
  rw [costaGTOuterHalfSquareInterior_closure] at hLip
  have hHolderOne : HolderOnWith
      (Real.toNNReal ((12 * ρ / Real.pi) * ‖u‖)) 1 solution costaGTOuterHalfSquare :=
    hLip.holderOnWith
  have hdiam : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare,
      edist x y ≤ ((1 : NNReal) : ENNReal) := by
    intro x hx y hy
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hy with ⟨hy₁, hy₂⟩
    have hdx : |x.1 - y.1| ≤ 1 / 16 := by
      have hxabs : |x.1| ≤ 1 / 32 := abs_le.mpr hx₁
      have hyabs : |y.1| ≤ 1 / 32 := abs_le.mpr hy₁
      calc
        |x.1 - y.1| ≤ |x.1| + |y.1| := by simpa using abs_sub_le x.1 0 y.1
        _ ≤ 1 / 16 := by linarith
    have hdy : |x.2 - y.2| ≤ 1 / 32 := by
      have hxlow : -(1 / 32 : ℝ) ≤ x.2 := hx₂.1
      have hxhigh : x.2 ≤ 0 := hx₂.2
      have hylow : -(1 / 32 : ℝ) ≤ y.2 := hy₂.1
      have hyhigh : y.2 ≤ 0 := hy₂.2
      rw [abs_le]
      constructor <;> linarith
    have hpair : ‖(x.1 - y.1, x.2 - y.2)‖ ≤
        |x.1 - y.1| + |x.2 - y.2| := by
      calc
        ‖(x.1 - y.1, x.2 - y.2)‖ =
            ‖(x.1 - y.1, 0) + (0, x.2 - y.2)‖ := by congr 1; ext <;> simp
        _ ≤ ‖(x.1 - y.1, 0)‖ + ‖(0, x.2 - y.2)‖ := norm_add_le _ _
        _ = |x.1 - y.1| + |x.2 - y.2| := by simp [Real.norm_eq_abs]
    have hdist : dist x y ≤ 1 := by
      rw [dist_eq_norm]
      change ‖(x.1 - y.1, x.2 - y.2)‖ ≤ 1
      linarith
    rw [edist_dist]
    simpa using ENNReal.ofReal_le_ofReal hdist
  have hHolder := HolderOnWith.of_le (D := 1) hdiam hHolderOne hα
  simpa using hHolder

end SteklovLean.Costa
