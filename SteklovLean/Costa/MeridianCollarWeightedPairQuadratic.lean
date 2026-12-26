module

public import SteklovLean.Costa.MeridianCollarWeightedPairQuadraticScaled
public import SteklovLean.Costa.MeridianCollarWeightedPairUniform

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Uniform weighted Hessian-pair estimate in the low-weight collar, with a
constant independent of the hole radius and quadratic source data. -/
theorem costaMeridian_actualLowWeightCollar_weightedHessianPair_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ ρ c θ : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < θ ∧ ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ B > 0,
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
      ∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi)),
      p.val.1 = q →
      p.val.2.1 ∈ ball q (c*costaPhysicalHoleWeight H ε q) →
      p.val.2.2 ∈ ball q (c*costaPhysicalHoleWeight H ε q) →
      ‖localWeightedHolderDifference α
        (fun z => costaPhysicalHoleWeight H ε z ^ (1+(α : ℝ)))
        (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi))
        (costaActualGTPhysicalHessianCarrierField H ε hε α u) p‖ ≤
      B*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨ρ,c,θ,hρ,hc,hθ,η,hη,δ,hδ,M,hM,B,hB,hpair⟩ :=
    costaMeridian_actualLowWeightCollar_weightedHessianPair_quadratic_data_scaled H D ha α hα hα1 O
  let C : ℝ := B*((1+θ)^(1+(α:ℝ))*(4*Real.pi/ρ)^(α:ℝ)/ρ^2)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ρ,c,θ,hρ,hc,hθ,η,hη,δ,hδ,M,hM,C,hC,?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc q hq p hp hx hy
  have h := hpair ε hε heps hr hcut u hu hres hbc q hq p hp hx hy
  have hw : 0 ≤ costaPhysicalHoleWeight H ε q := (costaPhysicalHoleWeight_pos H ε hε q).le
  have hd : 0 ≤ ‖u.val.1‖+M*‖u‖^2+ε := by positivity
  have hBd : 0 ≤ B*(‖u.val.1‖+M*‖u‖^2+ε) := mul_nonneg hB.le hd
  have hD : 0 ≤ 4*Real.pi/(ε*ρ) := by positivity
  have hinner :
      ((Real.toNNReal (B*(‖u.val.1‖+M*‖u‖^2+ε)) *
        (Real.toNNReal (4*Real.pi/(ε*ρ)))^(α : ℝ) : ℝ≥0) : ℝ) =
        B*(‖u.val.1‖+M*‖u‖^2+ε)*(4*Real.pi/(ε*ρ))^(α:ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ hBd,
      Real.coe_toNNReal _ hD]
  have hcoef : 0 ≤ ‖(ε*ρ^2)⁻¹‖ *
      ((Real.toNNReal (B*(‖u.val.1‖+M*‖u‖^2+ε)) *
        (Real.toNNReal (4*Real.pi/(ε*ρ)))^(α : ℝ) : ℝ≥0) : ℝ) := by positivity
  rw [Real.coe_toNNReal _ hcoef, hinner] at h
  have hcancel := costaMeridian_weightedCollar_scale_cancellation ε ρ θ
    (costaPhysicalHoleWeight H ε q) B (‖u.val.1‖+M*‖u‖^2+ε) α hε hρ hθ.le hw hq hB.le hd
  have hfinal : B*(‖u.val.1‖+M*‖u‖^2+ε) * ((1+θ)^(1+(α:ℝ))*(4*Real.pi/ρ)^(α:ℝ)/ρ^2) ≤
      C*(‖u.val.1‖+M*‖u‖^2+ε) := by
    change B*(‖u.val.1‖+M*‖u‖^2+ε) * ((1+θ)^(1+(α:ℝ))*(4*Real.pi/ρ)^(α:ℝ)/ρ^2) ≤
      (B*((1+θ)^(1+(α:ℝ))*(4*Real.pi/ρ)^(α:ℝ)/ρ^2)+1)*(‖u.val.1‖+M*‖u‖^2+ε)
    calc
      _ = (B*((1+θ)^(1+(α:ℝ))*(4*Real.pi/ρ)^(α:ℝ)/ρ^2))*(‖u.val.1‖+M*‖u‖^2+ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd
  exact h.trans (hcancel.trans hfinal)

end SteklovLean.Costa
