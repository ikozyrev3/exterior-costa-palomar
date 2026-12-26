module

public import SteklovLean.Costa.ActualGTBoundaryHessianCover
public import SteklovLean.Costa.MeridianUniformCollarQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The actual weighted Hölder quotient for pairs contained in the low-weight
collar ball is controlled by the corrected conditional Schauder estimate and quadratic data. -/
theorem costaMeridian_actualLowWeightCollar_weightedHessianPair_quadratic_data_scaled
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
      (Real.toNNReal (‖(ε*ρ^2)⁻¹‖ *
        ((Real.toNNReal (B*(‖u.val.1‖+M*‖u‖^2+ε)) *
          (Real.toNNReal (4*Real.pi/(ε*ρ)))^(α : ℝ) : ℝ≥0) : ℝ)) : ℝ) *
        costaPhysicalHoleWeight H ε q ^ (1+(α : ℝ)) := by
  obtain ⟨ρ,c,θ,hρ,hc,hθ,η,hη,δ,hδ,M,hM,A,hA,B,hB,hcollar⟩ :=
    costaMeridian_actualLowWeightCollar_uniformHessian_quadratic_data H D ha α hα hα1 O
  refine ⟨ρ,c,θ,hρ,hc,hθ,η,hη,δ,hδ,M,hM,B,hB,?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc q hq p hp hx hy
  have hh := (hcollar ε hε heps hr hcut u hu hres hbc q hq).2
  let S := ball q (c*costaPhysicalHoleWeight H ε q)
  let F := costaActualGTPhysicalHessianCarrierField H ε hε α u
  let L : ℝ≥0 := Real.toNNReal (B*(‖u.val.1‖+M*‖u‖^2+ε)) *
    (Real.toNNReal (4*Real.pi/(ε*ρ)))^(α : ℝ)
  have ht : ε*ρ^2 ≠ 0 := ne_of_gt (mul_pos hε (sq_pos_of_pos hρ))
  have hz : HolderOnWith 0 α (fun _ : CostaPhysicalHoleCarrier ε => (0 : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) S := by
    intro x hx y hy
    simp
  have hscaled := costa_holderOnWith_smul_sub S α L 0 (ε*ρ^2)⁻¹
    (fun x => (ε*ρ^2) • F x) (fun _ => 0) hh hz
  have hraw : HolderOnWith (Real.toNNReal (‖(ε*ρ^2)⁻¹‖ * (L : ℝ))) α F S := by
    simpa only [sub_zero, smul_smul, inv_mul_cancel₀ ht, one_smul, NNReal.coe_zero,
      add_zero] using hscaled
  exact costaActualGTPhysicalHessian_holder_ball_controls_weighted_pair H ε hε α u q c
    (Real.toNNReal (‖(ε*ρ^2)⁻¹‖ * (L : ℝ))) hraw p hp hx hy

end SteklovLean.Costa
