module

public import SteklovLean.Costa.MeridianCollarWeightedNormQuadratic
public import SteklovLean.Costa.MeridianCollarWeightedPairQuadratic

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
theorem costaMeridian_actualLowWeightCollar_weightedHessian_quadratic_local_bounds
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧ ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ B > 0,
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
      (costaPhysicalHoleWeight H ε q * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖ ≤
        B*(‖u.val.1‖+M*‖u‖^2+ε)) ∧
      (      ∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi)),
      p.val.1 = q →
      p.val.2.1 ∈ ball q (c*costaPhysicalHoleWeight H ε q) →
      p.val.2.2 ∈ ball q (c*costaPhysicalHoleWeight H ε q) →
      ‖localWeightedHolderDifference α
        (fun z => costaPhysicalHoleWeight H ε z ^ (1+(α : ℝ)))
        (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi))
        (costaActualGTPhysicalHessianCarrierField H ε hε α u) p‖ ≤
      B*(‖u.val.1‖+M*‖u‖^2+ε)) := by
  obtain ⟨θ₁,hθ₁,η₁,hη₁,δ₁,hδ₁,M₁,hM₁,A,hA,hnorm⟩ :=
    costaMeridian_actualLowWeightCollar_weightedHessian_norm_quadratic_data H D ha α hα hα1 O
  obtain ⟨ρ,c,θ₂,hρ,hc,hθ₂,η₂,hη₂,δ₂,hδ₂,M₂,hM₂,B,hB,hpair⟩ :=
    costaMeridian_actualLowWeightCollar_weightedHessianPair_quadratic_data H D ha α hα hα1 O
  let θ := min 1 (min θ₁ θ₂)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁' : θ ≤ θ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ₂' : θ ≤ θ₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨c,θ,hc,hθ,min_le_left _ _,min η₁ η₂,lt_min hη₁ hη₂,
    min δ₁ δ₂,lt_min hδ₁ hδ₂,max M₁ M₂,le_trans hM₁ (le_max_left _ _),
    max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc q hq
  have he1 : ε < δ₁ := lt_of_lt_of_le heps (min_le_left _ _)
  have he2 : ε < δ₂ := lt_of_lt_of_le heps (min_le_right _ _)
  have hu1 : ‖u‖ < η₁ := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u‖ < η₂ := lt_of_lt_of_le hu (min_le_right _ _)
  have hq1 : costaPhysicalHoleWeight H ε q ≤ (1+θ₁)*ε :=
    hq.trans (mul_le_mul_of_nonneg_right (by linarith [hθ₁']) hε.le)
  have hq2 : costaPhysicalHoleWeight H ε q ≤ (1+θ₂)*ε :=
    hq.trans (mul_le_mul_of_nonneg_right (by linarith [hθ₂']) hε.le)
  let N := ‖u.val.1‖+max M₁ M₂*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hN1 : ‖u.val.1‖+M₁*‖u‖^2+ε ≤ N := by dsimp [N]; gcongr; exact le_max_left _ _
  have hN2 : ‖u.val.1‖+M₂*‖u‖^2+ε ≤ N := by dsimp [N]; gcongr; exact le_max_right _ _
  constructor
  · exact (hnorm ε hε he1 hr hcut u hu1 hres hbc q hq1).trans
      ((mul_le_mul_of_nonneg_left hN1 hA.le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hN))
  · intro p hp hx hy
    exact (hpair ε hε he2 hr hcut u hu2 hres hbc q hq2 p hp hx hy).trans
      ((mul_le_mul_of_nonneg_left hN2 hB.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hN))

end SteklovLean.Costa
