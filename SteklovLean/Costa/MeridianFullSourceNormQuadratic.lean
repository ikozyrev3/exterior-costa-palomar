module

public import SteklovLean.Costa.MeridianGlobalGradientQuadratic
public import SteklovLean.Costa.MeridianGlobalQuadraticArticle

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Quadratic-data estimate for the complete actual weighted source norm,
conditional on the stated boundary and interior Schauder propositions. -/
theorem costaMeridian_source_norm_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ B > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      ∀ hnormal : ε < costaBoundaryNormalRadius H,
      ∀ hscale : ε < costaArticleScaleRadius H,
      ∀ htarget : ε < costaWeightedSourceValueHolderRadius H,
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
      ‖u‖ ≤ B*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨η₁,hη₁,δ₁,hδ₁,M₁,hM₁,A,hA,hgradient⟩ :=
    costaMeridian_global_gradient_quadratic_data H D ha α hα hα1 O I
  obtain ⟨η₂,hη₂,δ₂,hδ₂,M₂,hM₂,B,hB,hhessian⟩ :=
    costaMeridian_global_weightedHessian_quadratic_article_bounds H D ha α hα hα1 O I
  let M := max M₁ M₂
  let C := max 1 (max A B)
  have hM : 0 ≤ M := le_trans hM₁ (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_left _ _)
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,min δ₁ δ₂,lt_min hδ₁ hδ₂,M,hM,C,hC,?_⟩
  intro ε hε heps hatlas hcut hnormal hscale htarget
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu hres hbc
  have he1 : ε < δ₁ := lt_of_lt_of_le heps (min_le_left _ _)
  have he2 : ε < δ₂ := lt_of_lt_of_le heps (min_le_right _ _)
  have hu1 : ‖u‖ < η₁ := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u‖ < η₂ := lt_of_lt_of_le hu (min_le_right _ _)
  let N := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hN1 : ‖u.val.1‖+M₁*‖u‖^2+ε ≤ N := by dsimp [N]; gcongr; exact le_max_left _ _
  have hN2 : ‖u.val.1‖+M₂*‖u‖^2+ε ≤ N := by dsimp [N]; gcongr; exact le_max_right _ _
  have hA' : A ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB' : B ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hgrad := hgradient ε hε he1 hatlas hcut hnormal hscale htarget u hu1 hres hbc
  obtain ⟨hpoint,hpair⟩ := hhessian ε hε he2 hatlas hcut hnormal hscale htarget u hu2 hres hbc
  apply (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight H ε)
    (costaPhysicalHoleWeight_pos H ε hε) (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u (C*N) (mul_nonneg hC.le hN)).mpr
  refine ⟨?_,?_,?_,?_⟩
  · intro q
    have hvalue : ‖u.val.1‖ ≤ N := by
      dsimp [N]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hM (sq_nonneg ‖u‖))) (le_add_of_nonneg_right hε.le)
    have hCN : N ≤ C*N := by
      have hh := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (max A B)) hN
      simpa [C] using hh
    exact (u.val.1.norm_coe_le_norm q).trans (hvalue.trans hCN)
  · intro q
    exact (hgrad q).trans ((mul_le_mul_of_nonneg_left hN1 hA.le).trans
      (mul_le_mul_of_nonneg_right hA' hN))
  · intro q
    have hh := (hpoint q).trans ((mul_le_mul_of_nonneg_left hN2 hB.le).trans
      (mul_le_mul_of_nonneg_right hB' hN))
    simpa only [costaActualGTPhysicalHessianCarrierField] using hh
  · intro p
    have hh := (hpair p).trans ((mul_le_mul_of_nonneg_left hN2 hB.le).trans
      (mul_le_mul_of_nonneg_right hB' hN))
    have heq : costaActualGTPhysicalHessianCarrierField H ε hε α u =
        ⇑(scaledLocalHolderToContinuous α (costaPhysicalHoleWeight H ε)
          (costaPhysicalHoleWeight_pos H ε hε) u.val.2.2) := by
      funext q; rfl
    rw [heq] at hh
    exact hh

end SteklovLean.Costa
