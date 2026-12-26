module

public import SteklovLean.Costa.MeridianCollarWeightedQuadraticLocal
public import SteklovLean.Costa.MeridianInteriorQuadraticPairs

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Global weighted pointwise and local pair estimates with constants
independent of the hole radius and with quadratic source data. -/
theorem costaMeridian_global_weightedHessian_quadratic_local_bounds
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ c : ℝ, 0 < c ∧ ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ B > 0,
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
      ∀ q : CostaPhysicalHoleCarrier ε,
      (costaPhysicalHoleWeight H ε q * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖ ≤
        B*(‖u.val.1‖+M*‖u‖^2+ε)) ∧
      (∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi)),
      p.val.1 = q →
      p.val.2.1 ∈ ball q (c*costaPhysicalHoleWeight H ε q) →
      p.val.2.2 ∈ ball q (c*costaPhysicalHoleWeight H ε q) →
      ‖localWeightedHolderDifference α
        (fun z => costaPhysicalHoleWeight H ε z ^ (1+(α : ℝ)))
        (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi))
        (costaActualGTPhysicalHessianCarrierField H ε hε α u) p‖ ≤
      B*(‖u.val.1‖+M*‖u‖^2+ε)) := by
  obtain ⟨cB,θ,hcB,hθ,hθ1,η,hη,δ,hδ,M₁,hM₁,A,hA,hboundary⟩ :=
    costaMeridian_actualLowWeightCollar_weightedHessian_quadratic_local_bounds H D ha α hα hα1 O
  obtain ⟨s,hs,M₂,hM₂,B,hB,hinterior⟩ :=
    costaMeridian_separatedInterior_hessian_quadratic_data H D ha α hα hα1 I θ hθ hθ1
  obtain ⟨sp,hsp,M₃,hM₃,C,hC,hinteriorPair⟩ :=
    costaMeridian_separatedInterior_weightedHessianPair_quadratic_data H D ha α hα hα1 I θ hθ hθ1
  let r := costaActualGTInteriorJacobiBallScaleOfWeightRatio H θ / 2
  have hr : 0 < r := by
    dsimp [r, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply div_pos _ (by norm_num)
    apply lt_min
    · dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos H]
    · positivity
  let c := min cB r
  have hc : 0 < c := lt_min hcB hr
  let M := max M₁ (max M₂ M₃)
  have hM : 0 ≤ M := le_trans hM₁ (le_max_left _ _)
  let K := max A (max B C)
  have hK : 0 < K := lt_of_lt_of_le hA (le_max_left _ _)
  let η' := min η (min s sp)
  have hη' : 0 < η' := lt_min hη (lt_min hs hsp)
  let δ' := min δ (min s sp)
  have hδ' : 0 < δ' := lt_min hδ (lt_min hs hsp)
  refine ⟨c,hc,η',hη',δ',hδ',M,hM,K,hK,?_⟩
  intro ε hε heps hatlas hcut hnormal hscale htarget
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu hres hbc q
  have he1 : ε < δ := lt_of_lt_of_le heps (min_le_left _ _)
  have he2 : ε < s := lt_of_lt_of_le heps (le_trans (min_le_right _ _) (min_le_left _ _))
  have he3 : ε < sp := lt_of_lt_of_le heps (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu1 : ‖u‖ < η := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u‖ ≤ s := (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_left _ _))).le
  have hu3 : ‖u‖ ≤ sp := (lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_right _ _))).le
  let N := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hm1 : M₁ ≤ M := le_max_left _ _
  have hm2 : M₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : M₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN1 : ‖u.val.1‖+M₁*‖u‖^2+ε ≤ N := by dsimp [N]; gcongr
  have hN2 : ‖u.val.1‖+M₂*‖u‖^2 ≤ N := by
    calc
      _ ≤ ‖u.val.1‖+M*‖u‖^2 := add_le_add (le_refl ‖u.val.1‖) (mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖u‖))
      _ ≤ N := le_add_of_nonneg_right hε.le
  have hN3 : ‖u.val.1‖+M₃*‖u‖^2 ≤ N := by
    calc
      _ ≤ ‖u.val.1‖+M*‖u‖^2 := add_le_add (le_refl ‖u.val.1‖) (mul_le_mul_of_nonneg_right hm3 (sq_nonneg ‖u‖))
      _ ≤ N := le_add_of_nonneg_right hε.le
  have hA' : A ≤ K := le_max_left _ _
  have hB' : B ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC' : C ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hw := (costaPhysicalHoleWeight_pos H ε hε q).le
  by_cases hlow : costaPhysicalHoleWeight H ε q ≤ (1+θ)*ε
  · obtain ⟨hp,hpair⟩ := hboundary ε hε he1 hatlas hcut u hu1 hres hbc q hlow
    constructor
    · exact hp.trans ((mul_le_mul_of_nonneg_left hN1 hA.le).trans (mul_le_mul_of_nonneg_right hA' hN))
    · intro p hpq hx hy
      have hcr : c ≤ cB := min_le_left _ _
      have hx' : p.val.2.1 ∈ ball q (cB*costaPhysicalHoleWeight H ε q) :=
        Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hcr hw) hx
      have hy' : p.val.2.2 ∈ ball q (cB*costaPhysicalHoleWeight H ε q) :=
        Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hcr hw) hy
      exact (hpair p hpq hx' hy').trans
        ((mul_le_mul_of_nonneg_left hN1 hA.le).trans (mul_le_mul_of_nonneg_right hA' hN))
  · have hhigh : (1+θ)*ε ≤ costaPhysicalHoleWeight H ε q := (lt_of_not_ge hlow).le
    have hp := (hinterior ε hε he2 hcut hnormal hscale htarget u hu2 hres q hhigh).1
    constructor
    · exact hp.trans ((mul_le_mul_of_nonneg_left hN2 hB.le).trans (mul_le_mul_of_nonneg_right hB' hN))
    · intro p hpq hx hy
      have hcr : c ≤ r := min_le_right _ _
      have hsball : ball q (c*costaPhysicalHoleWeight H ε q) ⊆
          ball q ((costaActualGTInteriorJacobiBallScaleOfWeightRatio H θ*costaPhysicalHoleWeight H ε q)/2) := by
        apply Metric.ball_subset_ball
        dsimp [r] at hcr
        nlinarith only [mul_le_mul_of_nonneg_right hcr hw]
      exact (hinteriorPair ε hε he3 hcut hnormal hscale htarget u hu3 hres q hhigh p hpq
          (hsball hx) (hsball hy)).trans
        ((mul_le_mul_of_nonneg_left hN3 hC.le).trans (mul_le_mul_of_nonneg_right hC' hN))

end SteklovLean.Costa
