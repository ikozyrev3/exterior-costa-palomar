module

public import SteklovLean.Costa.ActualGTArticlePairGluing
public import SteklovLean.Costa.MeridianGlobalQuadraticLocal

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Global weighted pointwise and article-pair Hessian estimates with
quadratic source data and constants independent of the hole radius. -/
theorem costaMeridian_global_weightedHessian_quadratic_article_bounds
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
      (∀ q : CostaPhysicalHoleCarrier ε,
        costaPhysicalHoleWeight H ε q * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u q‖ ≤
          B*(‖u.val.1‖+M*‖u‖^2+ε)) ∧
      (∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi)),
        ‖localWeightedHolderDifference α
          (fun z => costaPhysicalHoleWeight H ε z ^ (1+(α : ℝ)))
          (fun z => costaPhysicalHoleWeight H ε z / (8*Real.pi))
          (costaActualGTPhysicalHessianCarrierField H ε hε α u) p‖ ≤
          B*(‖u.val.1‖+M*‖u‖^2+ε)) := by
  obtain ⟨c,hc,η,hη,δ,hδ,M,hM,B,hB,hlocal⟩ :=
    costaMeridian_global_weightedHessian_quadratic_local_bounds H D ha α hα hα1 O I
  let c' := min c (1/(8*Real.pi))
  have hc' : 0 < c' := by dsimp [c']; positivity
  let T : ℝ := max (1*2^(1+(α:ℝ))) (4*(2/c')^(α:ℝ))
  let A : ℝ := (T+1)*B
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨η,hη,δ,hδ,M,hM,A,hA,?_⟩
  intro ε hε heps hatlas hcut hnormal hscale htarget
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu hres hbc
  let w := costaPhysicalHoleWeight H ε
  let F := costaActualGTPhysicalHessianCarrierField H ε hε α u
  let N := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hBN : 0 ≤ B*N := mul_nonneg hB.le hN
  have hpoint : ∀ q, w q * ‖F q‖ ≤ B*N := by
    intro q
    exact (hlocal ε hε heps hatlas hcut hnormal hscale htarget u hu hres hbc q).1
  have hraw : ∀ q x y, x ∈ ball q (c'*w q) → y ∈ ball q (c'*w q) →
      ‖F x-F y‖ ≤ (1*(B*N)/w q^(1+(α:ℝ)))*dist x y^(α:ℝ) := by
    intro q x y hx hy
    by_cases hxy : x = y
    · subst y
      simp only [sub_self,norm_zero,one_mul]
      exact mul_nonneg (div_nonneg hBN (Real.rpow_nonneg (costaPhysicalHoleWeight_pos H ε hε q).le _))
        (Real.rpow_nonneg (by norm_num) _)
    have hw : 0 < w q := costaPhysicalHoleWeight_pos H ε hε q
    have hd : 0 < dist x y := dist_pos.mpr hxy
    have hwβ : 0 < w q^(1+(α:ℝ)) := Real.rpow_pos_of_pos hw _
    have hdα : 0 < dist x y^(α:ℝ) := Real.rpow_pos_of_pos hd _
    have hcarticle : c' ≤ 1/(8*Real.pi) := min_le_right _ _
    have hcbase : c' ≤ c := min_le_left _ _
    have hxA : dist x q < w q/(8*Real.pi) := by
      have hh := (Metric.mem_ball.mp hx).trans_le (mul_le_mul_of_nonneg_right hcarticle hw.le)
      convert hh using 1 <;> ring
    have hyA : dist y q < w q/(8*Real.pi) := by
      have hh := (Metric.mem_ball.mp hy).trans_le (mul_le_mul_of_nonneg_right hcarticle hw.le)
      convert hh using 1 <;> ring
    let p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun z => w z/(8*Real.pi)) := ⟨(q,x,y),hxy,hxA,hyA⟩
    have hx' : x ∈ ball q (c*w q) := Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hcbase hw.le) hx
    have hy' : y ∈ ball q (c*w q) := Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hcbase hw.le) hy
    have hp := (hlocal ε hε heps hatlas hcut hnormal hscale htarget u hu hres hbc q).2 p rfl hx' hy'
    have hp' : w q^(1+(α:ℝ))*‖F x-F y‖/dist x y^(α:ℝ) ≤ B*N := by
      rw [localWeightedHolderDifference_norm α (fun z => w z^(1+(α:ℝ)))
        (fun z => w z/(8*Real.pi)) (by intro z; exact Real.rpow_nonneg (costaPhysicalHoleWeight_pos H ε hε z).le _) ] at hp
      exact hp
    calc
      ‖F x-F y‖ = (w q^(1+(α:ℝ))*‖F x-F y‖/dist x y^(α:ℝ)) *
          (dist x y^(α:ℝ)/w q^(1+(α:ℝ))) := by field_simp
      _ ≤ (B*N)*(dist x y^(α:ℝ)/w q^(1+(α:ℝ))) :=
        mul_le_mul_of_nonneg_right hp' (div_nonneg hdα.le hwβ.le)
      _ = _ := by ring
  have hpairs := costaActualGT_local_weighted_hessian_holder_controls_article_pairs
    α w F c' 1 (B*N) hα hc' (by norm_num) hBN
    (fun q => costaPhysicalHoleWeight_pos H ε hε q)
    (by
      intro q x hx
      have hxval : dist x.val q.val < costaPhysicalHoleWeight H ε q / (8*Real.pi) := by
        simpa only [Subtype.dist_eq] using hx
      exact costaPhysicalHole_weight_le_two_of_article_holder_ball H ε hε q x
        (by simpa only [Metric.mem_ball, dist_comm] using hxval)) hpoint hraw
  constructor
  · intro q
    exact (hpoint q).trans (mul_le_mul_of_nonneg_right (by dsimp [A]; nlinarith) hN)
  · intro p
    have hh := hpairs p
    have hcoef : T*B ≤ A := by dsimp [A]; nlinarith
    exact hh.trans (by
      change T*(B*N) ≤ A*N
      nlinarith [mul_le_mul_of_nonneg_right hcoef hN])

end SteklovLean.Costa
