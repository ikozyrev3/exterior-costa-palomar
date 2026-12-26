module

public import SteklovLean.Costa.ActualGTInteriorGradient
public import SteklovLean.Costa.MeridianUniformBoundaryGradientQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Global physical source gradient bound with quadratic data, using the
corrected boundary and interior Schauder propositions. -/
theorem costaMeridian_global_gradient_quadratic_data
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
      ∀ q : CostaPhysicalHoleCarrier ε,
        ‖u.val.2.1 q‖ ≤ B*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨ρ,hρ,η,hη,δ,hδ,M₁,hM₁,A,hA,hboundary⟩ :=
    costaMeridian_actualBoundary_uniformGradient_quadratic_data H D ha α hα hα1 O
  let σ : ℝ := ρ/(1024*Real.pi)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨θ₀,ε₀,hθ₀,hε₀,hprox⟩ :=
    costaPhysicalHoleCarrier_near_boundary_of_weight_near_level H σ hσ
  let θ : ℝ := min θ₀ 1
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := min_le_right _ _
  obtain ⟨B,hB,hinterior⟩ :=
    costaActualGTInteriorChart_step1_gradient_bound I H α hα1.le hα hα1 θ hθ hθ1
  obtain ⟨s,hs,M₂,hM₂,hjac⟩ :=
    costaMeridian_jacobi_norm_quadratic_of_residual_equation H D ha α hα1.le
  let η' := min η s
  let δ' := min δ (min ε₀ s)
  let M := max M₁ M₂
  let C := max A B
  have hη' : 0 < η' := lt_min hη hs
  have hδ' : 0 < δ' := lt_min hδ (lt_min hε₀ hs)
  have hM : 0 ≤ M := le_trans hM₁ (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le hA (le_max_left _ _)
  refine ⟨η',hη',δ',hδ',M,hM,C,hC,?_⟩
  intro ε hε heps hatlas hcut hnormal hscale htarget
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu hres hbc q
  have he1 : ε < δ := lt_of_lt_of_le heps (min_le_left _ _)
  have he2 : ε < ε₀ := lt_of_lt_of_le heps (le_trans (min_le_right _ _) (min_le_left _ _))
  have he3 : ε < s := lt_of_lt_of_le heps (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu1 : ‖u‖ < η := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u‖ ≤ s := (lt_of_lt_of_le hu (min_le_right _ _)).le
  let N := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hN1 : ‖u.val.1‖+M₁*‖u‖^2+ε ≤ N := by dsimp [N]; gcongr; exact le_max_left _ _
  have hN2 : ‖u.val.1‖+M₂*‖u‖^2 ≤ N := by
    calc
      _ ≤ ‖u.val.1‖+M*‖u‖^2 := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖u‖))
      _ ≤ N := le_add_of_nonneg_right hε.le
  by_cases hlow : costaPhysicalHoleWeight H ε q ≤ (1+θ)*ε
  · have hlow' : costaPhysicalHoleWeight H ε q ≤ (1+θ₀)*ε :=
      hlow.trans (mul_le_mul_of_nonneg_right (by have := min_le_left θ₀ (1:ℝ); dsimp [θ]; linarith) hε.le)
    obtain ⟨p,hpfront,hqp⟩ := hprox ε hε he2 q hlow'
    have hpDomain : p ∈ costaPhysicalHoleDomain ε := by
      rw [← closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)]
      exact frontier_subset_closure hpfront
    let qB : CostaPhysicalHoleCarrier ε := ⟨p,hpDomain⟩
    have hqball : q ∈ ball qB (ε*ρ/(512*Real.pi)) := by
      apply Metric.mem_ball.mpr
      have hd : dist q qB < σ*ε := by change dist q.val p < σ*ε; exact hqp
      have hsmall : σ*ε ≤ ε*ρ/(512*Real.pi) := by
        calc
          σ*ε = (ε*ρ)/(1024*Real.pi) := by dsimp [σ]; ring
          _ ≤ ε*ρ/(512*Real.pi) :=
            div_le_div_of_nonneg_left (mul_nonneg hε.le hρ.le) (by positivity) (by nlinarith [Real.pi_pos])
      exact hd.trans_le hsmall
    have hb := hboundary ε hε he1 hatlas hcut u hu1 hres hbc qB hpfront q hqball
    exact hb.trans ((mul_le_mul_of_nonneg_left hN1 hA.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hN))
  · have hhigh : (1+θ)*ε ≤ costaPhysicalHoleWeight H ε q := (lt_of_not_ge hlow).le
    have hj := hjac ε hε he3 hcut hnormal htarget u hu2 hres
    have hi := hinterior ε hε hscale htarget u q hhigh
    have hdata : ‖u.val.1‖+‖costaWeightedHoleJacobi H ε hε htarget α hα1.le u‖ ≤ N :=
      (add_le_add (le_refl _) hj).trans hN2
    exact hi.trans ((mul_le_mul_of_nonneg_left hdata hB.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hN))

end SteklovLean.Costa
