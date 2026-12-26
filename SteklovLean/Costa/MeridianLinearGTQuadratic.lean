module

public import SteklovLean.Costa.MeridianJacobiResidualQuadratic
public import SteklovLean.Costa.MeridianLinearGTProblem
public import SteklovLean.Costa.MeridianRobinZSolution

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

theorem costa_data_sum_absorb (a b c d x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    a*x + b*y + c*z + d*z ≤ (a+b+c+d+1)*(x+y+z) := by
  have hx' : x ≤ x+y+z := by linarith
  have hy' : y ≤ x+y+z := by linarith
  have hz' : z ≤ x+y+z := by linarith
  have h1 := mul_le_mul_of_nonneg_left hx' ha
  have h2 := mul_le_mul_of_nonneg_left hy' hb
  have h3 := mul_le_mul_of_nonneg_left hz' hc
  have h4 := mul_le_mul_of_nonneg_left hz' hd
  calc
    _ ≤ a*(x+y+z) + b*(x+y+z) + c*(x+y+z) + d*(x+y+z) :=
      add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = (a+b+c+d)*(x+y+z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- Corrected oblique Schauder estimate for the true linear Jacobi chart
problem, with boundary forcing and quadratic nonlinear Jacobi data. -/
theorem costaMeridian_linearGT_hessian_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (K : CostaGTFlatObliqueControls) (hK : K.alpha = α) (R : ℝ) (hR : 0 < R)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ A > 0,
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
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε α u t₀ K), R ≤ W.rho →
      (∀ x ∈ costaGTInnerHalfSquare, ‖W.problem.solutionGradient x‖ ≤
        A*(‖u.val.1‖+M*‖u‖^2+ε)) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ‖W.problem.solutionHessian x‖ ≤
        A*(‖u.val.1‖+M*‖u‖^2+ε)) ∧
      HolderOnWith (Real.toNNReal (A*(‖u.val.1‖+M*‖u‖^2+ε))) α
        W.problem.solutionHessian costaGTInnerHalfSquare := by
  obtain ⟨B,hB,C,hC,d,hd,hlinear⟩ :=
    costaMeridian_linearGTProblem_of_boundary_solution H D ha α hα hα1 K hK R hR
  obtain ⟨Kz,hKz,Bz,hBz,dz,hdz,hZ⟩ := costaMeridian_robinZ_bound_of_transported_solution H D ha α hα1.le
  obtain ⟨sj,hsj,M,hM,hJacobi⟩ := costaMeridian_jacobi_norm_quadratic_of_residual_equation H D ha α hα1.le
  let K' : CostaGTFlatObliqueControls := { K with
    obliqueLower := 1/24, obliqueLower_pos := by norm_num
    boundaryVectorBound := Real.toNNReal B, boundaryVectorHolder := Real.toNNReal B }
  obtain ⟨J,hJ,hestimate⟩ := O.apply K' (Real.toNNReal B) (Real.toNNReal B)
  let V : ℝ := 1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)*(3/(32*Real.pi))
  let T : ℝ := V + 1/(4*Real.pi^2) + 22*(Kz+Bz) + 3*C + 1
  let A : ℝ := (J : ℝ)*T + 1
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  let η := min sj 1
  let δ := min d (min dz (min sj 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨η,hη,δ,hδ,M,hM,A,hA,?_⟩
  intro ε hε he hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc t₀ W hRW
  have he' : ε < d ∧ ε < dz ∧ ε < sj ∧ ε < 1 := by simpa [δ,lt_min_iff] using he
  have hu' : ‖u‖ < sj ∧ ‖u‖ < 1 :=
    ⟨lt_of_lt_of_le hu (min_le_left _ _), lt_of_lt_of_le hu (min_le_right _ _)⟩
  obtain ⟨Q,hsol,hgrad,hhess,hsup,hss,hsh,hbs,hbd,hbh,hctrl⟩ :=
    hlinear ε hε he'.1 hr u t₀ W hRW hbc
  have hj := hJacobi ε hε he'.2.2.1 hcut
    (W.epsilon_robin.trans_le (costaWeightedRobinOperatorRadius_le H)) W.epsilon_target u hu'.1.le hres
  have hz := hZ ε hε he'.2.1 W.epsilon_robin hr u hbc
  have hε2u : ε^2*‖u‖ ≤ ε := by
    calc
      ε^2*‖u‖ ≤ ε^2*1 := mul_le_mul_of_nonneg_left hu'.2.le (sq_nonneg ε)
      _ ≤ ε := by nlinarith only [he'.2.2.2.le,hε.le, mul_nonneg hε.le (sub_nonneg.mpr he'.2.2.2.le)]
  have hz' : costaActualGTArticleRobinZData H ε hε W.epsilon_robin α
      (W.alpha_eq ▸ K.alpha_lt_one).le u ≤ (Kz+Bz)*ε := by
    have hh := mul_le_mul_of_nonneg_left hε2u hBz.le
    calc
      _ ≤ Kz*ε + Bz*ε^2*‖u‖ := hz
      _ = Kz*ε + Bz*(ε^2*‖u‖) := by ring
      _ ≤ Kz*ε + Bz*ε := add_le_add (le_refl _) hh
      _ = (Kz+Bz)*ε := by ring
  let N : ℝ := ‖u.val.1‖+M*‖u‖^2+ε
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hP := W.problem_data_sum_bound
  have hQdata : (costaActualGTFlatObliqueDataSize Q : ℝ) ≤
      (costaActualGTFlatObliqueDataSize W.problem : ℝ)+3*ε*C := by
    unfold costaActualGTFlatObliqueDataSize
    rw [hsup,hss,hsh,hbs,hbd,hbh]
    simp only [NNReal.coe_add,Real.coe_toNNReal _ (mul_nonneg hε.le hC.le)]
    nlinarith only [NNReal.coe_nonneg W.problem.boundarySup,
      NNReal.coe_nonneg W.problem.boundaryDerivativeSup,
      NNReal.coe_nonneg W.problem.boundaryDerivativeHolder]
  have hJcoef := mul_le_mul_of_nonneg_left hj (show 0 ≤ 1/(4*Real.pi^2) by positivity)
  have hZcoef := mul_le_mul_of_nonneg_left hz' (show (0:ℝ) ≤ 22 by norm_num)
  have hbound : (costaActualGTFlatObliqueDataSize Q : ℝ) ≤ T*N := by
    change (costaActualGTFlatObliqueDataSize W.problem : ℝ) ≤ V*‖u.val.1‖ +
      (1/(4*Real.pi^2))*‖costaWeightedHoleJacobi H ε hε W.epsilon_target α
        (W.alpha_eq ▸ K.alpha_lt_one).le u‖ + 22*(W.problem.boundarySup : ℝ) at hP
    rw [W.problem_boundary_sup_eq_robin_data] at hP
    have hstage : (costaActualGTFlatObliqueDataSize Q : ℝ) ≤
        V*‖u.val.1‖ + (1/(4*Real.pi^2))*(M*‖u‖^2) +
          (22*(Kz+Bz))*ε + (3*C)*ε := by
      calc
        _ ≤ (costaActualGTFlatObliqueDataSize W.problem : ℝ)+3*ε*C := hQdata
        _ ≤ (V*‖u.val.1‖ + (1/(4*Real.pi^2))*
            ‖costaWeightedHoleJacobi H ε hε W.epsilon_target α
              (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
            22*costaActualGTArticleRobinZData H ε hε W.epsilon_robin α
              (W.alpha_eq ▸ K.alpha_lt_one).le u) + 3*ε*C := add_le_add hP (le_refl _)
        _ ≤ (V*‖u.val.1‖ + (1/(4*Real.pi^2))*(M*‖u‖^2) +
            22*((Kz+Bz)*ε)) + 3*ε*C :=
          add_le_add (add_le_add (add_le_add (le_refl _) hJcoef) hZcoef) (le_refl _)
        _ = _ := by ring
    have hsum := costa_data_sum_absorb V (1/(4*Real.pi^2)) (22*(Kz+Bz)) (3*C)
      ‖u.val.1‖ (M*‖u‖^2) ε hV (by positivity) (by positivity) (by positivity)
      (norm_nonneg _) (by positivity) hε.le
    change (costaActualGTFlatObliqueDataSize Q : ℝ) ≤
      (V + 1/(4*Real.pi^2) + 22*(Kz+Bz) + 3*C + 1) *
        (‖u.val.1‖ + M*‖u‖^2 + ε)
    exact hstage.trans hsum

  have hJR : ((J * costaActualGTFlatObliqueDataSize Q : ℝ≥0) : ℝ) ≤ A*N := by
    have hh := mul_le_mul_of_nonneg_left hbound (NNReal.coe_nonneg J)
    dsimp only [A]
    simp only [NNReal.coe_mul]
    nlinarith only [hh,hN]
  have hJR' : J*costaActualGTFlatObliqueDataSize Q ≤ Real.toNNReal (A*N) := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (mul_nonneg hA.le hN)]
    exact hJR
  have hest := hestimate Q hctrl
  have hh := hest.2.mono_const hJR'
  rw [hhess,hK] at hh
  refine ⟨?_,?_,hh⟩
  · intro x hx
    have hx' := (hest.1 x hx).2.1
    rw [hgrad] at hx'
    exact hx'.trans hJR
  · intro x hx
    have hx' := (hest.1 x hx).2.2
    rw [hhess] at hx'
    exact hx'.trans hJR

end SteklovLean.Costa
