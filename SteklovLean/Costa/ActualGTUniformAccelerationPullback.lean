module

public import SteklovLean.Costa.ActualGTCompositionHolder
public import SteklovLean.Costa.ActualGTCompositionHolderProducts
public import SteklovLean.Costa.ActualGTUniformProblemFamily

@[expose] public section

/-! Hölder control of the gradient-times-chart-acceleration factor in the
physical Hessian reconstruction, using the actual Costa chart family. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal ContDiff

theorem costaGTInnerHalfSquare_dist_le_acceleration
    (p q : CostaGTPlane) (hp : p ∈ costaGTInnerHalfSquare)
    (hq : q ∈ costaGTInnerHalfSquare) : dist p q ≤ 1 / 32 := by
  rw [dist_eq_norm]
  apply (norm_prod_le_iff).2
  constructor
  · rw [Real.norm_eq_abs]
    rcases hp with ⟨hp₁, hp₂⟩
    rcases hq with ⟨hq₁, hq₂⟩
    change |p.1 - q.1| ≤ 1 / 32
    rw [abs_le]
    constructor <;> linarith [hp₁.1, hp₁.2, hq₁.1, hq₁.2]
  · rw [Real.norm_eq_abs]
    rcases hp with ⟨hp₁, hp₂⟩
    rcases hq with ⟨hq₁, hq₂⟩
    change |p.2 - q.2| ≤ 1 / 32
    rw [abs_le]
    constructor <;> linarith [hp₂.1, hp₂.2, hq₂.1, hq₂.2]

/-- The bilinear field representing the normalized flat-gradient contribution
to the physical chart-acceleration term. -/
def costaActualGTAccelerationPullbackField
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K)
    (B : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane) :
    CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
  fun p => ContinuousLinearMap.compContinuousMultilinearMap
    ((costaGTClosedSquareGradient
      (costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u
        W.gamma t₀ W.rho W.chart) p).comp (B p))
    ((iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart) p)
      |>.compContinuousLinearMap (fun _ => B p))

/-- The explicit Hölder constant for the chart-acceleration contribution.
Every term is computed from the actual chart geometry and the six data terms
in the flat GT problem. -/
noncomputable def costaActualGTAccelerationPullbackHolderConstant
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) : ℝ≥0 := by
  let R : ℝ≥0 := W.problem.solutionSup + W.problem.sourceSup +
    W.problem.sourceHolder + W.problem.boundarySup +
    W.problem.boundaryDerivativeSup + W.problem.boundaryDerivativeHolder
  let M_G : ℝ≥0 := C * R
  let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * W.rho))
  let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
  let M_Q : ℝ≥0 := Real.toNNReal ((128 / Real.pi) * ε * W.rho ^ 2)
  let K_Q : ℝ≥0 := Real.toNNReal ((4 / Real.pi) * ε) *
    (32 * W.curve_third_derivative_bound_constant + 4608) *
    (Real.toNNReal W.rho) ^ 2 * (Real.toNNReal W.rho) ^ (α : ℝ)
  let M_L : ℝ≥0 := (C * R) * M_B
  let K_L : ℝ≥0 := Real.toNNReal
    (((M_G : ℝ) * (M_B : ℝ)) + ((C * R : ℝ≥0) : ℝ) * (K_B : ℝ))
  let M_A : ℝ≥0 := M_Q * M_B ^ 2
  let K_A : ℝ≥0 := Real.toNNReal
    (((K_Q : ℝ) * (M_B : ℝ) ^ 2) +
      (M_Q : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))
  exact Real.toNNReal (((K_L : ℝ) * (M_A : ℝ) + (M_L : ℝ) * (K_A : ℝ)))

/-- Pointwise majorant for the actual chart-acceleration term in the physical
Hessian reconstruction. It combines the derived normalized GT-gradient
bound, inverse-chart differential bound, and chart second-derivative bound. -/
noncomputable def costaActualGTAccelerationPullbackPointwiseBound
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K) : ℝ≥0 := by
  let R : ℝ≥0 := costaActualGTFlatObliqueDataSize W.problem
  let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * W.rho))
  let M_Q : ℝ≥0 := Real.toNNReal ((128 / Real.pi) * ε * W.rho ^ 2)
  let M_L : ℝ≥0 := (C * R) * M_B
  let M_A : ℝ≥0 := M_Q * M_B ^ 2
  exact M_L * M_A

/-- The chart-acceleration factor written entirely through the actual
one-sided GT gradient, inverse chart differential, and chart second
derivative is Hölder on the inner square. The GT gradient bound and the
curve's third-derivative bound remain visible in the explicit modulus. -/
theorem costaActualGTFlatObliqueProblem_global_schauder_acceleration_holder
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (hα : K.alpha ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K)
    (hConclusion : costaGTFlatObliqueConclusion K W.problem C) :
    ∃ B : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane,
      (∀ p (hp : p ∈ costaGTOuterHalfSquare),
        B p = (costaGTPhysicalArticleMap_fderivEquiv
          ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
          W.speed_lower W.acceleration_bound p hp).symm.toContinuousLinearMap) ∧
      HolderOnWith
        (costaActualGTAccelerationPullbackHolderConstant
          hHM ε hε K C K.alpha u t₀ W)
        K.alpha
        (costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B)
        costaGTInnerHalfSquare ∧
      ∀ p (_hp : p ∈ costaGTInnerHalfSquare),
        ‖costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B p‖ ≤
          (costaActualGTAccelerationPullbackPointwiseBound
            hHM ε hε K C u t₀ W : ℝ) := by
  classical
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u W.gamma t₀ W.rho W.chart
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  let R : ℝ≥0 := W.problem.solutionSup + W.problem.sourceSup +
    W.problem.sourceHolder + W.problem.boundarySup +
    W.problem.boundaryDerivativeSup + W.problem.boundaryDerivativeHolder
  let M_G : ℝ≥0 := C * R
  let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * W.rho))
  let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
  let M_Q : ℝ≥0 := Real.toNNReal ((128 / Real.pi) * ε * W.rho ^ 2)
  let K_Q : ℝ≥0 := Real.toNNReal ((4 / Real.pi) * ε) *
    (32 * W.curve_third_derivative_bound_constant + 4608) *
    (Real.toNNReal W.rho) ^ 2 * (Real.toNNReal W.rho) ^ (K.alpha : ℝ)
  let M_L : ℝ≥0 := (C * R) * M_B
  let K_L : ℝ≥0 := Real.toNNReal
    (((M_G : ℝ) * (M_B : ℝ)) + ((C * R : ℝ≥0) : ℝ) * (K_B : ℝ))
  let M_A : ℝ≥0 := M_Q * M_B ^ 2
  let K_A : ℝ≥0 := Real.toNNReal
    (((K_Q : ℝ) * (M_B : ℝ) ^ 2) +
      (M_Q : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))
  have hM_B : 0 ≤ 4 * Real.pi / (ε * W.rho) :=
    (div_pos (by positivity) (mul_pos hε W.rho_pos)).le
  have hM_Q : 0 ≤ (128 / Real.pi) * ε * W.rho ^ 2 := by positivity
  have hdiam : ∀ p ∈ costaGTInnerHalfSquare, ∀ q ∈ costaGTInnerHalfSquare,
      edist p q ≤ ((1 : ℝ≥0) : ENNReal) := by
    intro p hp q hq
    have hdist := costaGTInnerHalfSquare_dist_le_acceleration p q hp hq
    calc
      edist p q = ENNReal.ofReal (dist p q) := edist_dist _ _
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hdist.trans (by norm_num))
      _ = ((1 : ℝ≥0) : ENNReal) := by norm_num
  have houter : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx, hy⟩
    constructor
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hy.1, hy.2]
  have hHessianBound : ∀ p ∈ costaGTInnerHalfSquare,
      ‖costaGTClosedSquareHessian U p‖ ≤ ((C * R : ℝ≥0) : ℝ) := by
    intro p hp
    have h := hConclusion.1 p hp
    rw [W.problem_hessian_eq, W.problem_solution_eq] at h
    simpa [U, R] using h.2.2
  have hG := costaActualGTWeightedSourceLocalSolution_gradient_holderOnWith
    hHM ε hε K.alpha hα u W.gamma t₀ W.rho W.delta W.chart
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_closed W.level_interior
    (C * R) hHessianBound
  have hGbound : ∀ p ∈ costaGTInnerHalfSquare,
      ‖costaGTClosedSquareGradient U p‖ ≤ ((C * R : ℝ≥0) : ℝ) := by
    intro p hp
    have h := hConclusion.1 p hp
    rw [W.problem_gradient_eq] at h
    simpa [U, R] using h.2.1
  obtain ⟨B, hBspec, hBlip⟩ := costaGTPhysicalArticleMap_fderivInverse_lipschitzOnWith
    ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
    W.speed_lower W.speed_upper W.acceleration_bound
  have hBbound : ∀ p ∈ costaGTInnerHalfSquare, ‖B p‖ ≤ (M_B : ℝ) := by
    intro p hp
    have hpO := houter hp
    rw [hBspec p hpO]
    let E := costaGTPhysicalArticleMap_fderivEquiv
      ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound p hpO
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    obtain ⟨v, hv, hvNorm⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound p hpO z
    have hvEq : E.symm z = v := by
      have hv' : E v = z := by
        change fderiv ℝ ψ p v = z
        exact hv
      calc
        E.symm z = E.symm (E v) := by rw [hv']
        _ = v := E.symm_apply_apply v
    calc
      ‖E.symm.toContinuousLinearMap z‖ = ‖v‖ := by
        change ‖E.symm z‖ = ‖v‖
        rw [hvEq]
      _ ≤ (4 * Real.pi / (ε * W.rho)) * ‖z‖ := hvNorm
      _ = (M_B : ℝ) * ‖z‖ := by rw [Real.coe_toNNReal _ hM_B]
  have hQ := costaGTPhysicalArticleMap_iteratedFDeriv_two_holderOnWith
    ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
    W.speed_lower W.speed_upper W.acceleration_bound
    W.curve_third_derivative_bound_constant W.curve_third_derivative_bound
    K.alpha hα
  have hQbound : ∀ p ∈ costaGTInnerHalfSquare, ‖iteratedFDeriv ℝ 2 ψ p‖ ≤ (M_Q : ℝ) := by
    intro p hp
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    have h := costaGTPhysicalArticleMap_iteratedFDeriv_two_apply_norm_le
      ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.speed_upper W.acceleration_bound p (houter hp) (m 0) (m 1)
    have hm : m = ![m 0, m 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hm, Real.coe_toNNReal ((128 / Real.pi) * ε * W.rho ^ 2) hM_Q]
    simpa [Fin.prod_univ_two, mul_assoc] using h
  let Q : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ :=
    fun p => iteratedFDeriv ℝ 2 ψ p
  let A : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℂ :=
    fun p => (Q p).compContinuousLinearMap (fun _ => B p)
  let G : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ := costaGTClosedSquareGradient U
  let L : CostaGTPlane → ℂ →L[ℝ] ℝ := fun p => (G p).comp (B p)
  have hA := costa_holderOnWith_cmlm_fin2_compContinuousLinearMap
    costaGTInnerHalfSquare K.alpha K_Q K_B M_Q M_B Q B (hQ.mono houter)
    (hBlip.mono houter) (fun p hp => hQbound p hp)
    (fun p hp => hBbound p hp) hdiam hα
  have hQpullBound : ∀ p ∈ costaGTInnerHalfSquare, ‖A p‖ ≤ (M_A : ℝ) := by
    intro p hp
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (Q p) (fun _ => B p)
    have hBp := hBbound p hp
    have hQp := hQbound p hp
    calc
      ‖A p‖ ≤ ‖Q p‖ * ‖B p‖ ^ 2 := by
        simpa [A, Q, Fin.prod_univ_two] using h
      _ ≤ (M_Q : ℝ) * (M_B : ℝ) ^ 2 := by
        gcongr
      _ = (M_A : ℝ) := by simp [M_A]
  have hL := costa_holderOnWith_clm_compContinuousLinearMap
    costaGTInnerHalfSquare K.alpha M_G K_B (C * R) M_B G B hG
    (hBlip.mono houter) (fun p hp => hGbound p hp)
    (fun p hp => hBbound p hp) hdiam hα
  have hLbound : ∀ p ∈ costaGTInnerHalfSquare, ‖L p‖ ≤ (M_L : ℝ) := by
    intro p hp
    have h := ContinuousLinearMap.opNorm_comp_le (h := G p) (B p)
    calc
      ‖L p‖ ≤ ‖G p‖ * ‖B p‖ := by simpa [L] using h
      _ ≤ ((C * R : ℝ≥0) : ℝ) * (M_B : ℝ) :=
        mul_le_mul (hGbound p hp) (hBbound p hp) (norm_nonneg _) (by positivity)
      _ = (M_L : ℝ) := by simp [M_L]
  have hKQ' : HolderOnWith K_A K.alpha A costaGTInnerHalfSquare := by
    simpa [A, Q, K_A] using hA
  have hAcc := costa_holderOnWith_clm_compContinuousMultilinearMap_fin2
    costaGTInnerHalfSquare K.alpha K_L K_A M_L M_A L A hL hKQ'
    (fun p hp => hLbound p hp) (fun p hp => hQpullBound p hp)
  have hAccPointwise : ∀ p ∈ costaGTInnerHalfSquare,
      ‖(L p).compContinuousMultilinearMap (A p)‖ ≤
        (M_L : ℝ) * (M_A : ℝ) := by
    intro p hp
    calc
      ‖(L p).compContinuousMultilinearMap (A p)‖ ≤ ‖L p‖ * ‖A p‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ (M_L : ℝ) * (M_A : ℝ) :=
        mul_le_mul (hLbound p hp) (hQpullBound p hp)
          (norm_nonneg _) (NNReal.coe_nonneg _)
  refine ⟨B, hBspec, ?_⟩
  refine ⟨?_, ?_⟩
  · change HolderOnWith
      (costaActualGTAccelerationPullbackHolderConstant
        hHM ε hε K C K.alpha u t₀ W)
      K.alpha
      (fun p => ContinuousLinearMap.compContinuousMultilinearMap
        ((G p).comp (B p))
        ((Q p).compContinuousLinearMap (fun _ => B p)))
      costaGTInnerHalfSquare
    simpa [costaActualGTAccelerationPullbackHolderConstant,
      R, M_G, M_B, K_B, M_Q, K_Q, M_L, K_L, M_A, K_A, G, L, Q, A] using hAcc
  · intro p hp
    change ‖(L p).compContinuousMultilinearMap (A p)‖ ≤ _
    simpa [costaActualGTAccelerationPullbackPointwiseBound,
      costaActualGTFlatObliqueDataSize, R, M_B, M_Q, M_L, M_A] using
      hAccPointwise p hp

end SteklovLean.Costa
