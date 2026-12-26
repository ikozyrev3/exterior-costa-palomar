module

public import SteklovLean.Costa.ActualGTUniformAccelerationPullback

@[expose] public section

/-! Assemble the principal inverse-Hessian and chart-acceleration estimates into
one Hölder estimate for the actual physical Hessian read through a Costa GT
chart. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal ContDiff

/-- The operator-norm preserving currying of a real bilinear continuous
multilinear map on two complex directions. -/
def costaGTFin2HessianCurry
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  f.curryRight.curryRight.curry0

@[simp]
theorem costaGTFin2HessianCurry_apply
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) (x y : ℂ) :
    costaGTFin2HessianCurry f x y = f ![x, y] := by
  simp [costaGTFin2HessianCurry, ContinuousMultilinearMap.curryRight_apply,
    ContinuousMultilinearMap.curry0_apply]

/-- Currying preserves the operator norm, so it is 1-Lipschitz for the
bilinear-Hessian target used by the physical reading. -/
theorem costaGTFin2HessianCurry_lipschitz :
    LipschitzWith 1 costaGTFin2HessianCurry := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  change ‖costaGTFin2HessianCurry f - costaGTFin2HessianCurry g‖ ≤
    (1 : ℝ) * ‖f - g‖
  rw [one_mul]
  have hsub : costaGTFin2HessianCurry f - costaGTFin2HessianCurry g =
      costaGTFin2HessianCurry (f - g) := by
    ext x y
    simp [costaGTFin2HessianCurry]
  rw [hsub]
  have hnorm : ‖costaGTFin2HessianCurry (f - g)‖ = ‖f - g‖ := by
    simp only [costaGTFin2HessianCurry, ContinuousMultilinearMap.curryRight_norm,
      ContinuousMultilinearMap.curry0_norm]
  rw [hnorm]

def costaActualGTPhysicalHessianReading
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε)
    (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
    )

def costaActualGTPhysicalHessianReconstructionField
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K)
    (B : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane) :
    CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
  let U := costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u
    W.gamma t₀ W.rho W.chart
  fun p => ε • (
    ContinuousMultilinearMap.compContinuousLinearMap
      (costaGTClosedSquareHessian U p) (fun _ => B p) -
    costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B p)

/-- Explicit Hölder constant for the reconstructed physical Hessian on the
inner GT half-square. It retains the six actual problem data and the
acceleration contribution's explicit geometric Holder constant. -/
noncomputable def costaActualGTReconstructedPhysicalHessianHolderConstant
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) : ℝ≥0 := by
  let R : ℝ≥0 := W.problem.solutionSup + W.problem.sourceSup +
    W.problem.sourceHolder + W.problem.boundarySup +
    W.problem.boundaryDerivativeSup + W.problem.boundaryDerivativeHolder
  let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * W.rho))
  let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
  let M_A : ℝ≥0 := C * R
  let K_P : ℝ≥0 := Real.toNNReal
    (((C * R : ℝ≥0) : ℝ) * (M_B : ℝ) ^ 2 +
      (M_A : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))
  let Kacc := costaActualGTAccelerationPullbackHolderConstant
    hHM ε hε K C α u t₀ W
  exact Real.toNNReal (‖ε‖ * ((K_P : ℝ) + (Kacc : ℝ)))

/-- The reconstructed-Hessian modulus with the six GT data slots replaced by
an explicit upper bound. This form exposes monotonicity in the GT data size. -/
noncomputable def costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (R : ℝ≥0) : ℝ≥0 := by
  let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * W.rho))
  let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
  let K_P : ℝ≥0 := Real.toNNReal
    (((C * R : ℝ≥0) : ℝ) * (M_B : ℝ) ^ 2 +
      ((C * R : ℝ≥0) : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))
  let M_Q : ℝ≥0 := Real.toNNReal ((128 / Real.pi) * ε * W.rho ^ 2)
  let K_Q : ℝ≥0 := Real.toNNReal ((4 / Real.pi) * ε) *
    (32 * W.curve_third_derivative_bound_constant + 4608) *
    (Real.toNNReal W.rho) ^ 2 * (Real.toNNReal W.rho) ^ (α : ℝ)
  let M_G : ℝ≥0 := C * R
  let M_L : ℝ≥0 := (C * R) * M_B
  let K_L : ℝ≥0 := Real.toNNReal
    (((M_G : ℝ) * (M_B : ℝ)) + ((C * R : ℝ≥0) : ℝ) * (K_B : ℝ))
  let M_A : ℝ≥0 := M_Q * M_B ^ 2
  let K_A : ℝ≥0 := Real.toNNReal
    (((K_Q : ℝ) * (M_B : ℝ) ^ 2) +
      (M_Q : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))
  let Kacc : ℝ≥0 := Real.toNNReal
    (((K_L : ℝ) * (M_A : ℝ)) + ((M_L : ℝ) * (K_A : ℝ)))
  exact Real.toNNReal (‖ε‖ * ((K_P : ℝ) + (Kacc : ℝ)))

/-- The actual reconstruction modulus is the data-size formula at the exact
sum carried by its GT problem. -/
theorem costaActualGTReconstructedPhysicalHessianHolderConstant_eq_withDataSize
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) :
    costaActualGTReconstructedPhysicalHessianHolderConstant
        hHM ε hε K C α u t₀ W =
      costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
        hHM ε hε K C α u t₀ W
        (costaActualGTFlatObliqueDataSize W.problem) := by
  rfl

/-- The explicit physical-Hessian modulus is monotone in the six-slot GT data
size. -/
theorem costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize_mono
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (R₁ R₂ : ℝ≥0) (hR : R₁ ≤ R₂) :
    costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
        hHM ε hε K C α u t₀ W R₁ ≤
      costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
        hHM ε hε K C α u t₀ W R₂ := by
  unfold costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
  dsimp only
  gcongr

/-- The explicit article-data bound for the six GT data slots, expressed in
the nonnegative reals for direct use by local Hölder estimates. The first term
is the article weighted-value supremum carried by the actual source graph. -/
noncomputable def costaActualGTReconstructedPhysicalHessianArticleDataSize
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) : ℝ≥0 :=
  Real.toNNReal
    (((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
        (3 / (32 * Real.pi))) * ‖u.val.1‖) +
      (1 / (4 * Real.pi ^ 2)) *
        ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
          (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
      22 * (W.problem.boundarySup : ℝ))

/-- The reconstructed-Hessian modulus is bounded by the same explicit
weighted-value/Y/Z data that controls the six-slot GT estimate. -/
theorem costaActualGTReconstructedPhysicalHessianHolderConstant_le_article_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K) :
    costaActualGTReconstructedPhysicalHessianHolderConstant
        hHM ε hε K C α u t₀ W ≤
      costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
        hHM ε hε K C α u t₀ W
        (costaActualGTReconstructedPhysicalHessianArticleDataSize
          hHM ε hε K α u t₀ W) := by
  have hR : costaActualGTFlatObliqueDataSize W.problem ≤
      costaActualGTReconstructedPhysicalHessianArticleDataSize
        hHM ε hε K α u t₀ W := by
    rw [costaActualGTReconstructedPhysicalHessianArticleDataSize]
    rw [← Real.toNNReal_coe (r := costaActualGTFlatObliqueDataSize W.problem)]
    exact Real.toNNReal_le_toNNReal W.problem_data_sum_bound
  rw [costaActualGTReconstructedPhysicalHessianHolderConstant_eq_withDataSize]
  exact costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize_mono
    hHM ε hε K C α u t₀ W _ _ hR

/-- The actual closed-chart physical Hessian has a Hölder controlled
reconstruction from the GT Hessian and chart acceleration. The full factor of
`epsilon` multiplies this difference: the GT gradient is `epsilon⁻¹` times
the physical gradient after transport through the chart. -/
theorem costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder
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
        (costaActualGTReconstructedPhysicalHessianHolderConstant
          hHM ε hε K C K.alpha u t₀ W)
        K.alpha
        (costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B)
        costaGTInnerHalfSquare ∧
      HolderOnWith
        (costaActualGTReconstructedPhysicalHessianHolderConstant
          hHM ε hε K C K.alpha u t₀ W)
        K.alpha
        (fun p => costaActualGTPhysicalHessianReading hHM ε hε K.alpha u
          (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p))
        costaGTInnerHalfSquare ∧
      ∀ p (_hp : p ∈ costaGTInnerHalfSquare) (x y : ℂ),
        costaActualGTPhysicalHessianReading hHM ε hε K.alpha u
            (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p) x y =
          costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B p ![x, y] := by
  classical
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u W.gamma t₀ W.rho W.chart
  let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * W.rho))
  let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
  let R : ℝ≥0 := W.problem.solutionSup + W.problem.sourceSup +
    W.problem.sourceHolder + W.problem.boundarySup +
    W.problem.boundaryDerivativeSup + W.problem.boundaryDerivativeHolder
  let M_A : ℝ≥0 := C * R
  let K_P : ℝ≥0 := Real.toNNReal
    (((C * R : ℝ≥0) : ℝ) * (M_B : ℝ) ^ 2 +
      (M_A : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))
  have hPullback := costaActualGTWeightedSource_flat_hessian_inverse_pullback_from_GTConclusion
    hHM ε hε K (by exact hα) u
    W.gamma W.gamma_smooth t₀ W.rho W.delta W.chart
    W.rho_pos W.rho_le W.delta_pos W.rho_eq W.delta_small
    W.level_closed W.level_interior W.speed_lower W.speed_upper
    W.acceleration_bound W.problem C hConclusion
    W.problem_solution_eq W.problem_hessian_eq
    costaGTInnerHalfSquare (by intro p hp; exact hp)
  dsimp only at hPullback
  obtain ⟨B, hBspec, hP⟩ := hPullback
  let P : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
    fun p => ContinuousMultilinearMap.compContinuousLinearMap
      (costaGTClosedSquareHessian U p) (fun _ => B p)
  have hP' : HolderOnWith K_P K.alpha P costaGTInnerHalfSquare := by
    simpa [P, U, K_P, M_A, M_B, K_B, R] using hP
  let Kacc := costaActualGTAccelerationPullbackHolderConstant
    hHM ε hε K C K.alpha u t₀ W
  obtain ⟨B', hBspec', hAcc, _hAccPointwise⟩ :=
    costaActualGTFlatObliqueProblem_global_schauder_acceleration_holder
      hHM ε hε K C hα u t₀ W hConclusion
  have houter : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx, hy⟩
    constructor
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hy.1, hy.2]
  have hB_eq : ∀ p (hp : p ∈ costaGTInnerHalfSquare), B p = B' p := by
    intro p hp
    have hpO := houter hp
    rw [hBspec p hpO, hBspec' p hpO]
  have hAcc' : HolderOnWith Kacc K.alpha
      (costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B)
      costaGTInnerHalfSquare := by
    intro p hp q hq
    have hFieldp :
        costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B p =
          costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B' p := by
      simp [costaActualGTAccelerationPullbackField, hB_eq p hp]
    have hFieldq :
        costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B q =
          costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B' q := by
      simp [costaActualGTAccelerationPullbackField, hB_eq q hq]
    rw [hFieldp, hFieldq]
    exact hAcc p hp q hq
  let Acc : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
    costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B
  let Rec : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
    fun p => ε • (P p - Acc p)
  let Krec : ℝ≥0 := Real.toNNReal (‖ε‖ * ((K_P : ℝ) + (Kacc : ℝ)))
  have hKrec : Krec = costaActualGTReconstructedPhysicalHessianHolderConstant
      hHM ε hε K C K.alpha u t₀ W := by
    rfl
  have hRecHolder : HolderOnWith Krec K.alpha Rec
      costaGTInnerHalfSquare := by
    simpa [Krec, Rec, Acc] using
      costa_holderOnWith_smul_sub costaGTInnerHalfSquare K.alpha K_P Kacc ε P Acc
        hP' hAcc'
  have hReconstruction :=
    costaActualGTWeightedSourceLocalSolution_closed_physical_hessian_reconstruction_inverse
      hHM ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
      W.rho_pos W.delta_pos W.rho_eq W.delta_small W.rho_le
      W.level_closed W.level_interior W.gamma_smooth W.speed_lower W.acceleration_bound
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  let PhysicalReadingField : CostaGTPlane → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    fun p => costaActualGTPhysicalHessianReading hHM ε hε K.alpha u (ψ p)
  have hPointwise (p : CostaGTPlane) (hp : p ∈ costaGTInnerHalfSquare)
      (x y : ℂ) :
      costaActualGTPhysicalHessianReading hHM ε hε K.alpha u (ψ p) x y =
        costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B p ![x, y] := by
    have hpO := houter hp
    let D : ℂ → ℂ →L[ℝ] ℝ :=
      openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε) u.val.2.1
    let G : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ := costaGTClosedSquareGradient U
    let Q : CostaGTPlane → ContinuousMultilinearMap ℝ
        (fun _ : Fin 2 => CostaGTPlane) ℂ := fun z => iteratedFDeriv ℝ 2 ψ z
    let Acc : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
      costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B
    have hExact := hReconstruction p hpO x y
    change costaActualGTPhysicalHessianReading hHM ε hε K.alpha u
        (ψ p) x y = _ at hExact
    have hB_x : B p x =
        (costaGTPhysicalArticleMap_fderivEquiv
          ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
          W.speed_lower W.acceleration_bound p hpO).symm x := by
      rw [hBspec p hpO]
      rfl
    have hB_y : B p y =
        (costaGTPhysicalArticleMap_fderivEquiv
        ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
          W.speed_lower W.acceleration_bound p hpO).symm y := by
      rw [hBspec p hpO]
      rfl
    have hgradWithin := costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback
      hHM ε hε K.alpha u W.gamma t₀ W.rho W.delta W.chart
      W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_closed W.level_interior
      p hpO
    change G p = ((ε⁻¹ : ℝ) • D (ψ p)).comp (fderiv ℝ ψ p) at hgradWithin
    let E := costaGTPhysicalArticleMap_fderivEquiv
      ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound p hpO
    have hMapSpec (z : ℂ) :
        fderiv ℝ ψ p ((E.symm.toContinuousLinearMap) z) = z := by
      change E (E.symm z) = z
      exact E.apply_symm_apply z
    have hgradB (z : ℂ) : G p (B p z) = ((ε⁻¹ : ℝ) • D (ψ p)) z := by
      calc
        G p (B p z) =
            (((ε⁻¹ : ℝ) • D (ψ p)).comp (fderiv ℝ ψ p)) (B p z) := by
          rw [hgradWithin]
        _ = ((ε⁻¹ : ℝ) • D (ψ p))
            (fderiv ℝ ψ p ((E.symm.toContinuousLinearMap) z)) := by
          rw [ContinuousLinearMap.comp_apply, hBspec p hpO]
        _ = ((ε⁻¹ : ℝ) • D (ψ p)) z := by
          rw [hMapSpec]
    have hgradScaled (z : ℂ) : ε * G p (B p z) = D (ψ p) z := by
      rw [hgradB]
      simp [smul_eq_mul, ne_of_gt hε]
    have hvec (x y : ℂ) : (fun i : Fin 2 => B p (![x, y] i)) = ![B p x, B p y] := by
      funext i
      fin_cases i <;> rfl
    have hAccApply : Acc p ![x, y] =
        G p (B p (Q p ![B p x, B p y])) := by
      simp [Acc, costaActualGTAccelerationPullbackField, G, Q, U, ψ,
        ContinuousLinearMap.compContinuousMultilinearMap_coe,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, hvec]
    have hAccScale : ε * Acc p ![x, y] =
        D (ψ p) (Q p ![B p x, B p y]) := by
      rw [hAccApply]
      exact hgradScaled (Q p ![B p x, B p y])
    have hPApply : P p ![x, y] =
        costaGTClosedSquareHessian U p ![B p x, B p y] := by
      change ((costaGTClosedSquareHessian U p).compContinuousLinearMap
        (fun _ => B p)) ![x, y] = _
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      change (costaGTClosedSquareHessian U p) (fun i => B p (![x, y] i)) = _
      rw [hvec]
    rw [← hB_x, ← hB_y] at hExact
    change costaActualGTPhysicalHessianReading hHM ε hε K.alpha u (ψ p) x y =
      ε * costaGTClosedSquareHessian U p ![B p x, B p y] -
        D (ψ p) (Q p ![B p x, B p y]) at hExact
    rw [← hPApply, ← hAccScale] at hExact
    have hRecApply : costaActualGTPhysicalHessianReconstructionField
        hHM ε hε K u t₀ W B p ![x, y] = ε * (P p ![x, y] - Acc p ![x, y]) := by
      simp [costaActualGTPhysicalHessianReconstructionField, P, Acc, U,
        costaActualGTAccelerationPullbackField]
    calc
      costaActualGTPhysicalHessianReading hHM ε hε K.alpha u (ψ p) x y =
          ε * P p ![x, y] - ε * Acc p ![x, y] := hExact
      _ = ε * (P p ![x, y] - Acc p ![x, y]) := by ring
      _ = costaActualGTPhysicalHessianReconstructionField
            hHM ε hε K u t₀ W B p ![x, y] := hRecApply.symm
  have hCurryHolder : HolderOnWith 1 1 costaGTFin2HessianCurry Set.univ :=
    costaGTFin2HessianCurry_lipschitz.holderWith.holderOnWith Set.univ
  have hRecCurry : HolderOnWith Krec K.alpha
      (fun p => costaGTFin2HessianCurry (Rec p)) costaGTInnerHalfSquare := by
    simpa [Function.comp_def, one_mul] using
      hCurryHolder.comp hRecHolder (by intro p hp; exact Set.mem_univ _)
  have hReadingEq : ∀ p (hp : p ∈ costaGTInnerHalfSquare),
      PhysicalReadingField p = costaGTFin2HessianCurry (Rec p) := by
    intro p hp
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    rw [costaGTFin2HessianCurry_apply]
    exact hPointwise p hp x y
  have hPhysicalHolder : HolderOnWith Krec K.alpha PhysicalReadingField
      costaGTInnerHalfSquare := by
    intro p hp q hq
    rw [hReadingEq p hp, hReadingEq q hq]
    exact hRecCurry p hp q hq
  have hRecHolderExplicit : HolderOnWith
      (costaActualGTReconstructedPhysicalHessianHolderConstant
        hHM ε hε K C K.alpha u t₀ W) K.alpha
      (costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B)
      costaGTInnerHalfSquare := by
    simpa only [hKrec, costaActualGTPhysicalHessianReconstructionField,
      Rec, Acc, P, U] using hRecHolder
  have hPhysicalHolderExplicit : HolderOnWith
      (costaActualGTReconstructedPhysicalHessianHolderConstant
        hHM ε hε K C K.alpha u t₀ W) K.alpha
      (fun p => costaActualGTPhysicalHessianReading hHM ε hε K.alpha u
        (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p))
      costaGTInnerHalfSquare := by
    simpa only [hKrec, PhysicalReadingField, ψ] using hPhysicalHolder
  refine ⟨B, hBspec, ?_, ?_, ?_⟩
  · exact hRecHolderExplicit
  · exact hPhysicalHolderExplicit
  intro p hp x y
  exact hPointwise p hp x y

/-- A pointwise physical-Hessian bound on the actual GT chart, expressed in
the article's source-value, Jacobi-target, and intrinsic Robin data. The
estimate includes both the inverse-chart pullback of the GT Hessian and the
chart-acceleration correction. -/
noncomputable def costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBound
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K) : ℝ := by
  let D : ℝ :=
    ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
        (3 / (32 * Real.pi))) * ‖u.val.1‖) +
      (1 / (4 * Real.pi ^ 2)) *
        ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target K.alpha
          (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
      22 * (W.problem.boundarySup : ℝ)
  let M_B : ℝ := 4 * Real.pi / (ε * W.rho)
  let M_Q : ℝ := (128 / Real.pi) * ε * W.rho ^ 2
  exact ‖ε‖ * ((C : ℝ) * D * M_B ^ 2 +
    (C : ℝ) * D * M_B * M_Q * M_B ^ 2)

/-- The local reconstructed physical Hessian has a pointwise bound in the
same three article data as the GT problem. In particular, the acceleration
term uses the independently derived pointwise gradient bound, not its Hölder
modulus. -/
theorem costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_pointwise_article_data_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (C : ℝ≥0)
    (hα : K.alpha ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly hHM ε hε K.alpha u t₀ K)
    (hConclusion : costaGTFlatObliqueConclusion K W.problem C) :
    ∀ p (_hp : p ∈ costaGTInnerHalfSquare),
      ‖costaActualGTPhysicalHessianReading hHM ε hε K.alpha u
        (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart p)‖ ≤
      costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBound
        hHM ε hε K C u t₀ W := by
  classical
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u
      W.gamma t₀ W.rho W.chart
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  let D : ℝ :=
    ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
        (3 / (32 * Real.pi))) * ‖u.val.1‖) +
      (1 / (4 * Real.pi ^ 2)) *
        ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target K.alpha
          (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
      22 * (W.problem.boundarySup : ℝ)
  let M_B : ℝ := 4 * Real.pi / (ε * W.rho)
  let M_Q : ℝ := (128 / Real.pi) * ε * W.rho ^ 2
  obtain ⟨B, hBspec, _hRecHolder, _hPhysicalHolder, hPointwise⟩ :=
    costaActualGTFlatObliqueProblem_reconstructed_physical_hessian_holder
      hHM ε hε K C hα u t₀ W hConclusion
  obtain ⟨Bacc, hBaccspec, _hAccHolder, hAccPointwise⟩ :=
    costaActualGTFlatObliqueProblem_global_schauder_acceleration_holder
      hHM ε hε K C hα u t₀ W hConclusion
  have hM_B : 0 ≤ 4 * Real.pi / (ε * W.rho) :=
    (div_pos (by positivity) (mul_pos hε W.rho_pos)).le
  have hM_Q : 0 ≤ (128 / Real.pi) * ε * W.rho ^ 2 := by positivity
  have houter : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    rcases hp with ⟨hx, hy⟩
    constructor
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hy.1, hy.2]
  have hBacc_eq : ∀ p (hp : p ∈ costaGTInnerHalfSquare), B p = Bacc p := by
    intro p hp
    have hpO := houter hp
    rw [hBspec p hpO, hBaccspec p hpO]
  have hBbound : ∀ p ∈ costaGTInnerHalfSquare, ‖B p‖ ≤ M_B := by
    intro p hp
    have hpO := houter hp
    rw [hBspec p hpO]
    let E := costaGTPhysicalArticleMap_fderivEquiv
      ε hε W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound p hpO
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [M_B]; positivity)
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
      _ = M_B * ‖z‖ := by rfl
  have hData : (costaActualGTFlatObliqueDataSize W.problem : ℝ) ≤ D := by
    dsimp [D]
    exact W.problem_data_sum_bound
  have hAccFormula :
      (costaActualGTAccelerationPullbackPointwiseBound
        hHM ε hε K C u t₀ W : ℝ) =
        (C : ℝ) * (costaActualGTFlatObliqueDataSize W.problem : ℝ) *
          M_B * M_Q * M_B ^ 2 := by
    simp [costaActualGTAccelerationPullbackPointwiseBound,
      Real.coe_toNNReal _ hM_B, Real.coe_toNNReal _ hM_Q, M_B, M_Q]
    ring
  have hCData :
      (C : ℝ) * (costaActualGTFlatObliqueDataSize W.problem : ℝ) ≤
        (C : ℝ) * D :=
    mul_le_mul_of_nonneg_left hData (NNReal.coe_nonneg C)
  intro p hp
  have hHessianArticle : ‖costaGTClosedSquareHessian U p‖ ≤ (C : ℝ) * D := by
    have h := costaActualGTFlatObliqueConclusion_hessian_bound_by_article_data
      W C hConclusion p hp
    rw [W.problem_hessian_eq, W.problem_solution_eq] at h
    simpa [U, D] using h
  let P : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
    fun z => ContinuousMultilinearMap.compContinuousLinearMap
      (costaGTClosedSquareHessian U z) (fun _ => B z)
  let Acc : CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
    costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B
  have hPbound : ‖P p‖ ≤ (C : ℝ) * D * M_B ^ 2 := by
    have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (costaGTClosedSquareHessian U p) (fun _ => B p)
    calc
      ‖P p‖ ≤ ‖costaGTClosedSquareHessian U p‖ * ‖B p‖ ^ 2 := by
        simpa [P, Fin.prod_univ_two] using hcomp
      _ ≤ (C : ℝ) * D * M_B ^ 2 := by
        have hBsq : ‖B p‖ ^ 2 ≤ M_B ^ 2 := by
          nlinarith [hBbound p hp, norm_nonneg (B p)]
        exact mul_le_mul hHessianArticle hBsq (sq_nonneg ‖B p‖) (by positivity)
  have hAccbound : ‖Acc p‖ ≤ (C : ℝ) * D * M_B * M_Q * M_B ^ 2 := by
    have hFieldEq :
        costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W B p =
          costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W Bacc p := by
      simp [costaActualGTAccelerationPullbackField, hBacc_eq p hp]
    calc
      ‖Acc p‖ =
          ‖costaActualGTAccelerationPullbackField hHM ε hε K u t₀ W Bacc p‖ :=
        congrArg norm hFieldEq
      _ ≤ (costaActualGTAccelerationPullbackPointwiseBound
          hHM ε hε K C u t₀ W : ℝ) := hAccPointwise p hp
      _ = (C : ℝ) * (costaActualGTFlatObliqueDataSize W.problem : ℝ) *
          M_B * M_Q * M_B ^ 2 := hAccFormula
      _ ≤ (C : ℝ) * D * M_B * M_Q * M_B ^ 2 := by
        calc
          (C : ℝ) * (costaActualGTFlatObliqueDataSize W.problem : ℝ) *
              M_B * M_Q * M_B ^ 2 =
            ((C : ℝ) * (costaActualGTFlatObliqueDataSize W.problem : ℝ) *
              M_B * M_Q) * M_B ^ 2 := by ring
          _ ≤ ((C : ℝ) * D * M_B * M_Q) * M_B ^ 2 := by
            exact mul_le_mul_of_nonneg_right
              (by gcongr) (sq_nonneg M_B)
          _ = (C : ℝ) * D * M_B * M_Q * M_B ^ 2 := by ring
  have hRecbound :
      ‖costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B p‖ ≤
        costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBound
          hHM ε hε K C u t₀ W := by
    change ‖ε • (P p - Acc p)‖ ≤ _
    calc
      ‖ε • (P p - Acc p)‖ = ‖ε‖ * ‖P p - Acc p‖ := by simp [norm_smul]
      _ ≤ ‖ε‖ * (‖P p‖ + ‖Acc p‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖ε‖ * ((C : ℝ) * D * M_B ^ 2 +
          (C : ℝ) * D * M_B * M_Q * M_B ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hPbound hAccbound) (norm_nonneg _)
      _ = costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBound
          hHM ε hε K C u t₀ W := by
        simp [costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBound,
          D, M_B, M_Q]
  have hReadCurry :
      costaActualGTPhysicalHessianReading hHM ε hε K.alpha u (ψ p) =
        costaGTFin2HessianCurry
          (costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B p) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    rw [costaGTFin2HessianCurry_apply]
    exact hPointwise p hp x y
  calc
    ‖costaActualGTPhysicalHessianReading hHM ε hε K.alpha u (ψ p)‖ =
        ‖costaGTFin2HessianCurry
          (costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B p)‖ :=
      congrArg norm hReadCurry
    _ = ‖costaActualGTPhysicalHessianReconstructionField hHM ε hε K u t₀ W B p‖ := by
      simp only [costaGTFin2HessianCurry,
        ContinuousMultilinearMap.curryRight_norm,
        ContinuousMultilinearMap.curry0_norm]
    _ ≤ costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBound
        hHM ε hε K C u t₀ W := hRecbound

end SteklovLean.Costa
