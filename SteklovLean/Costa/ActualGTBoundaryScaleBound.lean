module

public import SteklovLean.Costa.ActualGTReconstructedHessianBoundaryBall

@[expose] public section

/-! A scale normalization for the reconstructed physical-Hessian boundary
Holder modulus. The cancellation is exact in epsilon; the remaining factor
depends only on the common GT radius, boundary-curve bound, exponent, and
Schauder constant. -/

noncomputable section
set_option maxHeartbeats 2000000
open scoped NNReal
namespace SteklovLean.Costa

/-- The epsilon-independent factor in the actual reconstructed-Hessian
Holder modulus after factoring out the six-slot data size and `1 / epsilon`.
The radius and boundary-curve constants are the geometric inputs shared by
the low-weight boundary-chart family. -/
def costaActualGTReconstructedPhysicalHessianScaleFactor
    (ρ : ℝ) (α : ℝ≥0) (Ccurve : ℝ≥0) : ℝ :=
  let b : ℝ := 4 * Real.pi / ρ
  let k : ℝ := 2048 * Real.pi
  let m : ℝ := (128 / Real.pi) * ρ ^ 2
  let q : ℝ := (4 / Real.pi) * (32 * (Ccurve : ℝ) + 4608) *
    ρ ^ 2 * ρ ^ (α : ℝ)
  b ^ 2 + 2 * k * b + (b + k) * m * b ^ 2 +
    b * (q * b ^ 2 + 2 * m * k * b)


/-- The scale factor for the first-power weighted pointwise Hessian bound.
Unlike the Holder normalization, the separated-pair branch needs precisely
`weight * ‖H‖`. -/
def costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
    (ρ η : ℝ) : ℝ :=
  (1 + η) *
    ((4 * Real.pi / ρ) ^ 2 +
      ((128 / Real.pi) * ρ ^ 2) * (4 * Real.pi / ρ) ^ 3)


/-- The first-power weighted pointwise normalization for a chart whose source
exponent is kept explicit through `W.alpha_eq`. -/
theorem costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource_weight_le
    {hHM : HoffmanMeeks1985CostaEmbeddedness}
    {ε : ℝ} (hε : 0 < ε)
    {K : CostaGTFlatObliqueControls} (C : ℝ≥0)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (t₀ : ℝ) (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (η w : ℝ) (hwupper : w ≤ (1 + η) * ε) :
    let D : ℝ :=
      ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
          (3 / (32 * Real.pi))) * ‖u.val.1‖) +
        (1 / (4 * Real.pi ^ 2)) *
          ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
            (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
        22 * (W.problem.boundarySup : ℝ)
    w * costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
        hHM ε hε K C α u t₀ W ≤
      (C : ℝ) * D *
        costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
          W.rho η := by
  dsimp only
  let D : ℝ :=
    ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
        (3 / (32 * Real.pi))) * ‖u.val.1‖) +
      (1 / (4 * Real.pi ^ 2)) *
        ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
          (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
      22 * (W.problem.boundarySup : ℝ)
  let b : ℝ := 4 * Real.pi / W.rho
  let m : ℝ := (128 / Real.pi) * W.rho ^ 2
  let F : ℝ := b ^ 2 + m * b ^ 3
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb : 0 ≤ b := by
    dsimp [b]
    exact (div_pos (by positivity) W.rho_pos).le
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hbound :
      costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
        hHM ε hε K C α u t₀ W = ((C : ℝ) * D * F) / ε := by
    change ‖ε‖ * ((C : ℝ) * D * (4 * Real.pi / (ε * W.rho)) ^ 2 +
      (C : ℝ) * D * (4 * Real.pi / (ε * W.rho)) *
        ((128 / Real.pi) * ε * W.rho ^ 2) *
        (4 * Real.pi / (ε * W.rho)) ^ 2) = _
    rw [Real.norm_of_nonneg hε.le]
    dsimp [D, F, b, m]
    field_simp [ne_of_gt hε, ne_of_gt W.rho_pos]
  have hboundNonneg :
      0 ≤ costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
        hHM ε hε K C α u t₀ W := by
    rw [hbound]
    positivity
  calc
    w * costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
        hHM ε hε K C α u t₀ W ≤
      ((1 + η) * ε) *
        costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
          hHM ε hε K C α u t₀ W :=
      mul_le_mul_of_nonneg_right hwupper hboundNonneg
    _ = (C : ℝ) * D * ((1 + η) * F) := by
      rw [hbound]
      field_simp [ne_of_gt hε]
    _ = (C : ℝ) * D *
        costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
          W.rho η := by
      simp [costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor,
        F, b, m]


/-- The explicit data-size Holder modulus is exactly `C * R / epsilon` times
the epsilon-independent scale factor. This records the full dependence of
the solution, source, Robin value, and both boundary derivative slots through
the supplied six-slot bound `R`. -/
theorem costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize_eq_scaleFactor
    {hHM : HoffmanMeeks1985CostaEmbeddedness}
    {ε : ℝ} (hε : 0 < ε)
    {K : CostaGTFlatObliqueControls} (C : ℝ≥0)
    {α : ℝ≥0} (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (t₀ : ℝ) (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (Ccurve R : ℝ≥0)
    (hcurve : W.curve_third_derivative_bound_constant = Ccurve) :
    (costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
      hHM ε hε K C α u t₀ W R : ℝ) =
      (C : ℝ) * (R : ℝ) *
        costaActualGTReconstructedPhysicalHessianScaleFactor W.rho α Ccurve / ε := by
  let b : ℝ := 4 * Real.pi / W.rho
  let k : ℝ := 2048 * Real.pi
  let m : ℝ := (128 / Real.pi) * W.rho ^ 2
  let q : ℝ := (4 / Real.pi) * (32 * (Ccurve : ℝ) + 4608) *
    W.rho ^ 2 * W.rho ^ (α : ℝ)
  have hρ : 0 < W.rho := W.rho_pos
  have hMB : ((Real.toNNReal (4 * Real.pi / (ε * W.rho)) : ℝ≥0) : ℝ) =
      b / ε := by
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp [b]
    field_simp
  have hKB : ((Real.toNNReal (2048 * Real.pi / ε) : ℝ≥0) : ℝ) =
      k / ε := by
    rw [Real.coe_toNNReal _ (by positivity)]
  have hMQ : ((Real.toNNReal ((128 / Real.pi) * ε * W.rho ^ 2) :
      ℝ≥0) : ℝ) = m * ε := by
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp [m]
    ring
  have hKQ :
      (((Real.toNNReal ((4 / Real.pi) * ε) *
        (32 * W.curve_third_derivative_bound_constant + 4608) *
        (Real.toNNReal W.rho) ^ 2 * (Real.toNNReal W.rho) ^ (α : ℝ) :
          ℝ≥0) : ℝ)) = q * ε := by
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul]
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [hcurve, NNReal.coe_add, NNReal.coe_mul]
    rw [NNReal.coe_pow, NNReal.coe_rpow, Real.coe_toNNReal _ hρ.le]
    norm_num
    dsimp [q]
    ring
  unfold costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize
  dsimp only
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [Real.norm_of_nonneg hε.le]
  rw [hKQ]
  simp only [NNReal.coe_mul, NNReal.coe_pow]
  simp_rw [hMB, hKB, hMQ]
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [Real.coe_toNNReal _ (by positivity)]
  dsimp [b, k, m, q,
    costaActualGTReconstructedPhysicalHessianScaleFactor]
  field_simp
  ring_nf

/-- The elementary epsilon cancellation used to normalize a boundary-ball
Holder modulus of exponent `alpha`. -/
theorem costaActualGT_epsilon_rpow_cancellation
    (ε ρ a : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ε ^ (1 + a) * (4 * Real.pi / (ε * ρ)) ^ a =
      ε * (4 * Real.pi / ρ) ^ a := by
  have hnum : 0 ≤ 4 * Real.pi := by positivity
  have hden : 0 ≤ ε * ρ := by positivity
  rw [Real.rpow_add hε, Real.div_rpow hnum hden a,
    Real.mul_rpow hε.le hρ.le, Real.div_rpow hnum hρ.le a]
  have hepsPow : 0 < ε ^ a := Real.rpow_pos_of_pos hε a
  have hrhoPow : 0 < ρ ^ a := Real.rpow_pos_of_pos hρ a
  rw [Real.rpow_one]
  field_simp

/-- Once the physical center weight is at most `(1 + eta) * epsilon`, the
weight-normalized boundary-ball Holder modulus is bounded by the article
data size times a constant independent of epsilon and of the selected chart.
The only chart inputs left are its radius and boundary-curvature bounds. -/
theorem costaActualGTReconstructedPhysicalHessianBoundaryBallConstant_weighted_le
    {hHM : HoffmanMeeks1985CostaEmbeddedness}
    {ε : ℝ} (hε : 0 < ε)
    {K : CostaGTFlatObliqueControls} (C : ℝ≥0)
    {α : ℝ≥0} (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (t₀ : ℝ) (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (Ccurve : ℝ≥0) (hcurve : W.curve_third_derivative_bound_constant = Ccurve)
    (η w : ℝ) (hη : 0 ≤ η) (hw : 0 ≤ w)
    (hwupper : w ≤ (1 + η) * ε) :
    w ^ (1 + (α : ℝ)) *
        (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
          hHM ε hε K C α u t₀ W : ℝ) ≤
      (C : ℝ) *
        (costaActualGTReconstructedPhysicalHessianArticleDataSize
          hHM ε hε K α u t₀ W : ℝ) *
        costaActualGTReconstructedPhysicalHessianScaleFactor W.rho α Ccurve *
        (1 + η) ^ (1 + (α : ℝ)) *
        (4 * Real.pi / W.rho) ^ (α : ℝ) := by
  have hWρ : 0 < W.rho := W.rho_pos
  have hK :=
    costaActualGTReconstructedPhysicalHessianHolderConstantWithDataSize_eq_scaleFactor
      hε C u t₀ W Ccurve
      (costaActualGTReconstructedPhysicalHessianArticleDataSize
        hHM ε hε K α u t₀ W) hcurve
  have hBoundary :
      (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
        hHM ε hε K C α u t₀ W : ℝ) =
      (C : ℝ) *
        (costaActualGTReconstructedPhysicalHessianArticleDataSize
          hHM ε hε K α u t₀ W : ℝ) *
        costaActualGTReconstructedPhysicalHessianScaleFactor W.rho α Ccurve /
          ε * (4 * Real.pi / (ε * W.rho)) ^ (α : ℝ) := by
    unfold costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
    rw [NNReal.coe_mul, NNReal.coe_rpow]
    rw [Real.coe_toNNReal _ (by positivity), hK]
  have hpow : w ^ (1 + (α : ℝ)) ≤ ((1 + η) * ε) ^ (1 + (α : ℝ)) :=
    Real.rpow_le_rpow hw hwupper (by positivity)
  have hsplit : ((1 + η) * ε) ^ (1 + (α : ℝ)) =
      (1 + η) ^ (1 + (α : ℝ)) * ε ^ (1 + (α : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hε.le]
  have hcancel := costaActualGT_epsilon_rpow_cancellation
    ε W.rho (α : ℝ) hε hWρ
  calc
    w ^ (1 + (α : ℝ)) *
        (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
          hHM ε hε K C α u t₀ W : ℝ) ≤
      ((1 + η) * ε) ^ (1 + (α : ℝ)) *
        (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
          hHM ε hε K C α u t₀ W : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (C : ℝ) *
        (costaActualGTReconstructedPhysicalHessianArticleDataSize
          hHM ε hε K α u t₀ W : ℝ) *
        costaActualGTReconstructedPhysicalHessianScaleFactor W.rho α Ccurve *
        (1 + η) ^ (1 + (α : ℝ)) *
        (4 * Real.pi / W.rho) ^ (α : ℝ) := by
      rw [hsplit, hBoundary]
      calc
        (1 + η) ^ (1 + (α : ℝ)) * ε ^ (1 + (α : ℝ)) *
            (((C : ℝ) *
              (costaActualGTReconstructedPhysicalHessianArticleDataSize
                hHM ε hε K α u t₀ W : ℝ) *
              costaActualGTReconstructedPhysicalHessianScaleFactor
                W.rho α Ccurve / ε) *
              (4 * Real.pi / (ε * W.rho)) ^ (α : ℝ)) =
          (1 + η) ^ (1 + (α : ℝ)) *
            ((C : ℝ) *
              (costaActualGTReconstructedPhysicalHessianArticleDataSize
                hHM ε hε K α u t₀ W : ℝ) *
              costaActualGTReconstructedPhysicalHessianScaleFactor
                W.rho α Ccurve) *
            (ε ^ (1 + (α : ℝ)) *
              (4 * Real.pi / (ε * W.rho)) ^ (α : ℝ) / ε) := by
                field_simp
        _ = (C : ℝ) *
            (costaActualGTReconstructedPhysicalHessianArticleDataSize
              hHM ε hε K α u t₀ W : ℝ) *
            costaActualGTReconstructedPhysicalHessianScaleFactor
              W.rho α Ccurve *
            (1 + η) ^ (1 + (α : ℝ)) *
            (4 * Real.pi / W.rho) ^ (α : ℝ) := by
              rw [hcancel]
              field_simp

/-- With the common radius and curvature supplied by the low-weight collar,
the normalized estimate has one chart-independent geometric constant. -/
theorem costaActualGTReconstructedPhysicalHessianBoundaryBallConstant_weighted_le_common_geometry
    {hHM : HoffmanMeeks1985CostaEmbeddedness}
    {ε : ℝ} (hε : 0 < ε)
    {K : CostaGTFlatObliqueControls} (C : ℝ≥0)
    {α : ℝ≥0} (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (t₀ : ℝ) (W : CostaActualGTChartAssembly hHM ε hε α u t₀ K)
    (ρ₀ : ℝ) (hρ : W.rho = ρ₀)
    (Ccurve : ℝ≥0) (hcurve : W.curve_third_derivative_bound_constant = Ccurve)
    (η w : ℝ) (hη : 0 ≤ η) (hw : 0 ≤ w)
    (hwupper : w ≤ (1 + η) * ε) :
    w ^ (1 + (α : ℝ)) *
        (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
          hHM ε hε K C α u t₀ W : ℝ) ≤
      (C : ℝ) *
        (costaActualGTReconstructedPhysicalHessianArticleDataSize
          hHM ε hε K α u t₀ W : ℝ) *
        costaActualGTReconstructedPhysicalHessianScaleFactor ρ₀ α Ccurve *
        (1 + η) ^ (1 + (α : ℝ)) *
        (4 * Real.pi / ρ₀) ^ (α : ℝ) := by
  have h := costaActualGTReconstructedPhysicalHessianBoundaryBallConstant_weighted_le
    hε C u t₀ W Ccurve hcurve η w hη hw hwupper
  simpa [hρ] using h

end SteklovLean.Costa
