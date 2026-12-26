module

public import SteklovLean.Costa.FlowScalarVariation
public import SteklovLean.Costa.InnerLaplacianProduct
public import SteklovLean.Costa.NormalTangentialLaplacian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex InnerProductSpace Laplacian
open scoped RealInnerProductSpace

/-- The metric part of the scalar variation is the mixed term of the
Laplacian product rule, even for a velocity with tangential component. -/
theorem costaFlow_metric_variation (q : costaRegularTorusOpen) (P Q : CostaAmbient) :
    let z := Quotient.out (q : CostaParameterTorus)
    let D := fderiv ℝ costaEuclideanCover z
    let H := fderiv ℝ (fderiv ℝ costaEuclideanCover) z
    let N := costaGaussNormal z
    let W := fderiv ℝ costaGaussNormal z
    2 * (⟪D I,Q⟫ - ⟪D 1,P⟫) * ⟪N,H 1 1⟫ -
      (⟪D 1,Q⟫ + ⟪P,D I⟫) * ⟪N,H I 1 + H 1 I⟫ =
    2 * costaConformalMetricFactor q * (⟪W 1,P⟫ + ⟪W I,Q⟫) := by
  intro z D H N W
  have hz := costa_chart_center_regular q
  have hX : ContDiffAt ℝ 2 costaEuclideanCover z :=
    (contDiffAt_costaEuclideanCover hz).of_le (by simp)
  have hD := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw (v w : ℂ) : ⟪W v,D w⟫ = -⟪N,H v w⟫ := by
    have h := costaGaussNormal_cover_weingarten hz w v
    rw [fderiv_clm_apply hD (differentiableAt_const w)] at h
    simpa [W,D,N,H,z] using h
  have ht : H 1 1 + H I I = 0 := by
    simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,H,z]
      using (harmonicAt_costaEuclideanCover hz).2.eq_of_nhds
  have hs : H I 1 = H 1 I := hX.isSymmSndFDerivAt (by norm_num) I 1
  have pair (v : ℂ) (Z : CostaAmbient) :
      costaConformalMetricFactor q * ⟪W v,Z⟫ =
        ⟪W v,D 1⟫ * ⟪D 1,Z⟫ + ⟪W v,D I⟫ * ⟪D I,Z⟫ := by
    simpa only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI,
      Matrix.cons_val_zero, Matrix.cons_val_one] using
      costaGaussNormal_derivative_conformal_pairing q Complex.orthonormalBasisOneI v Z
  rw [mul_assoc 2 (costaConformalMetricFactor q), mul_add (costaConformalMetricFactor q), pair, pair,
    hw, hw, hw, hw, hs, eq_neg_of_add_eq_zero_right ht, inner_neg_right,
    inner_add_right, real_inner_comm (D I) P]
  ring

/-- Scalar linearization for any C² velocity in the preferred Costa chart.
Only its normal component survives after the Jacobi product rule. -/
theorem costaFlow_scalar_jacobi (q : costaRegularTorusOpen) (Y : ℂ → CostaAmbient)
    (hY : ContDiffAt ℝ 2 Y (Quotient.out (q : CostaParameterTorus))) :
    let z := Quotient.out (q : CostaParameterTorus)
    let D := fderiv ℝ costaEuclideanCover z
    let H := fderiv ℝ (fderiv ℝ costaEuclideanCover) z
    let N := costaGaussNormal z
    let p := fderiv ℝ Y z
    let g := costaConformalMetricFactor q
    let u := fun y => ⟪costaGaussNormal y,Y y⟫
    g^2 * (g * ⟪N,laplacian Y z⟫ +
      2 * (⟪D I,p I⟫ - ⟪D 1,p 1⟫) * ⟪N,H 1 1⟫ -
      (⟪D 1,p I⟫ + ⟪p 1,D I⟫) * ⟪N,H I 1 + H 1 I⟫) =
    g^3 * (laplacian u z + g * costaSquaredSecondFundamentalForm q * u z) := by
  intro z D H N p g u
  have hN : ContDiffAt ℝ 2 costaGaussNormal z :=
    (contDiffAt_costaGaussNormal (costa_chart_center_regular q)).of_le (by simp)
  have hn : laplacian costaGaussNormal z =
      -(g * costaSquaredSecondFundamentalForm q) • N := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left (costaGaussNormal_cover_jacobi q)
  rw [add_sub_assoc, costaFlow_metric_variation q (p 1) (p I)]
  unfold u
  rw [complex_inner_laplacian_product hN hY, hn, real_inner_smul_left]
  dsimp only [N, p, g, z]
  ring

/-- First variation at the actual Costa immersion for chart jets whose
time derivatives are the spatial derivatives of the velocity field. -/
theorem costaFlow_trace_hasDerivAt (q : costaRegularTorusOpen) (Y : ℂ → CostaAmbient)
    (hY : ContDiffAt ℝ 2 Y (Quotient.out (q : CostaParameterTorus)))
    (v : ℂ → ℝ → CostaAmbient) (A : ℂ → ℂ → ℝ → CostaAmbient) :
    let z := Quotient.out (q : CostaParameterTorus)
    let g := costaConformalMetricFactor q
    let u := fun y => ⟪costaGaussNormal y,Y y⟫
    (∀ c, v c 0 = fderiv ℝ costaEuclideanCover z c) →
    (∀ c d, A c d 0 = fderiv ℝ (fderiv ℝ costaEuclideanCover) z c d) →
    (∀ c, HasDerivAt (v c) (fderiv ℝ Y z c) 0) →
    (∀ c d, HasDerivAt (A c d) (fderiv ℝ (fderiv ℝ Y) z c d) 0) →
    HasDerivAt (fun t => ⟪flowGramNormal (v 1 t) (v I t) (costaGaussNormal z),
      ⟪v I t,v I t⟫ • A 1 1 t - ⟪v 1 t,v I t⟫ • (A I 1 t + A 1 I t) +
        ⟪v 1 t,v 1 t⟫ • A I I t⟫)
      (g^3 * (laplacian u z + g * costaSquaredSecondFundamentalForm q * u z)) 0 := by
  intro z g u hv hA dv dA
  have hz := costa_chart_center_regular q
  have hm (c d : ℂ) : ⟪v c 0,v d 0⟫ = g * ⟪c,d⟫ := by
    rw [hv,hv]
    exact costaEuclideanCover_conformal_metric hz c d
  have hn (c : ℂ) : ⟪v c 0,costaGaussNormal z⟫ = 0 := by
    rw [hv,real_inner_comm,fderiv_costaEuclideanCover hz]
    exact costaGaussNormal_orthogonal hz c
  have hh : A I I 0 = -A 1 1 0 := by
    rw [hA,hA]
    apply eq_neg_of_add_eq_zero_right
    simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,z]
      using (harmonicAt_costaEuclideanCover hz).2.eq_of_nhds
  have h := flowGramNormal_trace_variation (costaGaussNormal z) (v 1) (v I)
    (A 1 1) (fun t => A I 1 t + A 1 I t) (A I I) _ _ _ _ _ g
    (dv 1) (dv I) (dA 1 1) ((dA I 1).add (dA 1 I)) (dA I I)
    (by rw [hm]; simp) (by rw [hm]; simp) (by rw [hm]; simp)
    (hn 1) (hn I) hh
  simp only [hv,hA] at h
  rw [← costaFlow_scalar_jacobi q Y hY, laplacian_eq_iteratedFDeriv_complexPlane Y]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end SteklovLean.Costa
