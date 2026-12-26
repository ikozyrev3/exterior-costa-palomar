module

public import SteklovLean.Costa.ConformalMetricContraction
public import SteklovLean.Costa.ConformalMetricDerivatives
public import SteklovLean.Costa.NormalLineGeometry

@[expose] public section

/-! Pairing actual tangent vectors through a conformal coordinate frame. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Laplacian
open scoped BigOperators RealInnerProductSpace
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionPullbackMetric

lemma conformal_range_inner_pairing
    {E V ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (D : E →L[ℝ] V) (c : ℝ)
    (hm : ∀ v w, inner ℝ (D v) (D w) = c * inner ℝ v w)
    {Y : V} (hY : Y ∈ LinearMap.range D.toLinearMap) (Z : V) :
    c * inner ℝ Y Z = ∑ i, inner ℝ Y (D (b i)) * inner ℝ (D (b i)) Z := by
  obtain ⟨v, rfl⟩ := hY
  change c * inner ℝ (D v) Z = ∑ i, inner ℝ (D v) (D (b i)) * inner ℝ (D (b i)) Z
  have hh (i : ι) : inner ℝ (D v) (D (b i)) = c * b.repr v i := by
    rw [hm, b.repr_apply_apply, real_inner_comm]
  simp_rw [hh, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  conv_lhs => rw [← b.sum_repr v]
  simp [map_sum, sum_inner, real_inner_smul_left]

lemma costaGaussNormal_derivative_conformal_pairing (q : costaRegularTorusOpen)
    (b : OrthonormalBasis (Fin 2) ℝ ℂ) (v : ℂ) (Z : CostaAmbient) :
    let z := Quotient.out (q : CostaParameterTorus)
    costaConformalMetricFactor q * inner ℝ (fderiv ℝ costaGaussNormal z v) Z =
      ∑ i : Fin 2, inner ℝ (fderiv ℝ costaGaussNormal z v)
        (fderiv ℝ costaEuclideanCover z (b i)) *
        inner ℝ (fderiv ℝ costaEuclideanCover z (b i)) Z := by
  have hY := costaGaussNormal_derivative_mem_tangent (costa_chart_center_regular q) v
  have hq : (⟨costaTorusProjection (Quotient.out (q : CostaParameterTorus)),
      (mem_costaRegularTorusDomain _).mpr (costa_chart_center_regular q)⟩ : costaRegularTorusOpen) = q := by
    apply Subtype.ext
    exact Quotient.out_eq _
  rw [hq] at hY
  have hr : fderiv ℝ costaGaussNormal (Quotient.out (q : CostaParameterTorus)) v ∈
      LinearMap.range (fderiv ℝ costaEuclideanCover (Quotient.out (q : CostaParameterTorus))).toLinearMap := by
    rw [fderiv_costaEuclideanCover (costa_chart_center_regular q)]
    rw [← ambientDifferential_costaTorus]
    exact hY
  exact conformal_range_inner_pairing b _ _
    (costaEuclideanCover_conformal_metric (costa_chart_center_regular q)) hr Z

/-- Algebraic tangent cancellation from the differentiated metric, symmetry,
minimal trace and the Weingarten pairings. -/
lemma conformal_weingarten_trace_pairing
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin 2) ℝ E) (D W : E →L[ℝ] V)
    (B : E →L[ℝ] E →L[ℝ] V) (N : V) (c : ℝ)
    (hm : ∀ v w, inner ℝ (D v) (D w) = c * inner ℝ v w)
    (hW : ∀ v, W v ∈ LinearMap.range D.toLinearMap)
    (hw : ∀ v w, inner ℝ (W v) (D w) = -inner ℝ N (B v w))
    (hs : B (b 1) (b 0) = B (b 0) (b 1))
    (ht : B (b 0) (b 0) + B (b 1) (b 1) = 0)
    (hd : ∀ a, inner ℝ (B a (b 0)) (D (b 0)) =
      inner ℝ (B a (b 1)) (D (b 1)))
    (hc : ∀ a, inner ℝ (B a (b 0)) (D (b 1)) +
      inner ℝ (D (b 0)) (B a (b 1)) = 0)
    (j : Fin 2) :
    c * (inner ℝ (W (b 0)) (B (b 0) (b j)) +
      inner ℝ (W (b 1)) (B (b 1) (b j))) = 0 := by
  rw [mul_add, conformal_range_inner_pairing b D c hm (hW _) _,
    conformal_range_inner_pairing b D c hm (hW _) _]
  simp only [Fin.sum_univ_two, hw]
  have hn := congrArg (fun Z ↦ inner ℝ N Z) ht
  simp only [inner_add_right, inner_zero_right] at hn
  have hd0 := hd (b 0)
  have hd1 := hd (b 1)
  have hc0 := hc (b 0)
  have hc1 := hc (b 1)
  rw [hs] at hd1 hc1 ⊢
  simp only [real_inner_comm] at hd0 hd1 hc0 hc1
  revert j
  rw [Fin.forall_fin_two]
  constructor
  · rw [hs]
    linear_combination
      -(inner ℝ N (B (b 0) (b 0))) * hd0 -
      (inner ℝ N (B (b 0) (b 1))) * hc0 -
      (inner ℝ (D (b 1)) (B (b 0) (b 1))) * hn
  · linear_combination
      -(inner ℝ N (B (b 0) (b 1))) * hc1 -
      (inner ℝ N (B (b 0) (b 0))) * hd1 -
      (inner ℝ (D (b 1)) (B (b 1) (b 1))) * hn

lemma costaGaussNormal_weingarten_trace_cancellation (q : costaRegularTorusOpen)
    (b : OrthonormalBasis (Fin 2) ℝ ℂ) (j : Fin 2) :
    let z := Quotient.out (q : CostaParameterTorus)
    let B := fderiv ℝ (fderiv ℝ costaEuclideanCover) z
    inner ℝ (fderiv ℝ costaGaussNormal z (b 0)) (B (b 0) (b j)) +
      inner ℝ (fderiv ℝ costaGaussNormal z (b 1)) (B (b 1) (b j)) = 0 := by
  let z := Quotient.out (q : CostaParameterTorus)
  have hz := costa_chart_center_regular q
  have hX : ContDiffAt ℝ 2 costaEuclideanCover z :=
    (contDiffAt_costaEuclideanCover hz).of_le (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ costaEuclideanCover) z :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hr (v : ℂ) : fderiv ℝ costaGaussNormal z v ∈
      LinearMap.range (fderiv ℝ costaEuclideanCover z).toLinearMap := by
    rw [fderiv_costaEuclideanCover hz, ← ambientDifferential_costaTorus q]
    have h := costaGaussNormal_derivative_mem_tangent hz v
    have hq : (⟨costaTorusProjection z,
        (mem_costaRegularTorusDomain _).mpr hz⟩ : costaRegularTorusOpen) = q := by
      apply Subtype.ext
      exact Quotient.out_eq _
    rwa [hq] at h
  have hw (v w : ℂ) : inner ℝ (fderiv ℝ costaGaussNormal z v)
      (fderiv ℝ costaEuclideanCover z w) =
      -inner ℝ (costaGaussNormal z) (fderiv ℝ (fderiv ℝ costaEuclideanCover) z v w) := by
    have h := costaGaussNormal_cover_weingarten hz w v
    rw [fderiv_clm_apply hD (differentiableAt_const w)] at h
    simpa using h
  have ht : fderiv ℝ (fderiv ℝ costaEuclideanCover) z (b 0) (b 0) +
      fderiv ℝ (fderiv ℝ costaEuclideanCover) z (b 1) (b 1) = 0 := by
    have h := (harmonicAt_costaEuclideanCover hz).2.eq_of_nhds
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b] at h
    simpa only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, z] using h
  obtain ⟨hd, hc⟩ := costaEuclideanCover_second_metric_pairings hz b
  have h := conformal_weingarten_trace_pairing b
    (fderiv ℝ costaEuclideanCover z) (fderiv ℝ costaGaussNormal z)
    (fderiv ℝ (fderiv ℝ costaEuclideanCover) z) (costaGaussNormal z)
    (costaConformalMetricFactor q) (costaEuclideanCover_conformal_metric hz)
    hr hw (hX.isSymmSndFDerivAt (by norm_num) _ _) ht hd hc j
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (costaConformalMetricFactor_pos q))

lemma costaGaussNormal_weingarten_trace_cancellation_all (q : costaRegularTorusOpen)
    (b : OrthonormalBasis (Fin 2) ℝ ℂ) (w : ℂ) :
    let z := Quotient.out (q : CostaParameterTorus)
    let B := fderiv ℝ (fderiv ℝ costaEuclideanCover) z
    inner ℝ (fderiv ℝ costaGaussNormal z (b 0)) (B (b 0) w) +
      inner ℝ (fderiv ℝ costaGaussNormal z (b 1)) (B (b 1) w) = 0 := by
  dsimp only
  have h0 := costaGaussNormal_weingarten_trace_cancellation q b 0
  have h1 := costaGaussNormal_weingarten_trace_cancellation q b 1
  dsimp only at h0 h1
  rw [← b.sum_repr w]
  simp only [Fin.sum_univ_two, map_add, map_smul, inner_add_right, real_inner_smul_right]
  linear_combination (b.repr w 0) * h0 + (b.repr w 1) * h1

end SteklovLean.Costa
