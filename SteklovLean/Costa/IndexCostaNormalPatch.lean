module

public import SteklovLean.Costa.ConformalMetricDerivatives
public import SteklovLean.Costa.IndexFrameContinuity
public import SteklovLean.Costa.IndexParametricForms

@[expose] public section

/-! The normal-graph area density in the actual Costa covering chart. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- The two spatial directions normalized for the induced Costa metric. -/
def costaIndexCoverDirection (q : costaRegularTorusOpen) (i : Fin 2) : ℂ :=
  (Real.sqrt (costaConformalMetricFactor q))⁻¹ • Complex.orthonormalBasisOneI i

theorem costaIndexCoverDirection_metric (q : costaRegularTorusOpen) (i j : Fin 2) :
    let z := Quotient.out (q : CostaParameterTorus)
    inner ℝ (fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q i))
      (fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q j)) =
      if i = j then 1 else 0 := by
  dsimp only
  rw [costaEuclideanCover_conformal_metric (costa_chart_center_regular q)]
  change costaConformalMetricFactor q * _ = _
  simp only [costaIndexCoverDirection, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  have hp := costaConformalMetricFactor_pos q
  have hs := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.2 hp).ne'
  split_ifs <;> field_simp <;> nlinarith

theorem costaIndexCover_frame_orthonormal (q : costaRegularTorusOpen) :
    let z := Quotient.out (q : CostaParameterTorus)
    Orthonormal ℝ ![fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q 0),
      fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q 1), costaGaussNormal z] := by
  dsimp only
  apply orthonormal_iff_ite.mpr
  let z := Quotient.out (q : CostaParameterTorus)
  have hz : z ∈ costaRegularParameters := costa_chart_center_regular q
  have hn (i : Fin 2) : inner ℝ (costaGaussNormal z)
      (fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q i)) = 0 := by
    rw [fderiv_costaEuclideanCover hz]
    exact costaGaussNormal_orthogonal hz _
  have hm := costaIndexCoverDirection_metric q
  have hnn : inner ℝ (costaGaussNormal z) (costaGaussNormal z) = 1 := by
    rw [real_inner_self_eq_norm_sq, costaGaussNormal_norm, one_pow]
  have hnorm (i : Fin 2) :
      ‖fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q i)‖ = 1 := by
    have h := hm i i
    simp only [ite_true, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q i))]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [z, hm, hn, real_inner_comm (costaGaussNormal z), hnorm, costaGaussNormal_norm]

theorem costaIndexCover_weingarten (q : costaRegularTorusOpen) (i j : Fin 2) :
    let z := Quotient.out (q : CostaParameterTorus)
    inner ℝ (fderiv ℝ costaEuclideanCover z (costaIndexCoverDirection q i))
      (fderiv ℝ costaGaussNormal z (costaIndexCoverDirection q j)) =
      -costaIndexConformalShape q i j := by
  dsimp only
  let z := Quotient.out (q : CostaParameterTorus)
  let r := (Real.sqrt (costaConformalMetricFactor q))⁻¹
  let v : Fin 2 → ℂ := ![1, Complex.I]
  have hv (k : Fin 2) : costaIndexCoverDirection q k = r • v k := by
    fin_cases k <;> simp [costaIndexCoverDirection, r, v, Complex.orthonormalBasisOneI]
  have hh := costaGaussNormal_cover_weingarten (costa_chart_center_regular q) (v i) (v j)
  have hD : DifferentiableAt ℝ (fderiv ℝ costaEuclideanCover) z :=
    (((contDiffAt_costaEuclideanCover (costa_chart_center_regular q)).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : fderiv ℝ (fun y ↦ fderiv ℝ costaEuclideanCover y (v i)) z (v j) =
      fderiv ℝ (fderiv ℝ costaEuclideanCover) z (v j) (v i) := by
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  have hr : r^2 = (costaConformalMetricFactor q)⁻¹ := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (costaConformalMetricFactor_pos q).le]
  rw [he] at hh
  rw [real_inner_comm] at hh
  have hs : fderiv ℝ (fderiv ℝ costaEuclideanCover) z (v j) (v i) =
      fderiv ℝ (fderiv ℝ costaEuclideanCover) z (v i) (v j) :=
    ((contDiffAt_costaEuclideanCover (costa_chart_center_regular q)).isSymmSndFDerivAt
      (by norm_num) _ _)
  rw [hs] at hh
  rw [hv, hv]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [costaIndexConformalShape_eq, costaIndexScalarShape_cover]
  unfold costaIndexCoverShape
  have hconv (k : Fin 2) : (![(1 : ℂ), Complex.I] k) = v k := rfl
  rw [hconv, hconv]
  change r * (r * _) = _
  rw [show ∀ x : ℝ, r * (r*x) = r^2*x by intro x; ring, hr]
  change inner ℝ (fderiv ℝ costaEuclideanCover z (v i))
    (fderiv ℝ costaGaussNormal z (v j)) = _ at hh
  rw [hh]
  change _ = -((costaConformalMetricFactor q)⁻¹ *
    inner ℝ (costaGaussNormal z)
      (fderiv ℝ (fun y ↦ fderiv ℝ costaEuclideanCover y (v i)) z (v j)))
  rw [he, hs]
  ring

/-- The actual Costa covering immersion and Gauss normal give the
normal-graph area Hessian in its induced orthonormal directions. -/
theorem costaIndexCover_normalPatch_hessian (q : costaRegularTorusOpen)
    (u : ℂ → ℝ) (hu : DifferentiableAt ℝ u (Quotient.out (q : CostaParameterTorus))) :
    let z := Quotient.out (q : CostaParameterTorus)
    let v := costaIndexCoverDirection q 0
    let w := costaIndexCoverDirection q 1
    deriv (deriv (fun t : ℝ ↦
      let V := fderiv ℝ (indexNormalPatch costaEuclideanCover costaGaussNormal u t) z v
      let W := fderiv ℝ (indexNormalPatch costaEuclideanCover costaGaussNormal u t) z w
      Real.sqrt (inner ℝ V V * inner ℝ W W - (inner ℝ V W)^2))) 0 =
      (fderiv ℝ u z v)^2 + (fderiv ℝ u z w)^2 -
        costaSquaredSecondFundamentalForm q * (u z)^2 := by
  dsimp only
  let z := Quotient.out (q : CostaParameterTorus)
  let v := costaIndexCoverDirection q 0
  let w := costaIndexCoverDirection q 1
  have hz : z ∈ costaRegularParameters := costa_chart_center_regular q
  have hX := (contDiffAt_costaEuclideanCover hz).differentiableAt (by simp)
  have hN := (contDiffAt_costaGaussNormal hz).differentiableAt (by simp)
  have hn (k : Fin 2) : inner ℝ (costaGaussNormal z)
      (fderiv ℝ costaGaussNormal z (costaIndexCoverDirection q k)) = 0 := by
    rw [real_inner_comm]
    exact costaGaussNormal_derivative_orthogonal hz _
  have h := indexNormalPatch_area_hessian_of_pairings costaEuclideanCover costaGaussNormal u z v w
    (by simp [CostaAmbient]) (costaIndexConformalShape q 0 0) (costaIndexConformalShape q 0 1)
    hX hN hu (costaIndexCover_frame_orthonormal q) (hn 0) (hn 1)
    (costaIndexCover_weingarten q 0 0) (costaIndexCover_weingarten q 1 0 |>.trans
      (congrArg Neg.neg (costaIndexConformalShape_symm q)))
    (costaIndexCover_weingarten q 0 1)
    (by rw [costaIndexCover_weingarten, costaIndexConformalShape_trace]; ring)
  have hs : 2 * ((costaIndexConformalShape q 0 0)^2 +
      (costaIndexConformalShape q 0 1)^2) = costaSquaredSecondFundamentalForm q := by
    have hh := costaIndexConformalShape_norm q
    simp only [Fin.sum_univ_two, costaIndexConformalShape_symm,
      costaIndexConformalShape_trace] at hh
    nlinarith only [hh]
  rw [hs] at h
  exact h

end SteklovLean.Costa
