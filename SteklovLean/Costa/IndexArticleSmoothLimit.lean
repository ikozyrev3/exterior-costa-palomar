module

public import Mathlib.Analysis.Normed.Module.Normalize
public import SteklovLean.Costa.HessianComposition
public import SteklovLean.Costa.IndexMetricCurvature
public import SteklovLean.Costa.Statement.ChallengeBackground

@[expose] public section

/-! The article's smooth-on-compact convergence hypothesis, specialized to
the first two derivative levels required by the Jacobi form. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace Uniformity

namespace SteklovLean.Costa

/-- The cover-coordinate map of the article's deformed Costa surface. -/
def costaArticleBackgroundCoverMap (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) : ℂ → CostaChallenge.Space :=
  D.deform (u ε) ∘ CostaChallenge.costaSquareProjection

/-- The cover-coordinate map of the positioned background Costa surface. -/
def costaBackgroundPositionCoverMap (D : CostaChallenge.CostaBackground) :
    ℂ → CostaChallenge.Space :=
  D.position ∘ CostaChallenge.costaSquareProjection

/-- Away from the saddle and the three punctures, the Weierstrass derivative
in the article's position formula is nonzero. This is the regularity fact
needed to read its actual differential. -/
theorem costaIndex_wpPrime_ne_zero_of_regular_away_saddle {z : ℂ}
    (hz : z ∈ costaRegularParameters)
    (hsaddle : CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle) :
    wpPrime z ≠ 0 := by
  have hwp : wpPrime z ≠ 0 := by
    intro hzero
    rcases (wpPrime_zero_iff_half_periods hz.1).mp hzero with hs | h₁ | h₂
    · have hq : costaTorusProjection z = costaTorusProjection omega :=
        QuotientAddGroup.eq_iff_sub_mem.mpr hs
      have heq : CostaChallenge.costaSquareProjection z = CostaChallenge.costaSaddle := by
        simpa only [costaChallenge_projection, costaChallenge_saddle,
          costaChallenge_torus, costaTorusProjection] using hq
      exact hsaddle heq
    · exact hz.2.1 h₁
    · exact hz.2.2 h₂
  exact hwp

/-- The derivative of the actual positioned article map is its stated
Weierstrass differential, on every regular cover point away from the saddle. -/
theorem costaBackgroundPositionCoverMap_fderiv_apply
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (z : ℂ) (hz : CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular)
    (hsaddle : CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle)
    (v : ℂ) :
    fderiv ℝ (costaBackgroundPositionCoverMap D) z v =
      WithLp.toLp 2 (fun j : Fin 3 ↦ (CostaChallenge.costaPhi z j * v).re) := by
  have hzreg : z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain z).mp
    rw [← costaChallenge_regular]
    exact hz
  have hwp := costaIndex_wpPrime_ne_zero_of_regular_away_saddle hzreg hsaddle
  have hUopen : IsOpen
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular) := by
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain.preimage
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hzU : z ∈ CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular := hz
  have hcont : ContDiffAt ℝ ∞ (costaBackgroundPositionCoverMap D) z :=
    (D.position_smooth z hzU).contDiffAt (hUopen.mem_nhds hzU)
  have hF : HasFDerivAt (costaBackgroundPositionCoverMap D)
      (fderiv ℝ (costaBackgroundPositionCoverMap D) z) z :=
    (hcont.differentiableAt (by simp)).hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const v).const_add z
  have hchain := hF.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have hposition := costaChallenge_position_derivative hzreg hwp v
  have hpaths : (fun t : ℝ ↦ costaBackgroundPositionCoverMap D (z + (t : ℂ) * v)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ costaChallengePosition
        (CostaChallenge.costaSquareProjection (z + (t : ℂ) * v))) := by
    filter_upwards [] with t
    simp [costaBackgroundPositionCoverMap, harticle.1]
  have hposition' := hposition.congr_of_eventuallyEq hpaths
  have heq := hchain.unique hposition'
  exact heq

/-- The explicit Weierstrass directional data is injective on the actual
regular Costa cover; this is the nondegeneracy used below for the positioned
article map. -/
theorem costaChallenge_position_direction_injective
    (z : ℂ) (hz : z ∈ costaRegularParameters)
    (hsaddle : CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle) :
    Function.Injective
      (fun v : ℂ ↦ WithLp.toLp 2
        (fun j : Fin 3 ↦ (CostaChallenge.costaPhi z j * v).re)) := by
  have hwp := costaIndex_wpPrime_ne_zero_of_regular_away_saddle hz hsaddle
  have hphi : CostaChallenge.costaPhi z = saddleDifferential z := by
    rw [costaChallenge_phi]
    exact (saddleDifferential_eq_raw hz.1 hwp).symm
  intro v w hvw
  apply costaRealDifferential_injective hz
  ext j
  have hj := congrArg (fun x : WithLp 2 (Fin 3 → ℝ) ↦ x j) hvw
  simpa [saddleRealDifferential, hphi, Complex.reCLM_apply] using hj

/-- The actual first derivative remains an immersion away from the saddle:
its two coordinate tangent vectors are linearly independent. -/
theorem costaBackgroundPositionCoverMap_fderiv_injective
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (z : ℂ) (hz : CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular)
    (hsaddle : CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle) :
    Function.Injective (fderiv ℝ (costaBackgroundPositionCoverMap D) z) := by
  have hzreg : z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain z).mp
    rw [← costaChallenge_regular]
    exact hz
  have hEq (v : ℂ) : fderiv ℝ (costaBackgroundPositionCoverMap D) z v =
      WithLp.toLp 2 (fun j : Fin 3 ↦ (CostaChallenge.costaPhi z j * v).re) :=
    costaBackgroundPositionCoverMap_fderiv_apply D harticle z hz hsaddle v
  intro v w hvw
  apply costaChallenge_position_direction_injective z hzreg hsaddle
  calc
    WithLp.toLp 2 (fun j : Fin 3 ↦ (CostaChallenge.costaPhi z j * v).re) =
        fderiv ℝ (costaBackgroundPositionCoverMap D) z v :=
      (hEq v).symm
    _ = fderiv ℝ (costaBackgroundPositionCoverMap D) z w := hvw
    _ = WithLp.toLp 2 (fun j : Fin 3 ↦ (CostaChallenge.costaPhi z j * w).re) := hEq w

/-- The oriented coordinate tangent cross product of a positioned map. -/
def costaIndexCross (x y : CostaChallenge.Space) : CostaChallenge.Space :=
  WithLp.toLp 2 (crossProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j))

/-- The Euclidean oriented cross product is jointly continuous in its two
vector arguments. -/
theorem continuous_costaIndexCross :
    Continuous (fun p : CostaChallenge.Space × CostaChallenge.Space ↦
      costaIndexCross p.1 p.2) := by
  have hraw : Continuous (fun p : CostaChallenge.Space × CostaChallenge.Space ↦
      crossProduct (fun j : Fin 3 ↦ p.1 j) (fun j : Fin 3 ↦ p.2 j)) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp only [cross_apply] <;> fun_prop
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp hraw

/-- The normalized oriented cross product is a genuine Euclidean unit normal
to the two coordinate tangent vectors. -/
theorem costaIndex_normalizedCross_isUnitNormal
    (x y : CostaChallenge.Space) (hcross : costaIndexCross x y ≠ 0) :
    ‖NormedSpace.normalize (costaIndexCross x y)‖ = 1 ∧
      inner ℝ (NormedSpace.normalize (costaIndexCross x y)) x = 0 ∧
      inner ℝ (NormedSpace.normalize (costaIndexCross x y)) y = 0 := by
  have hleft : inner ℝ (costaIndexCross x y) x = 0 := by
    rw [costaIndexCross, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    exact dot_self_cross (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j)
  have hright : inner ℝ (costaIndexCross x y) y = 0 := by
    rw [costaIndexCross, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    exact dot_cross_self (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j)
  refine ⟨NormedSpace.norm_normalize hcross, ?_, ?_⟩
  · rw [NormedSpace.normalize, real_inner_smul_left, hleft]
    simp
  · rw [NormedSpace.normalize, real_inner_smul_left, hright]
    simp

/-- The squared tangent area is the Gram determinant in any two vectors of
the actual Euclidean target. -/
theorem costaIndexCross_norm_sq_gram (x y : CostaChallenge.Space) :
    ‖costaIndexCross x y‖ ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (costaIndexCross x y)]
  have hcross : inner ℝ (costaIndexCross x y) (costaIndexCross x y) =
      dotProduct (crossProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j))
        (crossProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j)) := by
    rw [costaIndexCross, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
  rw [hcross, cross_dot_cross]
  have hxx : dotProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ x j) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq x, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
  have hyy : dotProduct (fun j : Fin 3 ↦ y j) (fun j : Fin 3 ↦ y j) = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq y, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
  have hxy : dotProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j) = inner ℝ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm]
  have hyx : dotProduct (fun j : Fin 3 ↦ y j) (fun j : Fin 3 ↦ x j) = inner ℝ y x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm]
  rw [hxx, hyy, hxy, hyx, real_inner_comm]
  ring

/-- The metric determinant is exactly the squared area of the oriented
tangent parallelogram. -/
theorem costaIndexCross_gramDet (x y : CostaChallenge.Space) :
    indexMetricDet (inner ℝ x x) (inner ℝ x y) (inner ℝ y y) =
      ‖costaIndexCross x y‖ ^ 2 := by
  unfold indexMetricDet
  rw [real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y,
    ← costaIndexCross_norm_sq_gram]

/-- A C² map has a symmetric coordinate Hessian, hence its scalar second
form coefficients are symmetric for any fixed ambient covector. -/
theorem costaIndex_scalarSecondFormCoefficient_symmetric
    (F : ℂ → CostaChallenge.Space) (N : CostaChallenge.Space) (z v w : ℂ)
    (hF : ContDiffAt ℝ 2 F z) :
    inner ℝ N ((iteratedFDeriv ℝ 2 F z) ![v,w]) =
      inner ℝ N ((iteratedFDeriv ℝ 2 F z) ![w,v]) := by
  rw [(hF.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons]

/-- The exact inverse-metric contraction of a scalar second form. Its
denominator is the actual Gram determinant; immersion hypotheses are needed
before interpreting this value as geometric curvature. -/
def costaIndexSecondFormNormSqExact (a b c d e f : ℝ) : ℝ :=
  indexSecondFormNumerator a b c d e f / (indexMetricDet a b c) ^ 2

/-- The second-form potential multiplied by the coordinate area Jacobian.
On an immersed parametrization this is the exact area-weighted `|A|²`. -/
def costaIndexAreaWeightedSecondFormNormSqExact
    (a b c d e f : ℝ) : ℝ :=
  Real.sqrt (abs (indexMetricDet a b c)) *
    costaIndexSecondFormNormSqExact a b c d e f

/-- Euclidean cross-product area is bounded by the product of tangent lengths. -/
theorem costaIndexCross_norm_le (x y : CostaChallenge.Space) :
    ‖costaIndexCross x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hsq : ‖costaIndexCross x y‖ ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (costaIndexCross x y)]
    have hcross : inner ℝ (costaIndexCross x y) (costaIndexCross x y) =
        dotProduct (crossProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j))
          (crossProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j)) := by
      rw [costaIndexCross, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
    rw [hcross, cross_dot_cross]
    have hxx : dotProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ x j) = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq x, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
    have hyy : dotProduct (fun j : Fin 3 ↦ y j) (fun j : Fin 3 ↦ y j) = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq y, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
    have hxy : dotProduct (fun j : Fin 3 ↦ x j) (fun j : Fin 3 ↦ y j) = inner ℝ x y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [dotProduct_comm]
    have hyx : dotProduct (fun j : Fin 3 ↦ y j) (fun j : Fin 3 ↦ x j) = inner ℝ y x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [dotProduct_comm]
    rw [hxx, hyy, hxy, hyx, real_inner_comm]
    ring
  have hx : 0 ≤ ‖costaIndexCross x y‖ := norm_nonneg _
  have hy : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : ‖costaIndexCross x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (inner ℝ x y)]
  nlinarith [sq_nonneg (‖costaIndexCross x y‖ - ‖x‖ * ‖y‖)]

/-- Bilinearity and the cross-product norm bound give a quantitative estimate
for perturbing both tangent vectors. -/
theorem costaIndexCross_sub_norm_le
    (x₀ x₁ y₀ y₁ : CostaChallenge.Space) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hx₀ : ‖x₀‖ ≤ C) (hy₀ : ‖y₀‖ ≤ C)
    (hx : ‖x₁ - x₀‖ ≤ δ) (hy : ‖y₁ - y₀‖ ≤ δ) :
    ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ ≤ δ * (2*C + δ) := by
  have hy₁ : ‖y₁‖ ≤ C + δ := by
    calc
      ‖y₁‖ = ‖(y₁ - y₀) + y₀‖ := by congr 1; abel
      _ ≤ ‖y₁ - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ δ + C := add_le_add hy hy₀
      _ = C + δ := by ring
  have hdecomp : costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀ =
      costaIndexCross (x₁ - x₀) y₁ + costaIndexCross x₀ (y₁ - y₀) := by
    ext j
    fin_cases j <;> simp [costaIndexCross, cross_apply] <;> ring
  calc
    ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ =
        ‖costaIndexCross (x₁ - x₀) y₁ + costaIndexCross x₀ (y₁ - y₀)‖ := by rw [hdecomp]
    _ ≤ ‖costaIndexCross (x₁ - x₀) y₁‖ + ‖costaIndexCross x₀ (y₁ - y₀)‖ := norm_add_le _ _
    _ ≤ ‖x₁ - x₀‖ * ‖y₁‖ + ‖x₀‖ * ‖y₁ - y₀‖ :=
      add_le_add (costaIndexCross_norm_le _ _) (costaIndexCross_norm_le _ _)
    _ ≤ δ * (C + δ) + C * δ := add_le_add
      (mul_le_mul hx hy₁ (norm_nonneg _) hδ)
      (mul_le_mul hx₀ hy (norm_nonneg _) hC)
    _ = δ * (2*C + δ) := by ring

/-- Normalizing two nonzero vectors is quantitatively continuous when the
reference vector is bounded away from zero. -/
theorem costaIndex_normalize_sub_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖NormedSpace.normalize y - NormedSpace.normalize x‖ ≤
      2 * ‖y - x‖ / ‖x‖ := by
  let A : ℝ := ‖x‖
  let B : ℝ := ‖y‖
  have hA : 0 < A := hx
  have hB : 0 < B := hy
  have hcoeff : A⁻¹ + (A - B) / (A * B) = B⁻¹ := by
    field_simp
    ring
  have hdecomp : NormedSpace.normalize y - NormedSpace.normalize x =
      A⁻¹ • (y - x) + ((A - B) / (A * B)) • y := by
    change B⁻¹ • y - A⁻¹ • x = _
    rw [← hcoeff, add_smul, smul_sub]
    abel
  have hfirst : ‖A⁻¹ • (y - x)‖ = A⁻¹ * ‖y - x‖ := by
    calc
      ‖A⁻¹ • (y - x)‖ = ‖A⁻¹‖ * ‖y - x‖ := norm_smul _ _
      _ = A⁻¹ * ‖y - x‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hA.le)]
  have hsecond : ‖((A - B) / (A * B)) • y‖ = |A - B| / A := by
    have hden : 0 < A * B := mul_pos hA hB
    calc
      ‖((A - B) / (A * B)) • y‖ =
          ‖(A - B) / (A * B)‖ * ‖y‖ := norm_smul _ _
      _ = |(A - B) / (A * B)| * B := by rw [Real.norm_eq_abs]
      _ = (|A - B| / (A * B)) * B := by rw [abs_div, abs_of_pos hden]
      _ = |A - B| / A := by field_simp
  have hnormdiff : |A - B| ≤ ‖y - x‖ := by
    simpa [A, B, abs_sub_comm] using abs_norm_sub_norm_le y x
  calc
    ‖NormedSpace.normalize y - NormedSpace.normalize x‖ =
        ‖A⁻¹ • (y - x) + ((A - B) / (A * B)) • y‖ := by rw [hdecomp]
    _ ≤ ‖A⁻¹ • (y - x)‖ + ‖((A - B) / (A * B)) • y‖ := norm_add_le _ _
    _ = A⁻¹ * ‖y - x‖ + |A - B| / A := by rw [hfirst, hsecond]
    _ ≤ ‖y - x‖ / A + A⁻¹ * ‖y - x‖ := by
      calc
        _ = |A - B| / A + A⁻¹ * ‖y - x‖ := by ring
        _ ≤ ‖y - x‖ / A + A⁻¹ * ‖y - x‖ :=
          add_le_add (div_le_div_of_nonneg_right hnormdiff hA.le) (le_of_eq rfl)
        _ = _ := by ring
    _ = 2 * ‖y - x‖ / ‖x‖ := by dsimp [A]; ring

def costaIndexPositionTangentCross (D : CostaChallenge.CostaBackground) (z : ℂ) :
    CostaChallenge.Space :=
  costaIndexCross (fderiv ℝ (costaBackgroundPositionCoverMap D) z 1)
    (fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I)

/-- The actual article-position tangent plane has nonzero oriented area on
every regular compact patch under consideration. -/
theorem costaIndexPositionTangentCross_ne_zero
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (z : ℂ) (hz : CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular)
    (hsaddle : CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle) :
    costaIndexPositionTangentCross D z ≠ 0 := by
  have hL := costaBackgroundPositionCoverMap_fderiv_injective D harticle z hz hsaddle
  let L : ℂ →ₗ[ℝ] CostaChallenge.Space := (fderiv ℝ
    (costaBackgroundPositionCoverMap D) z).toLinearMap
  let E : CostaChallenge.Space ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hbasis : LinearIndependent ℝ (fun i : Fin 2 => (![1, Complex.I] : Fin 2 → ℂ) i) := by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent
  have hELe : Function.Injective (E.toLinearMap.comp L) := E.injective.comp hL
  have hker : LinearMap.ker (E.toLinearMap.comp L) = ⊥ := LinearMap.ker_eq_bot.mpr hELe
  have hli := hbasis.map' (E.toLinearMap.comp L) hker
  have hli' : LinearIndependent ℝ
      ![E ((fderiv ℝ (costaBackgroundPositionCoverMap D) z) 1),
        E ((fderiv ℝ (costaBackgroundPositionCoverMap D) z) Complex.I)] := by
    change LinearIndependent ℝ (fun i : Fin 2 ↦ E (L (![1, Complex.I] i)) ) at hli
    have hfamily : (fun i : Fin 2 ↦ E (L (![1, Complex.I] i))) =
        ![E (L 1), E (L Complex.I)] := by
      funext i
      fin_cases i <;> simp
    rw [hfamily] at hli
    exact hli
  have hliPi : LinearIndependent ℝ
      ![fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1 j,
        fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I j] := by
    simpa [E, WithLp.coe_linearEquiv] using hli'
  have hcross : crossProduct
      (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1 j)
      (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I j) ≠ 0 := by
    exact (crossProduct_ne_zero_iff_linearIndependent).mpr hliPi
  intro h
  apply hcross
  change WithLp.toLp 2 (crossProduct
    (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1 j)
    (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I j)) = 0 at h
  apply WithLp.toLp_injective 2
  simpa using h

/-- The actual tangent cross-product norm is continuous on the regular cover
domain. -/
theorem costaIndexPositionTangentCross_norm_continuousOn
    (D : CostaChallenge.CostaBackground) :
    ContinuousOn (fun z : ℂ ↦ ‖costaIndexPositionTangentCross D z‖)
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular) := by
  let U : Set ℂ := CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular
  have hUopen : IsOpen U := by
    change IsOpen
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular)
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain.preimage
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hbaseC1 : ContDiffOn ℝ 1 (costaBackgroundPositionCoverMap D) U := by
    change ContDiffOn ℝ 1 (D.position ∘ CostaChallenge.costaSquareProjection) U
    exact D.position_smooth.of_le (by norm_num)
  have hbaseDeriv : ContinuousOn
      (fderiv ℝ (costaBackgroundPositionCoverMap D)) U :=
    hbaseC1.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hT1 : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1) U :=
    hbaseDeriv.clm_apply continuousOn_const
  have hTI : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I) U :=
    hbaseDeriv.clm_apply continuousOn_const
  have hT1coord (j : Fin 3) : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1 j) U :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn hT1
  have hTIcoord (j : Fin 3) : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I j) U :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn hTI
  have hcross : ContinuousOn
      (fun z : ℂ ↦ crossProduct
        (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1 j)
        (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I j)) U := by
    apply continuousOn_pi.2
    intro j
    fin_cases j <;> simp [cross_apply] <;> fun_prop
  have htoLp : ContinuousOn
      (fun z : ℂ ↦ WithLp.toLp 2
        (crossProduct
          (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1 j)
          (fun j : Fin 3 ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I j))) U :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp_continuousOn hcross
  simpa [costaIndexPositionTangentCross, costaIndexCross] using htoLp.norm

/-- On a compact regular cover patch away from the saddle, the actual
positioned Costa immersion has a uniform positive tangent-area lower bound.
This supplies the denominator bound for normalizing nearby article tangents. -/
theorem costaIndexPositionTangentCross_norm_lower_bound
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ K, κ ≤ ‖costaIndexPositionTangentCross D z‖ := by
  have hKsub : K ⊆ CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular :=
    fun z hz ↦ (haway hz).1
  have hcont :=
    (costaIndexPositionTangentCross_norm_continuousOn D).mono hKsub
  obtain ⟨κ, hκ, hκbound⟩ := hK.exists_forall_le' hcont fun z hz ↦ by
    have hcross := costaIndexPositionTangentCross_ne_zero D harticle z
      (haway hz).1 (haway hz).2
    exact norm_pos_iff.mpr hcross
  exact ⟨κ, hκ, hκbound⟩

/-- The oriented tangent cross product for the actual variable-time article
deformation. -/
def costaArticleBackgroundTangentCross (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (z : ℂ) :
    CostaChallenge.Space :=
  costaIndexCross (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1)
    (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I)

/-- The article's smooth convergence clause gives uniform convergence of the
maps and their first two Fréchet derivatives on every compact cover patch
away from the saddle and the three punctures. The regularity statement is
retained at each positive small scale. -/
theorem costaBackground_smoothLimit_C2_eventually
    (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle})
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∀ z ∈ K, ContDiffAt ℝ ∞ (costaArticleBackgroundCoverMap D u ε) z) ∧
      ∀ z ∈ K, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n (costaArticleBackgroundCoverMap D u ε) z -
          iteratedFDeriv ℝ n (costaBackgroundPositionCoverMap D) z‖ < δ := by
  have h0 := hlimit K hK haway 0 δ hδ
  have h1 := hlimit K hK haway 1 δ hδ
  have h2 := hlimit K hK haway 2 δ hδ
  filter_upwards [h0, h1, h2] with ε h0 h1 h2
  refine ⟨?_, ?_⟩
  · simpa [costaArticleBackgroundCoverMap] using h0.1
  · intro z hz n hn
    interval_cases n
    · simpa [costaArticleBackgroundCoverMap, costaBackgroundPositionCoverMap] using h0.2 z hz
    · simpa [costaArticleBackgroundCoverMap, costaBackgroundPositionCoverMap] using h1.2 z hz
    · simpa [costaArticleBackgroundCoverMap, costaBackgroundPositionCoverMap] using h2.2 z hz

/-- Evaluation of the article's uniform first and second derivative bounds on
unit coordinate directions. These are the actual tangent and Hessian jets
used to form the pulled-back metric and second fundamental form. -/
theorem costaBackground_smoothLimit_coordinateJets_eventually
    (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle})
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∀ z ∈ K, ∀ v : ℂ, ‖v‖ ≤ 1 →
        ‖fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z v -
          fderiv ℝ (costaBackgroundPositionCoverMap D) z v‖ < δ) ∧
      ∀ z ∈ K, ∀ v w : ℂ, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        ‖(iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z) ![v,w] -
          (iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z) ![v,w]‖ < δ := by
  have h1 := hlimit K hK haway 1 δ hδ
  have h2 := hlimit K hK haway 2 δ hδ
  filter_upwards [h1, h2] with ε h1 h2
  constructor
  · intro z hz v hv
    have hnorm : ‖iteratedFDeriv ℝ 1 (costaArticleBackgroundCoverMap D u ε) z -
        iteratedFDeriv ℝ 1 (costaBackgroundPositionCoverMap D) z‖ < δ := by
      simpa [costaArticleBackgroundCoverMap, costaBackgroundPositionCoverMap] using h1.2 z hz
    have hEval : ‖fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z v -
        fderiv ℝ (costaBackgroundPositionCoverMap D) z v‖ ≤
        ‖iteratedFDeriv ℝ 1 (costaArticleBackgroundCoverMap D u ε) z -
          iteratedFDeriv ℝ 1 (costaBackgroundPositionCoverMap D) z‖ * ‖v‖ := by
      have h := (iteratedFDeriv ℝ 1 (costaArticleBackgroundCoverMap D u ε) z -
        iteratedFDeriv ℝ 1 (costaBackgroundPositionCoverMap D) z).le_opNorm ![v]
      simpa only [iteratedFDeriv_one_apply, sub_apply, Matrix.cons_val_zero,
        Fin.prod_univ_one, one_mul] using h
    calc
      _ ≤ ‖iteratedFDeriv ℝ 1 (costaArticleBackgroundCoverMap D u ε) z -
          iteratedFDeriv ℝ 1 (costaBackgroundPositionCoverMap D) z‖ * ‖v‖ := hEval
      _ ≤ ‖iteratedFDeriv ℝ 1 (costaArticleBackgroundCoverMap D u ε) z -
          iteratedFDeriv ℝ 1 (costaBackgroundPositionCoverMap D) z‖ * 1 :=
        mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ < δ := by simpa using hnorm
  · intro z hz v w hv hw
    have hnorm : ‖iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z -
        iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z‖ < δ := by
      simpa [costaArticleBackgroundCoverMap, costaBackgroundPositionCoverMap] using h2.2 z hz
    have hEval : ‖(iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z -
        iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z) ![v,w]‖ ≤
        ‖iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z -
          iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z‖ * (‖v‖ * ‖w‖) := by
      have h := (iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z -
        iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z).le_opNorm ![v,w]
      simpa only [sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] using h
    have hprod : ‖v‖ * ‖w‖ ≤ 1 := by
      calc
        ‖v‖ * ‖w‖ ≤ 1 * 1 := mul_le_mul hv hw (norm_nonneg w) (by norm_num)
        _ = 1 := by norm_num
    have hlt : ‖(iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z -
        iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z) ![v,w]‖ < δ := by
      calc
        _ ≤ ‖iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z -
            iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z‖ * 1 :=
          le_trans hEval (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        _ < δ := by simpa using hnorm
    simpa only [sub_apply] using hlt

/-- A uniform first-jet error controls the induced-metric coefficients,
provided the limiting tangents are uniformly bounded. The estimate records
the bilinear error rather than treating it as an unquantified continuity
claim. -/
theorem costaIndex_innerGramCoefficient_close
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ x₁ y₀ y₁ : E) (C δ : ℝ) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ)
    (hx₀ : ‖x₀‖ ≤ C) (hy₀ : ‖y₀‖ ≤ C)
    (hx : ‖x₁ - x₀‖ ≤ δ) (hy : ‖y₁ - y₀‖ ≤ δ) :
    |inner ℝ x₁ y₁ - inner ℝ x₀ y₀| ≤ δ * (2*C + δ) := by
  have hy₁ : ‖y₁‖ ≤ C + δ := by
    calc
      ‖y₁‖ = ‖(y₁ - y₀) + y₀‖ := by congr 1; abel
      _ ≤ ‖y₁ - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ δ + C := add_le_add hy hy₀
      _ = C + δ := by ring
  have hdecomp : inner ℝ x₁ y₁ - inner ℝ x₀ y₀ =
      inner ℝ (x₁ - x₀) y₁ + inner ℝ x₀ (y₁ - y₀) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  calc
    |inner ℝ x₁ y₁ - inner ℝ x₀ y₀| =
        |inner ℝ (x₁ - x₀) y₁ + inner ℝ x₀ (y₁ - y₀)| := by rw [hdecomp]
    _ ≤ |inner ℝ (x₁ - x₀) y₁| + |inner ℝ x₀ (y₁ - y₀)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_add_le (inner ℝ (x₁ - x₀) y₁) (inner ℝ x₀ (y₁ - y₀)))
    _ ≤ ‖x₁ - x₀‖ * ‖y₁‖ + ‖x₀‖ * ‖y₁ - y₀‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ δ * (C + δ) + C * δ := add_le_add
      (mul_le_mul hx hy₁ (norm_nonneg _) hδ)
      (mul_le_mul hx₀ hy (norm_nonneg _) hC)
    _ = δ * (2*C + δ) := by ring

/-- The first fundamental form of the article's deformed parametrization
converges uniformly on compact regular patches, as a direct consequence of
the stated smooth-on-compact limit. The base tangent bound is obtained from
the background's actual `position_smooth` field on that compact patch. -/
theorem costaBackground_smoothLimit_metricCoefficient_tendsto
    (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle})
    (v w : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K,
        |inner ℝ
            (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z v)
            (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z w) -
          inner ℝ
            (fderiv ℝ (costaBackgroundPositionCoverMap D) z v)
            (fderiv ℝ (costaBackgroundPositionCoverMap D) z w)| < η := by
  intro η hη
  let U : Set ℂ := CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular
  have hUopen : IsOpen U := by
    change IsOpen
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular)
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain.preimage
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hKsub : K ⊆ U := by
    intro z hz
    exact (haway hz).1
  have hbaseC1 : ContDiffOn ℝ 1 (costaBackgroundPositionCoverMap D) U := by
    change ContDiffOn ℝ 1 (D.position ∘ CostaChallenge.costaSquareProjection) U
    exact D.position_smooth.of_le (by norm_num)
  have hbaseDeriv : ContinuousOn
      (fderiv ℝ (costaBackgroundPositionCoverMap D)) U :=
    hbaseC1.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hbaseDerivNorm : ContinuousOn
      (fun z ↦ ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z‖) K :=
    hbaseDeriv.norm.mono hKsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hbaseDerivNorm
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hderivBound (z : ℂ) (hz : z ∈ K) :
      ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z‖ ≤ C := by
    have h := hM z hz
    have h' : ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z‖ ≤ M := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
    exact h'.trans (le_max_left _ _)
  have hbaseVectorBound (z : ℂ) (hz : z ∈ K) (a : ℂ) (ha : ‖a‖ ≤ 1) :
      ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z a‖ ≤ C := by
    calc
      ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z a‖ ≤
          ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z‖ * ‖a‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖a‖ := mul_le_mul_of_nonneg_right (hderivBound z hz) (norm_nonneg _)
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left ha hC
      _ = C := by ring
  let δ : ℝ := min 1 (η / (2 * (2*C + 1)))
  have hden : 0 < 2 * (2*C + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη hden)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδupper : δ ≤ η / (2 * (2*C + 1)) := min_le_right _ _
  have herror : δ * (2*C + δ) ≤ η / 2 := by
    calc
      δ * (2*C + δ) ≤ δ * (2*C + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
      _ ≤ (η / (2*(2*C+1))) * (2*C+1) :=
        mul_le_mul_of_nonneg_right hδupper (by positivity)
      _ = η / 2 := by field_simp [ne_of_gt hden]
  filter_upwards [costaBackground_smoothLimit_coordinateJets_eventually
    D u hlimit K hK haway δ hδ] with ε hjets z hz
  have hx : ‖fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z v -
      fderiv ℝ (costaBackgroundPositionCoverMap D) z v‖ ≤ δ :=
    (hjets.1 z hz v hv).le
  have hy : ‖fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z w -
      fderiv ℝ (costaBackgroundPositionCoverMap D) z w‖ ≤ δ :=
    (hjets.1 z hz w hw).le
  have hgram := costaIndex_innerGramCoefficient_close
    (fderiv ℝ (costaBackgroundPositionCoverMap D) z v)
    (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z v)
    (fderiv ℝ (costaBackgroundPositionCoverMap D) z w)
    (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z w)
    C δ hC (le_of_lt hδ) (hbaseVectorBound z hz v hv) (hbaseVectorBound z hz w hw) hx hy
  have hstrict : δ * (2*C + δ) < η := by linarith
  exact hgram.trans_lt hstrict

/-- Smooth convergence and actual background immersion imply that the
deformed article parametrizations remain immersions uniformly on a fixed
compact regular patch for all sufficiently small positive parameters. -/
theorem costaBackground_smoothLimit_deformedTangentCross_norm_lower_bound
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K, κ ≤ ‖costaArticleBackgroundTangentCross D u ε z‖ := by
  obtain ⟨κ₀, hκ₀, hκ₀bound⟩ :=
    costaIndexPositionTangentCross_norm_lower_bound D harticle K hK haway
  let U : Set ℂ := CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular
  have hUopen : IsOpen U := by
    change IsOpen
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular)
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain.preimage
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hKsub : K ⊆ U := fun z hz ↦ (haway hz).1
  have hbaseC1 : ContDiffOn ℝ 1 (costaBackgroundPositionCoverMap D) U := by
    change ContDiffOn ℝ 1 (D.position ∘ CostaChallenge.costaSquareProjection) U
    exact D.position_smooth.of_le (by norm_num)
  have hbaseDeriv : ContinuousOn
      (fderiv ℝ (costaBackgroundPositionCoverMap D)) U :=
    hbaseC1.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hT1 : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1) U :=
    hbaseDeriv.clm_apply continuousOn_const
  have hTI : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I) U :=
    hbaseDeriv.clm_apply continuousOn_const
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hT1.norm.mono hKsub)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (hTI.norm.mono hKsub)
  let C : ℝ := max (max M₁ 0) (max M₂ 0)
  have hC : 0 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC₁ : M₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : M₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbaseBound₁ (z : ℂ) (hz : z ∈ K) :
      ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z 1‖ ≤ C := by
    have hm := hM₁ z hz
    have hm' : ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z 1‖ ≤ M₁ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hm
    exact hm'.trans hC₁
  have hbaseBoundI (z : ℂ) (hz : z ∈ K) :
      ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I‖ ≤ C := by
    have hm := hM₂ z hz
    have hm' : ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I‖ ≤ M₂ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hm
    exact hm'.trans hC₂
  let δ : ℝ := min 1 (κ₀ / (4 * (2*C + 1)))
  have hden : 0 < 4 * (2*C + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hκ₀ hden)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδupper : δ ≤ κ₀ / (4 * (2*C + 1)) := min_le_right _ _
  have herror : δ * (2*C + δ) ≤ κ₀ / 4 := by
    calc
      δ * (2*C + δ) ≤ δ * (2*C + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
      _ ≤ (κ₀ / (4 * (2*C+1))) * (2*C+1) :=
        mul_le_mul_of_nonneg_right hδupper (by positivity)
      _ = κ₀ / 4 := by field_simp [ne_of_gt (by positivity : 2*C+1 > 0)]
  refine ⟨κ₀ / 2, by positivity, ?_⟩
  filter_upwards [costaBackground_smoothLimit_coordinateJets_eventually
      D u hlimit K hK haway δ hδ] with ε hjets
  intro z hz
  let x₀ := fderiv ℝ (costaBackgroundPositionCoverMap D) z 1
  let x₁ := fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1
  let y₀ := fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I
  let y₁ := fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I
  have hx : ‖x₁ - x₀‖ ≤ δ := by
    exact (hjets.1 z hz 1 (by norm_num)).le
  have hy : ‖y₁ - y₀‖ ≤ δ := by
    exact (hjets.1 z hz Complex.I (by norm_num)).le
  have hcross : ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ ≤
      δ * (2*C + δ) :=
    costaIndexCross_sub_norm_le x₀ x₁ y₀ y₁ C δ hC (le_of_lt hδ)
      (hbaseBound₁ z hz) (hbaseBoundI z hz) hx hy
  have hreverse : ‖costaIndexCross x₀ y₀‖ ≤
      ‖costaIndexCross x₁ y₁‖ + ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ := by
    have hnorm : ‖costaIndexCross x₀ y₀ - costaIndexCross x₁ y₁‖ =
        ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ := by
      have hneg : costaIndexCross x₀ y₀ - costaIndexCross x₁ y₁ =
          -(costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀) := by abel
      rw [hneg, norm_neg]
    calc
      _ = ‖costaIndexCross x₁ y₁ +
          (costaIndexCross x₀ y₀ - costaIndexCross x₁ y₁)‖ := by congr 1 <;> abel
      _ ≤ ‖costaIndexCross x₁ y₁‖ +
          ‖costaIndexCross x₀ y₀ - costaIndexCross x₁ y₁‖ := norm_add_le _ _
      _ = _ := by rw [hnorm]
  have hbase : κ₀ ≤ ‖costaIndexCross x₀ y₀‖ := by
    simpa [x₀, y₀, costaIndexPositionTangentCross] using hκ₀bound z hz
  have htarget : κ₀ / 2 ≤ ‖costaIndexCross x₁ y₁‖ := by
    have hcross' : ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ ≤ κ₀ / 4 :=
      hcross.trans herror
    have hsum := add_le_add_left hcross' ‖costaIndexCross x₁ y₁‖
    linarith
  simpa [costaArticleBackgroundTangentCross, x₁, y₁] using htarget

/-- The article's tangent cross products converge uniformly on every compact
regular cover patch under the stated first-jet limit. -/
theorem costaBackground_smoothLimit_tangentCross_uniformly_tendsto
    (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K,
        ‖costaArticleBackgroundTangentCross D u ε z - costaIndexPositionTangentCross D z‖ < η := by
  intro η hη
  let U : Set ℂ := CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular
  have hUopen : IsOpen U := by
    change IsOpen
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular)
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain.preimage
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hKsub : K ⊆ U := fun z hz ↦ (haway hz).1
  have hbaseC1 : ContDiffOn ℝ 1 (costaBackgroundPositionCoverMap D) U := by
    change ContDiffOn ℝ 1 (D.position ∘ CostaChallenge.costaSquareProjection) U
    exact D.position_smooth.of_le (by norm_num)
  have hbaseDeriv : ContinuousOn
      (fderiv ℝ (costaBackgroundPositionCoverMap D)) U :=
    hbaseC1.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hT1 : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z 1) U :=
    hbaseDeriv.clm_apply continuousOn_const
  have hTI : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I) U :=
    hbaseDeriv.clm_apply continuousOn_const
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hT1.norm.mono hKsub)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (hTI.norm.mono hKsub)
  let C : ℝ := max (max M₁ 0) (max M₂ 0)
  have hC : 0 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC₁ : M₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : M₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbaseBound₁ (z : ℂ) (hz : z ∈ K) :
      ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z 1‖ ≤ C := by
    have hm := hM₁ z hz
    have hm' : ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z 1‖ ≤ M₁ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hm
    exact hm'.trans hC₁
  have hbaseBoundI (z : ℂ) (hz : z ∈ K) :
      ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I‖ ≤ C := by
    have hm := hM₂ z hz
    have hm' : ‖fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I‖ ≤ M₂ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hm
    exact hm'.trans hC₂
  let δ : ℝ := min 1 (η / (2 * (2*C + 1)))
  have hden : 0 < 2 * (2*C + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη hden)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδupper : δ ≤ η / (2 * (2*C + 1)) := min_le_right _ _
  have herror : δ * (2*C + δ) ≤ η / 2 := by
    calc
      δ * (2*C + δ) ≤ δ * (2*C + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hδone]) (le_of_lt hδ)
      _ ≤ (η / (2*(2*C+1))) * (2*C+1) :=
        mul_le_mul_of_nonneg_right hδupper (by positivity)
      _ = η / 2 := by field_simp [ne_of_gt (by positivity : 2*C+1 > 0)]
  filter_upwards [costaBackground_smoothLimit_coordinateJets_eventually
      D u hlimit K hK haway δ hδ] with ε hjets
  intro z hz
  let x₀ := fderiv ℝ (costaBackgroundPositionCoverMap D) z 1
  let x₁ := fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1
  let y₀ := fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I
  let y₁ := fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I
  have hx : ‖x₁ - x₀‖ ≤ δ := (hjets.1 z hz 1 (by norm_num)).le
  have hy : ‖y₁ - y₀‖ ≤ δ := (hjets.1 z hz Complex.I (by norm_num)).le
  have hcross : ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ ≤
      δ * (2*C + δ) :=
    costaIndexCross_sub_norm_le x₀ x₁ y₀ y₁ C δ hC (le_of_lt hδ)
      (hbaseBound₁ z hz) (hbaseBoundI z hz) hx hy
  have hstrict : δ * (2*C + δ) < η := by linarith
  have hresult : ‖costaIndexCross x₁ y₁ - costaIndexCross x₀ y₀‖ < η :=
    hcross.trans_lt hstrict
  simpa [costaArticleBackgroundTangentCross, costaIndexPositionTangentCross,
    x₁, y₁, x₀, y₀] using hresult

def costaArticleBackgroundUnitNormal (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (z : ℂ) :
    CostaChallenge.Space :=
  NormedSpace.normalize (costaArticleBackgroundTangentCross D u ε z)

def costaBackgroundPositionUnitNormal (D : CostaChallenge.CostaBackground) (z : ℂ) :
    CostaChallenge.Space :=
  NormedSpace.normalize (costaIndexPositionTangentCross D z)

/-- The normalized normals of the actual deformed maps converge uniformly
on compact regular patches away from the saddle and punctures. -/
theorem costaBackground_smoothLimit_unitNormal_uniformly_tendsto
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K,
        ‖costaArticleBackgroundUnitNormal D u ε z - costaBackgroundPositionUnitNormal D z‖ < η := by
  obtain ⟨κ₀, hκ₀, hκ₀bound⟩ :=
    costaIndexPositionTangentCross_norm_lower_bound D harticle K hK haway
  intro η hη
  let δ : ℝ := η * κ₀ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hratio : 2 * δ / κ₀ < η := by
    dsimp [δ]
    field_simp [ne_of_gt hκ₀]
    linarith
  obtain ⟨κ₁, hκ₁, hlowereventually⟩ :=
    costaBackground_smoothLimit_deformedTangentCross_norm_lower_bound
      D harticle u hlimit K hK haway
  filter_upwards
    [costaBackground_smoothLimit_tangentCross_uniformly_tendsto D u hlimit K hK haway
        δ hδ,
      hlowereventually] with ε hcross hlower z hz
  let x₀ := costaIndexPositionTangentCross D z
  let x₁ := costaArticleBackgroundTangentCross D u ε z
  have hx₀ : 0 < ‖x₀‖ := lt_of_lt_of_le hκ₀ (hκ₀bound z hz)
  have hx₁ : 0 < ‖x₁‖ := by
    have hlo := hlower z hz
    exact lt_of_lt_of_le hκ₁ hlo
  have hnorm := costaIndex_normalize_sub_norm_le x₀ x₁ hx₀ hx₁
  have hdifference : ‖x₁ - x₀‖ < δ := by
    simpa [x₀, x₁] using hcross z hz
  have hnormle : ‖NormedSpace.normalize x₁ - NormedSpace.normalize x₀‖ ≤
      2 * ‖x₁ - x₀‖ / κ₀ := by
    calc
      _ ≤ 2 * ‖x₁ - x₀‖ / ‖x₀‖ := hnorm
      _ ≤ 2 * ‖x₁ - x₀‖ / κ₀ := by
        apply div_le_div_of_nonneg_left
        · positivity
        · exact hκ₀
        · exact hκ₀bound z hz
  have hstrict : 2 * ‖x₁ - x₀‖ / κ₀ < η := by
    calc
      2 * ‖x₁ - x₀‖ / κ₀ < 2 * δ / κ₀ := by
        apply div_lt_div_of_pos_right _ hκ₀
        exact mul_lt_mul_of_pos_left hdifference (by norm_num)
      _ < η := hratio
  have hresult := hnormle.trans_lt hstrict
  simpa [costaArticleBackgroundUnitNormal, costaBackgroundPositionUnitNormal,
    x₀, x₁] using hresult

def costaArticleBackgroundSecondFormCoefficient (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (z v w : ℂ) : ℝ :=
  inner ℝ (costaArticleBackgroundUnitNormal D u ε z)
    ((iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z) ![v,w])

def costaBackgroundPositionSecondFormCoefficient
    (D : CostaChallenge.CostaBackground) (z v w : ℂ) : ℝ :=
  inner ℝ (costaBackgroundPositionUnitNormal D z)
    ((iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z) ![v,w])

/-- The area-weighted curvature density of the actual deformed article
cover map, computed from its induced metric and normalized-cross second
form coefficients. -/
def costaArticleBackgroundAreaWeightedCurvatureDensity
    (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (z : ℂ) : ℝ :=
  costaIndexAreaWeightedSecondFormNormSqExact
    (inner ℝ (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1)
      (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1))
    (inner ℝ (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1)
      (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I))
    (inner ℝ (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I)
      (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I))
    (costaArticleBackgroundSecondFormCoefficient D u ε z 1 1)
    (costaArticleBackgroundSecondFormCoefficient D u ε z 1 Complex.I)
    (costaArticleBackgroundSecondFormCoefficient D u ε z Complex.I Complex.I)

/-- The corresponding exact curvature density of the positioned Costa
cover map, with the same carrier, target, and coordinate directions. -/
def costaBackgroundPositionAreaWeightedCurvatureDensity
    (D : CostaChallenge.CostaBackground) (z : ℂ) : ℝ :=
  costaIndexAreaWeightedSecondFormNormSqExact
    (inner ℝ (fderiv ℝ (costaBackgroundPositionCoverMap D) z 1)
      (fderiv ℝ (costaBackgroundPositionCoverMap D) z 1))
    (inner ℝ (fderiv ℝ (costaBackgroundPositionCoverMap D) z 1)
      (fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I))
    (inner ℝ (fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I)
      (fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I))
    (costaBackgroundPositionSecondFormCoefficient D z 1 1)
    (costaBackgroundPositionSecondFormCoefficient D z 1 Complex.I)
    (costaBackgroundPositionSecondFormCoefficient D z Complex.I Complex.I)

/-- The six actual metric and scalar second-form coefficients of the
positioned Costa cover parametrization in the fixed directions `1` and `I`. -/
def costaBackgroundPositionCurvatureCoefficients
    (D : CostaChallenge.CostaBackground) (z : ℂ) : Fin 6 → ℝ := ![
  inner ℝ (fderiv ℝ (costaBackgroundPositionCoverMap D) z 1)
    (fderiv ℝ (costaBackgroundPositionCoverMap D) z 1),
  inner ℝ (fderiv ℝ (costaBackgroundPositionCoverMap D) z 1)
    (fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I),
  inner ℝ (fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I)
    (fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I),
  costaBackgroundPositionSecondFormCoefficient D z 1 1,
  costaBackgroundPositionSecondFormCoefficient D z 1 Complex.I,
  costaBackgroundPositionSecondFormCoefficient D z Complex.I Complex.I]

/-- The six corresponding coefficients of the deformed article cover
parametrization at scale `ε`. -/
def costaArticleBackgroundCurvatureCoefficients
    (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (z : ℂ) : Fin 6 → ℝ := ![
  inner ℝ (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1)
    (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1),
  inner ℝ (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1)
    (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I),
  inner ℝ (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I)
    (fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I),
  costaArticleBackgroundSecondFormCoefficient D u ε z 1 1,
  costaArticleBackgroundSecondFormCoefficient D u ε z 1 Complex.I,
  costaArticleBackgroundSecondFormCoefficient D u ε z Complex.I Complex.I]

/-- The coefficient vector for a parametrized surface and a chosen unit-normal
field, expressed through its actual first and second Fréchet derivatives. -/
def costaIndexCurvatureCoefficientVector
    (F : ℂ → CostaChallenge.Space) (N : ℂ → CostaChallenge.Space)
    (z : ℂ) : Fin 6 → ℝ := ![
  inner ℝ (fderiv ℝ F z 1) (fderiv ℝ F z 1),
  inner ℝ (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I),
  inner ℝ (fderiv ℝ F z Complex.I) (fderiv ℝ F z Complex.I),
  inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![1, 1]),
  inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![1, Complex.I]),
  inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![Complex.I, Complex.I])]

/-- The exact area-weighted contraction is continuous at any coefficient vector
whose actual induced metric determinant is nonzero. -/
theorem costaIndexAreaWeightedSecondFormNormSqExact_continuousAt
    (q : Fin 6 → ℝ)
    (hdet : indexMetricDet (q 0) (q 1) (q 2) ≠ 0) :
    ContinuousAt
      (fun r : Fin 6 → ℝ => costaIndexAreaWeightedSecondFormNormSqExact
        (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) q := by
  change ContinuousAt (fun r : Fin 6 → ℝ =>
    Real.sqrt (abs (indexMetricDet (r 0) (r 1) (r 2))) *
      (indexSecondFormNumerator (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) /
        (indexMetricDet (r 0) (r 1) (r 2)) ^ 2)) q
  have hden : (indexMetricDet (q 0) (q 1) (q 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  have hdetCont : ContinuousAt
      (fun r : Fin 6 → ℝ => indexMetricDet (r 0) (r 1) (r 2)) q := by
    unfold indexMetricDet
    fun_prop
  have hnumCont : ContinuousAt
      (fun r : Fin 6 → ℝ => indexSecondFormNumerator
        (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) q := by
    unfold indexSecondFormNumerator
    fun_prop
  have hsqrtCont : ContinuousAt
      (fun r : Fin 6 → ℝ =>
        Real.sqrt (abs (indexMetricDet (r 0) (r 1) (r 2)))) q := by
    fun_prop
  exact hsqrtCont.mul (hnumCont.div (hdetCont.pow 2) hden)

/-- C3 regularity of a parametrization and continuity of its chosen normal
make all six actual metric and scalar second-form coefficients continuous. -/
theorem costaIndex_curvatureCoefficientVector_continuousOn
    (F N : ℂ → CostaChallenge.Space) (K : Set ℂ)
    (hF : ∀ z ∈ K, ContDiffAt ℝ 3 F z)
    (hN : ContinuousOn N K) :
    ContinuousOn (costaIndexCurvatureCoefficientVector F N) K := by
  have hG1At (z : ℂ) (hz : z ∈ K) :
      ContDiffAt ℝ 2 (fun y : ℂ ↦ fderiv ℝ F y (1 : ℂ)) z :=
    ((hF z hz).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hGIAt (z : ℂ) (hz : z ∈ K) :
      ContDiffAt ℝ 2 (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z :=
    ((hF z hz).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hT1 : ContinuousOn (fun z : ℂ ↦ fderiv ℝ F z (1 : ℂ)) K := by
    intro z hz
    exact (hG1At z hz).continuousAt.continuousWithinAt
  have hTI : ContinuousOn (fun z : ℂ ↦ fderiv ℝ F z Complex.I) K := by
    intro z hz
    exact (hGIAt z hz).continuousAt.continuousWithinAt
  have hG11 : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y (1 : ℂ)) z 1) K := by
    intro z hz
    exact (((hG1At z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hGI1 : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z 1) K := by
    intro z hz
    exact (((hGIAt z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hGII : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z Complex.I) K := by
    intro z hz
    exact (((hGIAt z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hH11 : ContinuousOn
      (fun z : ℂ ↦ inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![1, 1])) K := by
    apply (hN.inner hG11).congr
    intro z hz
    change inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![1, 1]) =
      inner ℝ (N z) (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y (1 : ℂ)) z 1)
    rw [← hessian_slice_eq_iteratedFDeriv_two ((hF z hz).of_le (by norm_num)) 1 1]
  have hH1I : ContinuousOn
      (fun z : ℂ ↦ inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![1, Complex.I])) K := by
    apply (hN.inner hGI1).congr
    intro z hz
    change inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![1, Complex.I]) =
      inner ℝ (N z) (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z 1)
    rw [← hessian_slice_eq_iteratedFDeriv_two ((hF z hz).of_le (by norm_num)) 1 Complex.I]
  have hHII : ContinuousOn
      (fun z : ℂ ↦ inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![Complex.I, Complex.I])) K := by
    apply (hN.inner hGII).congr
    intro z hz
    change inner ℝ (N z) ((iteratedFDeriv ℝ 2 F z) ![Complex.I, Complex.I]) =
      inner ℝ (N z) (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z Complex.I)
    rw [← hessian_slice_eq_iteratedFDeriv_two ((hF z hz).of_le (by norm_num))
      Complex.I Complex.I]
  apply continuousOn_pi.2
  intro i
  fin_cases i
  · exact hT1.inner hT1
  · exact hT1.inner hTI
  · exact hTI.inner hTI
  · exact hH11
  · exact hH1I
  · exact hHII

/-- If the article deformation is smooth on a compact patch and immersed
there, its actual six coefficient vector is continuous on that patch. -/
theorem costaArticleBackgroundCurvatureCoefficients_continuousOn_of_smooth
    (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (K : Set ℂ)
    (hF : ∀ z ∈ K, ContDiffAt ℝ 3 (costaArticleBackgroundCoverMap D u ε) z)
    (hcross : ∀ z ∈ K, costaArticleBackgroundTangentCross D u ε z ≠ 0) :
    ContinuousOn (costaArticleBackgroundCurvatureCoefficients D u ε) K := by
  let F := costaArticleBackgroundCoverMap D u ε
  have hF' : ∀ z ∈ K, ContDiffAt ℝ 3 F z := hF
  have hT1 : ContinuousOn (fun z : ℂ ↦ fderiv ℝ F z (1 : ℂ)) K := by
    intro z hz
    exact ((((hF' z hz).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt)
  have hTI : ContinuousOn (fun z : ℂ ↦ fderiv ℝ F z Complex.I) K := by
    intro z hz
    exact ((((hF' z hz).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt)
  have hcrossCont : ContinuousOn (fun z : ℂ ↦ costaArticleBackgroundTangentCross D u ε z) K := by
    have ht := continuous_costaIndexCross.comp_continuousOn (hT1.prodMk hTI)
    change ContinuousOn
      (fun z : ℂ ↦ costaIndexCross (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I)) K
    exact ht
  have hcrossNormInv : ContinuousOn
      (fun z : ℂ ↦ ‖costaArticleBackgroundTangentCross D u ε z‖⁻¹) K :=
    hcrossCont.norm.inv₀ (fun z hz ↦ norm_ne_zero_iff.mpr (hcross z hz))
  have hnormal : ContinuousOn (costaArticleBackgroundUnitNormal D u ε) K := by
    have h := hcrossNormInv.smul hcrossCont
    change ContinuousOn
      ((fun z : ℂ ↦ ‖costaArticleBackgroundTangentCross D u ε z‖⁻¹) •
        costaArticleBackgroundTangentCross D u ε) K
    simpa only [NormedSpace.normalize] using h
  change ContinuousOn (costaIndexCurvatureCoefficientVector F
    (costaArticleBackgroundUnitNormal D u ε)) K
  exact costaIndex_curvatureCoefficientVector_continuousOn F _ K hF' hnormal

set_option maxHeartbeats 1000000
/-- On a compact regular patch, the six positioned metric and second-form
coefficients vary continuously with the actual cover coordinate. -/
theorem costaBackgroundPositionCurvatureCoefficients_continuousOn
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (K : Set ℂ)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}) :
    ContinuousOn (costaBackgroundPositionCurvatureCoefficients D) K := by
  let F := costaBackgroundPositionCoverMap D
  let U : Set ℂ := CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular
  have hUopen : IsOpen U := by
    change IsOpen (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular)
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain.preimage
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hKsub : K ⊆ U := fun z hz ↦ (haway hz).1
  have hbaseC3 : ContDiffOn ℝ 3 F U := by
    change ContDiffOn ℝ 3 (D.position ∘ CostaChallenge.costaSquareProjection) U
    exact D.position_smooth.of_le (by norm_num)
  have hbaseC2 : ContDiffOn ℝ 2 F U := hbaseC3.of_le (by norm_num)
  have hbaseC1 : ContDiffOn ℝ 1 F U := hbaseC3.of_le (by norm_num)
  have hbaseDeriv : ContinuousOn (fderiv ℝ F) U :=
    hbaseC1.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hT1 : ContinuousOn (fun z : ℂ ↦ fderiv ℝ F z 1) U :=
    hbaseDeriv.clm_apply continuousOn_const
  have hTI : ContinuousOn (fun z : ℂ ↦ fderiv ℝ F z Complex.I) U :=
    hbaseDeriv.clm_apply continuousOn_const
  have hcross : ContinuousOn (fun z : ℂ ↦ costaIndexPositionTangentCross D z) K := by
    have ht := (continuous_costaIndexCross.comp_continuousOn (hT1.prodMk hTI)).mono hKsub
    change ContinuousOn
      (fun z : ℂ ↦ costaIndexCross (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I)) K
    exact ht
  have hcrossNe (z : ℂ) (hz : z ∈ K) : costaIndexPositionTangentCross D z ≠ 0 :=
    costaIndexPositionTangentCross_ne_zero D harticle z (haway hz).1 (haway hz).2
  have hcrossNormInv : ContinuousOn
      (fun z : ℂ ↦ ‖costaIndexPositionTangentCross D z‖⁻¹) K :=
    hcross.norm.inv₀ (fun z hz ↦ norm_ne_zero_iff.mpr (hcrossNe z hz))
  have hnormal : ContinuousOn (costaBackgroundPositionUnitNormal D) K := by
    have h := hcrossNormInv.smul hcross
    change ContinuousOn
      ((fun z : ℂ ↦ ‖costaIndexPositionTangentCross D z‖⁻¹) •
        costaIndexPositionTangentCross D) K
    simpa only [NormedSpace.normalize] using h
  have hbaseAt3 (z : ℂ) (hz : z ∈ U) : ContDiffAt ℝ 3 F z :=
    ((D.position_smooth z hz).contDiffAt (hUopen.mem_nhds hz)).of_le (by norm_num)
  have hG1 : ContDiffOn ℝ 2 (fun z : ℂ ↦ fderiv ℝ F z (1 : ℂ)) U := by
    intro z hz
    exact (((hbaseAt3 z hz).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hGI : ContDiffOn ℝ 2 (fun z : ℂ ↦ fderiv ℝ F z Complex.I) U := by
    intro z hz
    exact (((hbaseAt3 z hz).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hG1Deriv : ContinuousOn
      (fderiv ℝ (fun z : ℂ ↦ fderiv ℝ F z (1 : ℂ))) U :=
    hG1.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hGIDeriv : ContinuousOn
      (fderiv ℝ (fun z : ℂ ↦ fderiv ℝ F z Complex.I)) U :=
    hGI.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hG11 : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y (1 : ℂ)) z 1) U :=
    hG1Deriv.clm_apply continuousOn_const
  have hGI1 : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z 1) U :=
    hGIDeriv.clm_apply continuousOn_const
  have hGII : ContinuousOn
      (fun z : ℂ ↦ fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z Complex.I) U :=
    hGIDeriv.clm_apply continuousOn_const
  have hbaseAt (z : ℂ) (hz : z ∈ U) : ContDiffAt ℝ 2 F z :=
    (hbaseAt3 z hz).of_le (by norm_num)
  have hII11 : ContinuousOn
      (fun z : ℂ ↦ costaBackgroundPositionSecondFormCoefficient D z 1 1) K := by
    apply (hnormal.inner (hG11.mono hKsub)).congr
    intro z hz
    change inner ℝ (costaBackgroundPositionUnitNormal D z)
      ((iteratedFDeriv ℝ 2 F z) ![1, 1]) =
      inner ℝ (costaBackgroundPositionUnitNormal D z)
        (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y (1 : ℂ)) z 1)
    rw [← hessian_slice_eq_iteratedFDeriv_two (hbaseAt z (hKsub hz)) 1 1]
  have hII1I : ContinuousOn
      (fun z : ℂ ↦ costaBackgroundPositionSecondFormCoefficient D z 1 Complex.I) K := by
    apply (hnormal.inner (hGI1.mono hKsub)).congr
    intro z hz
    change inner ℝ (costaBackgroundPositionUnitNormal D z)
      ((iteratedFDeriv ℝ 2 F z) ![1, Complex.I]) =
      inner ℝ (costaBackgroundPositionUnitNormal D z)
        (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z 1)
    rw [← hessian_slice_eq_iteratedFDeriv_two (hbaseAt z (hKsub hz)) 1 Complex.I]
  have hIIII : ContinuousOn
      (fun z : ℂ ↦ costaBackgroundPositionSecondFormCoefficient D z Complex.I Complex.I) K := by
    apply (hnormal.inner (hGII.mono hKsub)).congr
    intro z hz
    change inner ℝ (costaBackgroundPositionUnitNormal D z)
      ((iteratedFDeriv ℝ 2 F z) ![Complex.I, Complex.I]) =
      inner ℝ (costaBackgroundPositionUnitNormal D z)
        (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ F y Complex.I) z Complex.I)
    rw [← hessian_slice_eq_iteratedFDeriv_two (hbaseAt z (hKsub hz)) Complex.I Complex.I]
  apply continuousOn_pi.2
  intro i
  fin_cases i
  · exact (hT1.inner hT1).mono hKsub
  · exact (hT1.inner hTI).mono hKsub
  · exact (hTI.inner hTI).mono hKsub
  · exact hII11
  · exact hII1I
  · exact hIIII
set_option maxHeartbeats 200000

/-- The scalar second fundamental form coefficients, computed with the actual
normalized tangent cross products and actual second Fréchet derivatives,
converge uniformly on compact regular patches. -/
theorem costaBackground_smoothLimit_secondFormCoefficient_uniformly_tendsto
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle})
    (v w : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K,
        |costaArticleBackgroundSecondFormCoefficient D u ε z v w -
          costaBackgroundPositionSecondFormCoefficient D z v w| < η := by
  let U : Set ℂ := CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular
  have hUopen : IsOpen U := by
    change IsOpen
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular)
    rw [costaChallenge_regular]
    exact isOpen_costaRegularTorusDomain.preimage
      (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection)
  have hKsub : K ⊆ U := fun z hz ↦ (haway hz).1
  have hbaseC3 : ContDiffOn ℝ 3 (costaBackgroundPositionCoverMap D) U := by
    change ContDiffOn ℝ 3 (D.position ∘ CostaChallenge.costaSquareProjection) U
    exact D.position_smooth.of_le (by norm_num)
  have hbaseHessian : ContinuousOn
      (iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D)) U :=
    ContinuousOn.continuousOn_iteratedFDeriv hbaseC3 hUopen (by norm_num)
  have hbaseHessianNorm : ContinuousOn
      (fun z : ℂ ↦ ‖iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z‖) K :=
    hbaseHessian.norm.mono hKsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hbaseHessianNorm
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hHessianBound (z : ℂ) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z‖ ≤ C := by
    have hm := hM z hz
    have hm' : ‖iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z‖ ≤ M := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hm
    exact hm'.trans (le_max_left _ _)
  let C' : ℝ := max 1 C
  have hC' : 0 ≤ C' := le_trans (by norm_num) (le_max_left _ _)
  have hnormalBound (z : ℂ) (hz : z ∈ K) :
      ‖costaBackgroundPositionUnitNormal D z‖ ≤ C' := by
    have hcross := costaIndexPositionTangentCross_ne_zero D harticle z
      (haway hz).1 (haway hz).2
    have hn : ‖costaBackgroundPositionUnitNormal D z‖ = 1 := by
      exact NormedSpace.norm_normalize hcross
    rw [hn]
    exact le_max_left _ _
  have hbaseHessianVectorBound (z : ℂ) (hz : z ∈ K) :
      ‖(iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z) ![v,w]‖ ≤ C' := by
    have heval := (iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z).le_opNorm ![v,w]
    have hprod : ‖v‖ * ‖w‖ ≤ 1 := by
      calc
        ‖v‖ * ‖w‖ ≤ 1 * 1 := mul_le_mul hv hw (norm_nonneg w) (by norm_num)
        _ = 1 := by norm_num
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z‖ *
          (‖v‖ * ‖w‖) := by simpa only [Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] using heval
      _ ≤ C * (‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right (hHessianBound z hz) (by positivity)
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hprod hC
      _ ≤ C' := by dsimp [C']; exact le_trans (le_of_eq (by ring)) (le_max_right _ _)
  intro η hη
  let δ : ℝ := min 1 (η / (2 * (2*C' + 1)))
  have hden : 0 < 2 * (2*C' + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη hden)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδupper : δ ≤ η / (2 * (2*C' + 1)) := min_le_right _ _
  have herror : δ * (2*C' + δ) ≤ η / 2 := by
    calc
      δ * (2*C' + δ) ≤ δ * (2*C' + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
      _ ≤ (η / (2*(2*C'+1))) * (2*C'+1) :=
        mul_le_mul_of_nonneg_right hδupper (by positivity)
      _ = η / 2 := by field_simp [ne_of_gt (by positivity : 2*C'+1 > 0)]
  filter_upwards
    [costaBackground_smoothLimit_unitNormal_uniformly_tendsto
        D harticle u hlimit K hK haway δ hδ,
      costaBackground_smoothLimit_coordinateJets_eventually
        D u hlimit K hK haway δ hδ] with ε hnormal hjets z hz
  let n₀ := costaBackgroundPositionUnitNormal D z
  let n₁ := costaArticleBackgroundUnitNormal D u ε z
  let H₀ := (iteratedFDeriv ℝ 2 (costaBackgroundPositionCoverMap D) z) ![v,w]
  let H₁ := (iteratedFDeriv ℝ 2 (costaArticleBackgroundCoverMap D u ε) z) ![v,w]
  have hn : ‖n₁ - n₀‖ ≤ δ := (hnormal z hz).le
  have hH : ‖H₁ - H₀‖ ≤ δ := by
    simpa [H₁, H₀] using (hjets.2 z hz v w hv hw).le
  have hgram := costaIndex_innerGramCoefficient_close n₀ n₁ H₀ H₁ C' δ hC'
    (le_of_lt hδ) (hnormalBound z hz) (hbaseHessianVectorBound z hz) hn hH
  have hstrict : δ * (2*C' + δ) < η := by linarith
  have hresult := hgram.trans_lt hstrict
  simpa [costaArticleBackgroundSecondFormCoefficient,
    costaBackgroundPositionSecondFormCoefficient, n₀, n₁, H₀, H₁] using hresult


set_option maxHeartbeats 1000000 in
theorem costaBackground_smoothLimit_observable
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle})
    (Φ : (Fin 6 → ℝ) → ℝ)
    (hΦ : ∀ r, indexMetricDet (r 0) (r 1) (r 2) ≠ 0 → ContinuousAt Φ r) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      |Φ (costaArticleBackgroundCurvatureCoefficients D u ε z) -
        Φ (costaBackgroundPositionCurvatureCoefficients D z)| < η := by
  intro η hη
  let q₀ : ℂ → Fin 6 → ℝ := costaBackgroundPositionCurvatureCoefficients D
  let q : ℝ → ℂ → Fin 6 → ℝ := costaArticleBackgroundCurvatureCoefficients D u
  have hq₀cont : ContinuousOn q₀ K := by
    simpa [q₀] using
      costaBackgroundPositionCurvatureCoefficients_continuousOn D harticle K haway
  have hq₀compact : IsCompact (q₀ '' K) := hK.image_of_continuousOn hq₀cont
  let R : Set (ℝ × ℝ) := {p | dist p.1 p.2 < η}
  have hR : R ∈ 𝓤 ℝ :=
    Metric.mem_uniformity_dist.mpr ⟨η, hη, by simp [R]⟩
  have hΦAt (z : ℂ) (hz : z ∈ K) : ContinuousAt Φ (q₀ z) := by
    have hcross : costaIndexPositionTangentCross D z ≠ 0 :=
      costaIndexPositionTangentCross_ne_zero D harticle z (haway hz).1 (haway hz).2
    have hgram : indexMetricDet (q₀ z 0) (q₀ z 1) (q₀ z 2) =
        ‖costaIndexPositionTangentCross D z‖ ^ 2 := by
      let X := fderiv ℝ (costaBackgroundPositionCoverMap D) z 1
      let Y := fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I
      calc
        indexMetricDet (q₀ z 0) (q₀ z 1) (q₀ z 2) =
            indexMetricDet (inner ℝ X X) (inner ℝ X Y) (inner ℝ Y Y) := by
          simp [q₀, costaBackgroundPositionCurvatureCoefficients, X, Y]
        _ = ‖costaIndexCross X Y‖ ^ 2 := costaIndexCross_gramDet X Y
        _ = ‖costaIndexPositionTangentCross D z‖ ^ 2 := by
          simp [costaIndexPositionTangentCross, X, Y]
    have hdet : indexMetricDet (q₀ z 0) (q₀ z 1) (q₀ z 2) ≠ 0 := by
      rw [hgram]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hcross)
    exact hΦ _ hdet
  have huniform :
      {p : (Fin 6 → ℝ) × (Fin 6 → ℝ) |
        p.1 ∈ q₀ '' K → (Φ p.1, Φ p.2) ∈ R} ∈ 𝓤 (Fin 6 → ℝ) := by
    exact hq₀compact.uniformContinuousAt_of_continuousAt Φ
      (by
        intro x hx
        rcases hx with ⟨z, hz, rfl⟩
        exact hΦAt z hz) hR
  obtain ⟨δ, hδ, hδsubset⟩ := Metric.mem_uniformity_dist.mp huniform
  have hA := costaBackground_smoothLimit_metricCoefficient_tendsto
    D u hlimit K hK haway 1 1 (by norm_num) (by norm_num) δ hδ
  have hB := costaBackground_smoothLimit_metricCoefficient_tendsto
    D u hlimit K hK haway 1 Complex.I (by norm_num) (by norm_num) δ hδ
  have hC := costaBackground_smoothLimit_metricCoefficient_tendsto
    D u hlimit K hK haway Complex.I Complex.I (by norm_num) (by norm_num) δ hδ
  have hD := costaBackground_smoothLimit_secondFormCoefficient_uniformly_tendsto
    D harticle u hlimit K hK haway 1 1 (by norm_num) (by norm_num) δ hδ
  have hE := costaBackground_smoothLimit_secondFormCoefficient_uniformly_tendsto
    D harticle u hlimit K hK haway 1 Complex.I (by norm_num) (by norm_num) δ hδ
  have hF := costaBackground_smoothLimit_secondFormCoefficient_uniformly_tendsto
    D harticle u hlimit K hK haway Complex.I Complex.I (by norm_num) (by norm_num) δ hδ
  have hcoeff : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K, dist (q ε z) (q₀ z) < δ := by
    filter_upwards [hA, hB, hC, hD, hE, hF] with ε hA hB hC hD hE hF
    intro z hz
    rw [dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · simpa [q, q₀, costaArticleBackgroundCurvatureCoefficients,
        costaBackgroundPositionCurvatureCoefficients, Real.dist_eq] using hA z hz
    · simpa [q, q₀, costaArticleBackgroundCurvatureCoefficients,
        costaBackgroundPositionCurvatureCoefficients, Real.dist_eq] using hB z hz
    · simpa [q, q₀, costaArticleBackgroundCurvatureCoefficients,
        costaBackgroundPositionCurvatureCoefficients, Real.dist_eq] using hC z hz
    · simpa [q, q₀, costaArticleBackgroundCurvatureCoefficients,
        costaBackgroundPositionCurvatureCoefficients, Real.dist_eq] using hD z hz
    · simpa [q, q₀, costaArticleBackgroundCurvatureCoefficients,
        costaBackgroundPositionCurvatureCoefficients, Real.dist_eq] using hE z hz
    · simpa [q, q₀, costaArticleBackgroundCurvatureCoefficients,
        costaBackgroundPositionCurvatureCoefficients, Real.dist_eq] using hF z hz
  filter_upwards [hcoeff] with ε hcoeff
  intro z hz
  have hdist := hcoeff z hz
  have hpair : (q₀ z, q ε z) ∈ {p : (Fin 6 → ℝ) × (Fin 6 → ℝ) |
      dist p.1 p.2 < δ} := by
    simpa [dist_comm] using hdist
  have hnear := hδsubset hpair
  have hbase : q₀ z ∈ q₀ '' K := ⟨z, hz, rfl⟩
  have hresult : (Φ (q₀ z), Φ (q ε z)) ∈ R := hnear hbase
  have hdist' : dist (Φ (q₀ z)) (Φ (q ε z)) < η := hresult
  rwa [dist_comm, Real.dist_eq] at hdist'

/-- The actual area-weighted curvature density of the deformed article maps
converges uniformly on each compact regular cover patch away from the saddle. -/
theorem costaBackground_smoothLimit_areaWeightedCurvatureDensity_uniformly_tendsto
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ K,
        |costaArticleBackgroundAreaWeightedCurvatureDensity D u ε z -
          costaBackgroundPositionAreaWeightedCurvatureDensity D z| < η := by
  exact costaBackground_smoothLimit_observable D harticle u hlimit K hK haway
    (fun r => costaIndexAreaWeightedSecondFormNormSqExact
      (r 0) (r 1) (r 2) (r 3) (r 4) (r 5))
    costaIndexAreaWeightedSecondFormNormSqExact_continuousAt

set_option maxHeartbeats 1000000 in
/-- The article's area-weighted curvature density has convergent integrals on
every compact regular cover patch away from the saddle. The integration is
with respect to planar volume on the cover, with the actual induced-area factor
already included in each density. -/
theorem costaBackground_smoothLimit_areaWeightedCurvatureDensity_continuousOn
    (D : CostaChallenge.CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)
    (hlimit : D.SmoothLimit u)
    (K : Set ℂ) (hK : IsCompact K)
    (haway : K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
      CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}) :
    ContinuousOn (costaBackgroundPositionAreaWeightedCurvatureDensity D) K ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ContinuousOn (costaArticleBackgroundAreaWeightedCurvatureDensity D u ε) K := by
  let q₀ : ℂ → Fin 6 → ℝ := costaBackgroundPositionCurvatureCoefficients D
  let Φ (r : Fin 6 → ℝ) : ℝ :=
    costaIndexAreaWeightedSecondFormNormSqExact
      (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
  have hq₀cont : ContinuousOn q₀ K := by
    simpa [q₀] using
      costaBackgroundPositionCurvatureCoefficients_continuousOn D harticle K haway
  have hbaseDensityCont :
      ContinuousOn (costaBackgroundPositionAreaWeightedCurvatureDensity D) K := by
    intro z hz
    have hcross : costaIndexPositionTangentCross D z ≠ 0 :=
      costaIndexPositionTangentCross_ne_zero D harticle z (haway hz).1 (haway hz).2
    have hgram : indexMetricDet (q₀ z 0) (q₀ z 1) (q₀ z 2) =
        ‖costaIndexPositionTangentCross D z‖ ^ 2 := by
      let X := fderiv ℝ (costaBackgroundPositionCoverMap D) z 1
      let Y := fderiv ℝ (costaBackgroundPositionCoverMap D) z Complex.I
      calc
        indexMetricDet (q₀ z 0) (q₀ z 1) (q₀ z 2) =
            indexMetricDet (inner ℝ X X) (inner ℝ X Y) (inner ℝ Y Y) := by
          simp [q₀, costaBackgroundPositionCurvatureCoefficients, X, Y]
        _ = ‖costaIndexCross X Y‖ ^ 2 := costaIndexCross_gramDet X Y
        _ = ‖costaIndexPositionTangentCross D z‖ ^ 2 := by
          simp [costaIndexPositionTangentCross, X, Y]
    have hdet : indexMetricDet (q₀ z 0) (q₀ z 1) (q₀ z 2) ≠ 0 := by
      rw [hgram]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hcross)
    have hΦ : ContinuousAt Φ (q₀ z) := by
      change ContinuousAt (fun r : Fin 6 → ℝ =>
        costaIndexAreaWeightedSecondFormNormSqExact
          (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) (q₀ z)
      exact costaIndexAreaWeightedSecondFormNormSqExact_continuousAt (q₀ z) hdet
    have hcomp := hΦ.comp_continuousWithinAt (hq₀cont z hz)
    have hEq : (fun x : ℂ ↦ Φ (q₀ x)) =
        costaBackgroundPositionAreaWeightedCurvatureDensity D := by
      funext x
      simp [Φ, q₀, costaBackgroundPositionCurvatureCoefficients,
        costaBackgroundPositionAreaWeightedCurvatureDensity]
    rw [← hEq]
    exact hcomp
  obtain ⟨κ, hκ, hImm⟩ := costaBackground_smoothLimit_deformedTangentCross_norm_lower_bound
    D harticle u hlimit K hK haway
  have hSmooth := costaBackground_smoothLimit_C2_eventually
    D u hlimit K hK haway 1 (by norm_num)
  let Good (ε : ℝ) : Prop :=
    (∀ z ∈ K, ContDiffAt ℝ 3 (costaArticleBackgroundCoverMap D u ε) z) ∧
    (∀ z ∈ K, costaArticleBackgroundTangentCross D u ε z ≠ 0)
  have hGood : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Good ε := by
    filter_upwards [hSmooth, hImm] with ε hs hi
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hs.1 z hz).of_le (by norm_num)
    · intro z hz
      apply norm_ne_zero_iff.mp
      exact ne_of_gt (lt_of_lt_of_le hκ (hi z hz))
  have hArticleDensityCont (ε : ℝ) (hgood : Good ε) :
      ContinuousOn (costaArticleBackgroundAreaWeightedCurvatureDensity D u ε) K := by
    let q : ℂ → Fin 6 → ℝ := costaArticleBackgroundCurvatureCoefficients D u ε
    have hqcont := costaArticleBackgroundCurvatureCoefficients_continuousOn_of_smooth
      D u ε K hgood.1 hgood.2
    intro z hz
    have hgram : indexMetricDet (q z 0) (q z 1) (q z 2) =
        ‖costaArticleBackgroundTangentCross D u ε z‖ ^ 2 := by
      let X := fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z 1
      let Y := fderiv ℝ (costaArticleBackgroundCoverMap D u ε) z Complex.I
      calc
        indexMetricDet (q z 0) (q z 1) (q z 2) =
            indexMetricDet (inner ℝ X X) (inner ℝ X Y) (inner ℝ Y Y) := by
          simp [q, costaArticleBackgroundCurvatureCoefficients, X, Y]
        _ = ‖costaIndexCross X Y‖ ^ 2 := costaIndexCross_gramDet X Y
        _ = ‖costaArticleBackgroundTangentCross D u ε z‖ ^ 2 := by
          simp [costaArticleBackgroundTangentCross, X, Y]
    have hdet : indexMetricDet (q z 0) (q z 1) (q z 2) ≠ 0 := by
      rw [hgram]
      exact pow_ne_zero 2
        (norm_ne_zero_iff.mpr (hgood.2 z hz))
    have hΦ : ContinuousAt Φ (q z) := by
      change ContinuousAt (fun r : Fin 6 → ℝ =>
        costaIndexAreaWeightedSecondFormNormSqExact
          (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)) (q z)
      exact costaIndexAreaWeightedSecondFormNormSqExact_continuousAt (q z) hdet
    have hcomp := hΦ.comp_continuousWithinAt (hqcont z hz)
    have hEq : (fun x : ℂ ↦ Φ (q x)) =
        costaArticleBackgroundAreaWeightedCurvatureDensity D u ε := by
      funext x
      simp [Φ, q, costaArticleBackgroundCurvatureCoefficients,
        costaArticleBackgroundAreaWeightedCurvatureDensity]
    rw [← hEq]
    exact hcomp
  exact ⟨hbaseDensityCont, hGood.mono hArticleDensityCont⟩


end SteklovLean.Costa


