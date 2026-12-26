module

public import SteklovLean.Costa.BoundaryTangentialSlice
public import SteklovLean.Costa.MeridianChartSymbolUniformUpper

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 4000000

/-- The operator norm of a flat covector and its two coordinate readings
are quantitatively equivalent for the product norm on the GT plane. -/
theorem costaGTPlane_covector_norm_sq_bounds (ξ : CostaGTPlane →L[ℝ] ℝ) :
    ((ξ (1,0))^2 + (ξ (0,1))^2) / 2 ≤ ‖ξ‖^2 ∧
      ‖ξ‖^2 ≤ 8 * ((ξ (1,0))^2 + (ξ (0,1))^2) := by
  let x := ξ (1,0)
  let y := ξ (0,1)
  have hx : |x| ≤ ‖ξ‖ := by simpa [x,Prod.norm_def] using ξ.le_opNorm ((1,0) : CostaGTPlane)
  have hy : |y| ≤ ‖ξ‖ := by simpa [y,Prod.norm_def] using ξ.le_opNorm ((0,1) : CostaGTPlane)
  have hx2 : x^2 ≤ ‖ξ‖^2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg x) (norm_nonneg ξ)).2 hx
  have hy2 : y^2 ≤ ‖ξ‖^2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg y) (norm_nonneg ξ)).2 hy
  have hbound : ‖ξ‖ ≤ 2 * (|x|+|y|) := by
    apply costaGTPlane_covector_norm_le_coordinates ξ (|x|+|y|) (by positivity)
    · simpa [x,Real.norm_eq_abs] using le_add_of_nonneg_right (abs_nonneg y)
    · simpa [y,Real.norm_eq_abs] using le_add_of_nonneg_left (abs_nonneg x)
  have hsquare := (sq_le_sq₀ (norm_nonneg ξ) (by positivity : 0 ≤ 2*(|x|+|y|))).2 hbound
  have hab : 2 * |x| * |y| ≤ x^2+y^2 := by
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  change (x^2+y^2)/2 ≤ ‖ξ‖^2 ∧ ‖ξ‖^2 ≤ 8*(x^2+y^2)
  constructor <;> nlinarith [sq_abs x,sq_abs y]

/-- The explicit normalized Gram matrix satisfies the Euclidean quadratic
ellipticity bounds expected by the flat oblique Schauder framework. -/
theorem costaActualGTChart_normalized_matrix_ellipticity
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) :
    ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
      (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) (x y : ℝ),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ a,s * W.problem.solution a))
        (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))
      let q := (s^2 * W.rho^2) *
        (inner ℝ P.1 P.1 * x^2 + 2 * inner ℝ P.1 P.2 * x*y + inner ℝ P.2 P.2 * y^2)
      c * (x^2+y^2) ≤ q ∧ q ≤ C * (x^2+y^2) := by
  obtain ⟨c,hc,C,hC,δ,hδ,e,he,h⟩ := costaActualGTChart_normalized_uniform_ellipticity H D harticle α K
  refine ⟨c/2,by positivity,8*C,by positivity,δ,hδ,e,he,?_⟩
  intro s hs he u hu t₀ W a ha x y ψ E P q
  let ξ : CostaGTPlane →L[ℝ] ℝ := x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : ξ (1,0) = x := by simp [ξ]
  have hy : ξ (0,1) = y := by simp [ξ]
  have hn := costaGTPlane_covector_norm_sq_bounds ξ
  rw [hx,hy] at hn
  have hb := h s hs he u hu t₀ W a ha ξ
  have hg := costaGTChartHeightOperator_symbol_gram s E (iteratedFDeriv ℝ 2 ψ a)
    (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a)
    (W.problem.solutionGradient a) (W.problem.solutionHessian a) ξ
  rw [hx,hy] at hg
  have hq : (s * W.rho^2) *
      (costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
          (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
          (W.problem.solutionHessian a + costaGTChartRankOne ξ) -
        costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
          (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
          (W.problem.solutionHessian a)) = q := by
    rw [hg]
    dsimp [q,P]
    ring
  dsimp only at hb
  rw [hq] at hb
  constructor
  · have hlow := mul_le_mul_of_nonneg_left hn.1 hc.le
    nlinarith [hb.1]
  · have hhigh := mul_le_mul_of_nonneg_left hn.2 hC.le
    nlinarith [hb.2]

/-- An elliptic symmetric two-dimensional quadratic form has all three
matrix entries uniformly bounded by its upper ellipticity constant. -/
theorem costaGTQuadratic_coefficient_bounds (a b d ell Λ : ℝ) (hell : 0 ≤ ell)
    (h : ∀ x y : ℝ, ell * (x^2+y^2) ≤ a*x^2+2*b*x*y+d*y^2 ∧
      a*x^2+2*b*x*y+d*y^2 ≤ Λ * (x^2+y^2)) :
    |a| ≤ Λ ∧ |b| ≤ Λ ∧ |d| ≤ Λ := by
  have h11 := h 1 0
  have h22 := h 0 1
  have hplus := h 1 1
  have hminus := h 1 (-1)
  simp only [one_pow,zero_pow,neg_one_sq,mul_zero,mul_one,zero_mul,add_zero,zero_add] at h11 h22 hplus hminus
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith

/-- The normalized actual principal matrix has a common entry bound, in
addition to its uniform Euclidean ellipticity bound. -/
theorem costaActualGTChart_normalized_matrix_coefficient_bounds
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
      (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ a,s * W.problem.solution a))
        (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))
      |(s^2 * W.rho^2) * inner ℝ P.1 P.1| ≤ C ∧
      |(s^2 * W.rho^2) * inner ℝ P.1 P.2| ≤ C ∧
      |(s^2 * W.rho^2) * inner ℝ P.2 P.2| ≤ C := by
  obtain ⟨c,hc,C,hC,δ,hδ,e,he,h⟩ := costaActualGTChart_normalized_matrix_ellipticity H D harticle α K
  refine ⟨C,hC,δ,hδ,e,he,?_⟩
  intro s hs he u hu t₀ W a ha ψ E P
  apply costaGTQuadratic_coefficient_bounds _ _ _ c C hc.le
  intro x y
  have hh := h s hs he u hu t₀ W a ha x y
  dsimp only at hh
  constructor <;> nlinarith [hh.1,hh.2]

end SteklovLean.Costa
