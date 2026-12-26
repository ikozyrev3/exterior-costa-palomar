module

public import SteklovLean.Costa.MeridianActualChartInteriorEquation
public import SteklovLean.Costa.MeridianActualChartSymbol

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 5000000

/-- Coordinate expansion of an arbitrary bilinear form on the flat GT plane. -/
theorem costaGTBilinear_coordinate_formula (B : CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ)
    (u v : CostaGTPlane) :
    B u v = u.1*v.1*B (1,0) (1,0) + u.1*v.2*B (1,0) (0,1) +
      u.2*v.1*B (0,1) (1,0) + u.2*v.2*B (0,1) (0,1) := by
  have hu : u = u.1 • ((1,0) : CostaGTPlane) + u.2 • ((0,1) : CostaGTPlane) := by ext <;> simp
  have hv : v = v.1 • ((1,0) : CostaGTPlane) + v.2 • ((0,1) : CostaGTPlane) := by ext <;> simp
  conv_lhs => rw [hu,hv]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

/-- The full Hessian dependence of the transformed height operator is
exactly the Gram-matrix linear form; chart acceleration stays in the
zeroth-Hessian term. -/
theorem costaGTChartHeightOperator_hessian_matrix
    (s : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (F : ℂ × ℝ → Space) (p : ℂ × ℝ) (J : CostaGTPlane →L[ℝ] ℝ)
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (hsym : H ![((1,0) : CostaGTPlane),(0,1)] = H ![((0,1) : CostaGTPlane),(1,0)]) :
    let P := costaGTChartSymbolFrame E (fderiv ℝ F p) (costaGTPhysicalGradientFromJet s E J)
    costaGTChartHeightOperator s E A F p J H - costaGTChartHeightOperator s E A F p J 0 =
      s * (inner ℝ P.1 P.1 * H ![((1,0) : CostaGTPlane),(1,0)] +
        2 * inner ℝ P.1 P.2 * H ![((1,0) : CostaGTPlane),(0,1)] +
        inner ℝ P.2 P.2 * H ![((0,1) : CostaGTPlane),(0,1)]) := by
  intro P
  let B : CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ := H.curryRight.curryRight.curry0
  have hB (u v : CostaGTPlane) : B u v = H ![u,v] := by
    simp [B,ContinuousMultilinearMap.curryRight_apply,ContinuousMultilinearMap.curry0_apply]
  have hcoord (u v : CostaGTPlane) : H ![u,v] =
      u.1*v.1*H ![((1,0) : CostaGTPlane),(1,0)] +
      u.1*v.2*H ![((1,0) : CostaGTPlane),(0,1)] +
      u.2*v.1*H ![((0,1) : CostaGTPlane),(1,0)] +
      u.2*v.2*H ![((0,1) : CostaGTPlane),(0,1)] := by
    simpa only [hB] using costaGTBilinear_coordinate_formula B u v
  let u := E.symm (1 : ℂ)
  let v := E.symm Complex.I
  let l := costaGTPhysicalGradientFromJet s E J
  let T := fderiv ℝ F p
  let X := T (flowJetTangent l Complex.I)
  let Y := T (flowJetTangent l 1)
  have hinner : inner ℝ Y X = inner ℝ X Y := (real_inner_comm Y X).symm
  have hP : P = (u.1 • X - v.1 • Y,u.2 • X - v.2 • Y) := rfl
  unfold costaGTChartHeightOperator costaHeightOperator
  simp only [costaHeightPrincipal,costaGTPhysicalHessianFromJet_apply,zero_apply,zero_mul,
    sub_self,mul_zero,add_zero,sub_zero]
  change _ = s * (inner ℝ P.1 P.1 * H ![(1,0),(1,0)] +
        2 * inner ℝ P.1 P.2 * H ![(1,0),(0,1)] + inner ℝ P.2 P.2 * H ![(0,1),(0,1)])
  rw [hP]
  simp only [Prod.fst,Prod.snd,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [hinner,hsym]
  rw [hcoord u u,hcoord u v,hcoord v u,hcoord v v]
  simp only [hsym]
  dsimp [X,Y,T,l]
  ring

/-- The actual interior height equation has the explicit normalized principal
matrix and an exact lower-order source retaining chart acceleration. -/
theorem costaMeridian_assembled_chart_matrix_equation
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0)
    (K : CostaGTFlatObliqueControls) :
    ∃ η > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet s,
        costaWeightedHoleJacobiContinuousOperator H s hs α u x.val +
          costaRegularCarrierResidual D H s hs α u x = 0) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
      (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquareInterior),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a (interior_subset ha)
      let Q := costaGTChartHeightOperator s E (iteratedFDeriv ℝ 2 ψ a)
        (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a)
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ a,s * W.problem.solution a))
        (costaGTPhysicalGradientFromJet s E (W.problem.solutionGradient a))
      let V := W.problem.solutionHessian a
      (s^2 * W.rho^2 * inner ℝ P.1 P.1) * V ![(1,0),(1,0)] +
        2 * (s^2 * W.rho^2 * inner ℝ P.1 P.2) * V ![(1,0),(0,1)] +
        (s^2 * W.rho^2 * inner ℝ P.2 P.2) * V ![(0,1),(0,1)] =
          -(s * W.rho^2) * Q 0 := by
  obtain ⟨η,e,hη,he,hPDE⟩ := costaMeridian_assembled_interior_chart_equation H D harticle α K
  refine ⟨η,hη,e,he,?_⟩
  intro s hs hsmall u hu hres t₀ W a ha ψ E Q P V
  have hsym : V ![((1,0) : CostaGTPlane),(0,1)] = V ![((0,1) : CostaGTPlane),(1,0)] := by
    have hC2 := W.problem.solution_regular_interior.contDiffAt (isOpen_interior.mem_nhds ha)
    have hh := hC2.isSymmSndFDerivAt (by norm_num)
    change W.problem.solutionHessian a ![(1,0),(0,1)] =
      W.problem.solutionHessian a ![(0,1),(1,0)]
    rw [W.problem.solution_hessian_eq_iteratedFDeriv a ha]
    exact hh.iteratedFDeriv_cons
  have hm := costaGTChartHeightOperator_hessian_matrix s E (iteratedFDeriv ℝ 2 ψ a)
    (costaArticleSectionKernel D) (ψ a,s * W.problem.solution a) (W.problem.solutionGradient a) V hsym
  have hq : Q V = 0 := hPDE s hs u hsmall hu hres t₀ W a ha
  change Q V - Q 0 = _ at hm
  rw [hq,zero_sub] at hm
  have hmul := congrArg (fun z : ℝ => (s * W.rho^2) * z) hm
  dsimp [P] at *
  nlinarith

end SteklovLean.Costa
