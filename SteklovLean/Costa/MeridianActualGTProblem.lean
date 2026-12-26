module

public import SteklovLean.Costa.HolderProductProjections
public import SteklovLean.Costa.MeridianChartIndependentSourceOuter
public import SteklovLean.Costa.MeridianChartMatrixOuterHolder
public import SteklovLean.Costa.MeridianChartPrincipalEquation
public import SteklovLean.Costa.MeridianChartSymbolMatrix
public import SteklovLean.Costa.MeridianNormalizedBoundarySolution

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

/-- The nonlinear Costa meridian solution yields an actual flat oblique GT
problem with its true principal matrix, source, and normalized boundary data.
The source Hölder constant is uniform; no quantitative smallness is claimed. -/
theorem costaMeridian_actualGTProblem_of_solution
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ K' : CostaGTFlatObliqueControls, K'.alpha = α ∧ ∃ B S S_H : ℝ≥0, ∃ G > 0, ∃ η > 0, ∃ δ > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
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
      ∃ Q : CostaGTFlatObliqueProblem K', Q.solution = W.problem.solution ∧
        Q.solutionGradient = W.problem.solutionGradient ∧ Q.solutionHessian = W.problem.solutionHessian ∧
        Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
        Q.solutionSup = W.problem.solutionSup ∧ Q.sourceSup = S ∧ Q.sourceHolder = S_H ∧
        Q.boundarySup = Real.toNNReal (ε*G) ∧ Q.boundaryDerivativeSup = Real.toNNReal (ε*G) ∧
        Q.boundaryDerivativeHolder = Real.toNNReal (ε*G) ∧
        (∀ x (hx : x ∈ costaGTOuterHalfSquare),
          let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
          let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound x hx
          let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
            (ψ x,ε * W.problem.solution x))
            (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient x))
          let F := costaGTChartHeightOperator ε E (iteratedFDeriv ℝ 2 ψ x)
            (costaArticleSectionKernel D) (ψ x,ε * W.problem.solution x) (W.problem.solutionGradient x)
          Q.a11 x = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
          Q.a12 x = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
          Q.a22 x = ε^2*W.rho^2*inner ℝ P.2 P.2 ∧
          Q.source x = -(ε*W.rho^2)*F 0) ∧
        CostaGTBoundaryVectorFirstOrderControls K' Q B B ∧
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x) ∧
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.boundaryDerivative x) := by
  have hαle : α ≤ 1 := by exact_mod_cast hα1.le
  obtain ⟨B,hB,Cb,hCb,eb,heb,hboundary⟩ := costaMeridian_assembledChart_unitRobin_of_boundary_solution H D ha α hα hαle K R hR
  obtain ⟨CQ,ηQ,hηQ,eQ,heQ,hQ⟩ := costaActualGTChart_normalized_matrix_holder_outer H D ha α hαle K
  obtain ⟨M,hM,ηM,hηM,eM,heM,hMbound⟩ := costaActualGTChart_normalized_matrix_coefficient_bounds H D ha α K
  obtain ⟨ell,hell,upper,hupper,ηE,hηE,eE,heE,hellip⟩ := costaActualGTChart_normalized_matrix_ellipticity H D ha α K
  obtain ⟨S,hS,CS,ηS,hηS,eS,heS,hsource⟩ := costaMeridian_assembled_chart_independent_source_holder_outer H D ha α hαle K
  obtain ⟨ηP,hηP,eP,heP,hprincipal⟩ := costaMeridian_assembled_chart_matrix_equation H D ha α K
  let K' : CostaGTFlatObliqueControls := {
    alpha := α
    alpha_pos := hα
    alpha_lt_one := hα1
    ellipticityLower := ell
    ellipticityLower_pos := hell
    ellipticityUpper := upper
    ellipticityUpper_pos := hupper
    coefficientBound := Real.toNNReal M
    coefficientHolder := CQ
    obliqueLower := 1/24
    obliqueLower_pos := by norm_num
    boundaryVectorBound := Real.toNNReal B
    boundaryVectorHolder := Real.toNNReal B }
  let η := min ηQ (min ηM (min ηE (min ηS ηP)))
  let δ := min eb (min eQ (min eM (min eE (min eS eP))))
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨K',rfl,Real.toNNReal B,Real.toNNReal S,CS,Cb,hCb,η,hη,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc t₀ W hRρ
  have hs : ε < eb ∧ ε < eQ ∧ ε < eM ∧ ε < eE ∧ ε < eS ∧ ε < eP := by simpa [δ,lt_min_iff] using he
  have hu' : ‖u‖ < ηQ ∧ ‖u‖ < ηM ∧ ‖u‖ < ηE ∧ ‖u‖ < ηS ∧ ‖u‖ < ηP := by simpa [η,lt_min_iff] using hu
  obtain ⟨hn,β₁,β₂,d₁,d₂,F,dF,hβsmooth,hbb,hbh1,hbh2,hder,hderH,hreg,hcont,hdcont,hf,hfH,hdf,hdsmooth,hrobin,hcontrols⟩ :=
    hboundary ε hε hs.1 hr u t₀ W hRρ hbc
  obtain ⟨A,hAspec,hAholder⟩ := hQ ε hε hs.2.1 u hu'.1.le t₀ W
  obtain ⟨f,hfb,hfh,hfspec⟩ := hsource ε hε hs.2.2.2.2.1 u hu'.2.2.2.1.le t₀ W
  let a11 : CostaGTPlane → ℝ := fun x => (A x).1
  let a12 : CostaGTPlane → ℝ := fun x => (A x).2.1
  let a22 : CostaGTPlane → ℝ := fun x => (A x).2.2
  have ha11 : HolderOnWith CQ α a11 costaGTOuterHalfSquare := costaHolderOnWith_prod_fst _ _ _ A hAholder
  have ha12 : HolderOnWith CQ α a12 costaGTOuterHalfSquare :=
    costaHolderOnWith_prod_fst _ _ _ (fun x => (A x).2) (costaHolderOnWith_prod_snd _ _ _ A hAholder)
  have ha22 : HolderOnWith CQ α a22 costaGTOuterHalfSquare :=
    costaHolderOnWith_prod_snd _ _ _ (fun x => (A x).2) (costaHolderOnWith_prod_snd _ _ _ A hAholder)
  have habound (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare) :
      ‖a11 x‖ ≤ (Real.toNNReal M : ℝ) ∧ ‖a12 x‖ ≤ (Real.toNNReal M : ℝ) ∧ ‖a22 x‖ ≤ (Real.toNNReal M : ℝ) := by
    have hh := hMbound ε hε hs.2.2.1 u hu'.2.1.le t₀ W x hx
    have hspec := hAspec x hx
    dsimp only at hspec hh
    simp only [a11,a12,a22,hspec,Prod.fst,Prod.snd,Real.coe_toNNReal _ hM.le,Real.norm_eq_abs]
    exact hh
  have helliptic (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquare) (ξ : CostaGTPlane) :
      ell*(ξ.1^2+ξ.2^2) ≤ a11 x*ξ.1^2+2*a12 x*ξ.1*ξ.2+a22 x*ξ.2^2 ∧
      a11 x*ξ.1^2+2*a12 x*ξ.1*ξ.2+a22 x*ξ.2^2 ≤ upper*(ξ.1^2+ξ.2^2) := by
    have hh := hellip ε hε hs.2.2.2.1 u hu'.2.2.1.le t₀ W x hx ξ.1 ξ.2
    have hspec := hAspec x hx
    dsimp only at hspec hh
    simp only [a11,a12,a22,hspec,Prod.fst,Prod.snd]
    constructor <;> nlinarith only [hh.1,hh.2]
  have hsourceNeg : HolderOnWith CS α (fun x => -f x) costaGTOuterHalfSquare := by
    intro x hx y hy
    simpa only [edist_neg_neg] using hfh x hx y hy
  have hrobin' (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      β₁ x * W.problem.solutionGradient (x,0) (1,0) + β₂ x * W.problem.solutionGradient (x,0) (0,1) + W.problem.solution (x,0) = F x := hrobin x hx
  have hequation (x : CostaGTPlane) (hx : x ∈ costaGTOuterHalfSquareInterior) :
      costaGTFlatOperator a11 a12 a22 0 0 0 W.problem.solution x = -f x := by
    have hh := hprincipal ε hε hs.2.2.2.2.2 u hu'.2.2.2.2 hres t₀ W x hx
    have hspec := hAspec x (interior_subset hx)
    have hfs := hfspec x (interior_subset hx)
    have hsym : W.problem.solutionHessian x ![((1,0):CostaGTPlane),(0,1)] =
        W.problem.solutionHessian x ![((0,1):CostaGTPlane),(1,0)] := by
      have hC2 := W.problem.solution_regular_interior.contDiffAt (isOpen_interior.mem_nhds hx)
      have hsymmetric := hC2.isSymmSndFDerivAt (by norm_num)
      rw [W.problem.solution_hessian_eq_iteratedFDeriv x hx]
      exact hsymmetric.iteratedFDeriv_cons
    unfold costaGTFlatOperator
    simp only [Pi.zero_apply,zero_mul,add_zero]
    rw [← W.problem.solution_hessian_eq_iteratedFDeriv x hx]
    dsimp only at hspec hfs hh
    simp only [a11,a12,a22,hspec,Prod.fst,Prod.snd]
    rw [hfs]
    rw [← hsym]
    nlinarith only [hh]
  have hεC : 0 ≤ ε*Cb := by positivity
  let Q : CostaGTFlatObliqueProblem K' := {
    a11 := a11
    a12 := a12
    a22 := a22
    b1 := 0
    b2 := 0
    c := 0
    beta1 := β₁
    beta2 := β₂
    solution := W.problem.solution
    solutionGradient := W.problem.solutionGradient
    solutionHessian := W.problem.solutionHessian
    source := fun x => -f x
    boundaryData := F
    boundaryDerivative := dF
    solutionSup := W.problem.solutionSup
    sourceSup := Real.toNNReal S
    sourceHolder := CS
    boundarySup := Real.toNNReal (ε*Cb)
    boundaryDerivativeSup := Real.toNNReal (ε*Cb)
    boundaryDerivativeHolder := Real.toNNReal (ε*Cb)
    solution_regular_interior := W.problem.solution_regular_interior
    solution_continuous := W.problem.solution_continuous
    solution_gradient_continuous := W.problem.solution_gradient_continuous
    solution_hessian_continuous := W.problem.solution_hessian_continuous
    solution_hessian_holder := by
      have h := W.problem.solution_hessian_holder
      rwa [W.alpha_eq] at h
    solution_gradient_eq_fderiv := W.problem.solution_gradient_eq_fderiv
    solution_hessian_eq_iteratedFDeriv := W.problem.solution_hessian_eq_iteratedFDeriv
    a11_bound := fun x hx => (habound x hx).1
    a12_bound := fun x hx => (habound x hx).2.1
    a22_bound := fun x hx => (habound x hx).2.2
    b1_bound := by intro x hx; simp [K']
    b2_bound := by intro x hx; simp [K']
    c_bound := by intro x hx; simp [K']
    a11_holder := ha11
    a12_holder := ha12
    a22_holder := ha22
    b1_holder := by simp [HolderOnWith]
    b2_holder := by simp [HolderOnWith]
    c_holder := by simp [HolderOnWith]
    elliptic := helliptic
    beta1_bound := by intro x hx; simpa [K',Real.norm_eq_abs,Real.coe_toNNReal _ hB.le] using (hbb x hx).1
    beta2_bound := by intro x hx; simpa [K',Real.norm_eq_abs,Real.coe_toNNReal _ hB.le] using (hbb x hx).2.1
    beta1_holder := hbh1
    beta2_holder := hbh2
    oblique := fun x hx => (hbb x hx).2.2
    solution_bound := W.problem.solution_bound
    source_bound := by intro x hx; simpa [norm_neg,Real.coe_toNNReal _ hS.le] using hfb x hx
    source_holder := hsourceNeg
    boundary_regular_interior := hreg
    boundary_continuous := hcont
    boundary_derivative_continuous := hdcont
    boundary_derivative_eq_deriv := hdf
    boundary_bound := by intro x hx; simpa [Real.norm_eq_abs,Real.coe_toNNReal _ hεC] using (hf x hx).2.1
    boundary_derivative_bound := by
      intro x hx
      have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
      have hρ := W.rho_pos
      have hh := (hf x hx).2.2
      have hsmall : ε*W.rho*Cb ≤ ε*Cb := by
        have hh := mul_le_mul_of_nonneg_left hρone (mul_nonneg hε.le hCb.le)
        nlinarith only [hh]
      simpa [Real.norm_eq_abs,Real.coe_toNNReal _ hεC] using hh.trans hsmall
    boundary_derivative_holder := hfH
    equation := hequation
    robin_boundary := hrobin' }
  have hder' : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧ |d₁ x| ≤ B ∧ |d₂ x| ≤ B := by
    intro x hx
    obtain ⟨h1,h2,hb1,hb2⟩ := hder x hx
    have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
    have hh : W.rho*B ≤ B := by
      have ht := mul_le_mul_of_nonneg_right hρone hB.le
      nlinarith only [ht]
    exact ⟨h1,h2,hb1.trans hh,hb2.trans hh⟩
  have hderH' : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |d₁ x-d₁ y| ≤ B*|x-y|^(K'.alpha:ℝ) ∧ |d₂ x-d₂ y| ≤ B*|x-y|^(K'.alpha:ℝ) := by
    intro x hx y hy
    have hρ := W.rho_pos
    have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
    have hpow : W.rho^(α:ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρone (NNReal.coe_nonneg α)
    have hscale : W.rho*W.rho^(α:ℝ) ≤ 1 := by
      have hh := mul_le_mul hρone hpow (Real.rpow_nonneg hρ.le _) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith only [hh]
    have hdist : 0 ≤ |x-y|^(α:ℝ) := by positivity
    have hh := hderH x hx y hy
    have hb' : (B*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ≤ B*|x-y|^(α:ℝ) := by
      have ht := mul_le_mul_of_nonneg_left hscale hB.le
      nlinarith only [mul_le_mul_of_nonneg_right ht hdist]
    exact ⟨hh.1.trans hb',hh.2.trans hb'⟩
  have hctrl : CostaGTBoundaryVectorFirstOrderControls K' Q (Real.toNNReal B) (Real.toNNReal B) :=
    costaGTBoundaryVectorFirstOrderControls_of_components K' Q B hB.le β₁ β₂ d₁ d₂
      (fun _ _ => rfl) (fun _ _ => rfl) hder' hderH'
  refine ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,hctrl,hβsmooth,hdsmooth⟩
  intro x hx ψ E P' F'
  have hm := hAspec x hx
  have hf' := hfspec x hx
  change A x = (ε^2*W.rho^2*inner ℝ P'.1 P'.1,
    ε^2*W.rho^2*inner ℝ P'.1 P'.2,ε^2*W.rho^2*inner ℝ P'.2 P'.2) at hm
  change f x = (ε*W.rho^2)*F' 0 at hf'
  change (A x).1 = _ ∧ (A x).2.1 = _ ∧ (A x).2.2 = _ ∧ -f x = _
  rw [hm,hf']
  exact ⟨rfl,rfl,rfl,by ring⟩

end SteklovLean.Costa
