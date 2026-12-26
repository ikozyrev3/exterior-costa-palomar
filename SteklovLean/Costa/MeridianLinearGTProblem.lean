module

public import SteklovLean.Costa.MeridianNormalizedBoundarySolution
public import SteklovLean.Costa.MeridianReplaceBoundaryGT

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

/-- The true boundary condition can be imposed on the assembled linear
Jacobi GT problem while preserving its actual interior equation and data.
The replacement boundary vector has the corrected C¹,α controls. -/
theorem costaMeridian_linearGTProblem_of_boundary_solution
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (K : CostaGTFlatObliqueControls) (hK : K.alpha = α) (R : ℝ) (hR : 0 < R) :
    ∃ B > 0, ∃ C > 0, ∃ δ > 0,
    let K' : CostaGTFlatObliqueControls := { K with
      obliqueLower := 1/24, obliqueLower_pos := by norm_num
      boundaryVectorBound := Real.toNNReal B, boundaryVectorHolder := Real.toNNReal B }
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K), R ≤ W.rho →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε α u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ∃ Q : CostaGTFlatObliqueProblem K',
        Q.solution = W.problem.solution ∧ Q.solutionGradient = W.problem.solutionGradient ∧
        Q.solutionHessian = W.problem.solutionHessian ∧
        Q.solutionSup = W.problem.solutionSup ∧ Q.sourceSup = W.problem.sourceSup ∧
        Q.sourceHolder = W.problem.sourceHolder ∧
        Q.boundarySup = Real.toNNReal (ε*C) ∧ Q.boundaryDerivativeSup = Real.toNNReal (ε*C) ∧
        Q.boundaryDerivativeHolder = Real.toNNReal (ε*C) ∧
        CostaGTBoundaryVectorFirstOrderControls K' Q (Real.toNNReal B) (Real.toNNReal B) := by
  obtain ⟨B,hB,C,hC,δ,hδ,hboundary⟩ :=
    costaMeridian_assembledChart_unitRobin_of_boundary_solution H D ha α hα hα1.le K R hR
  refine ⟨B,hB,C,hC,δ,hδ,?_⟩
  intro K' ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W hRW hbc
  obtain ⟨hn,β₁,β₂,d₁,d₂,F,dF,hβsmooth,hbb,hbh1,hbh2,hder,hderH,hreg,hcont,hdcont,hf,hfH,hdf,hdsmooth,hrobin,hcontrols⟩ :=
    hboundary ε hε he hr u t₀ W hRW hbc
  have hεC : 0 ≤ ε*C := mul_nonneg hε.le hC.le
  have hb1 : HolderOnWith (Real.toNNReal B) K.alpha β₁ costaGTBoundaryInterval := by simpa only [hK] using hbh1
  have hb2 : HolderOnWith (Real.toNNReal B) K.alpha β₂ costaGTBoundaryInterval := by simpa only [hK] using hbh2
  have hbH : HolderOnWith (Real.toNNReal (ε*C)) K.alpha dF costaGTBoundaryInterval := by simpa only [hK] using hfH
  have hf' (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
      |F x| ≤ (Real.toNNReal (ε*C) : ℝ) ∧ |dF x| ≤ (Real.toNNReal (ε*C) : ℝ) := by
    rw [Real.coe_toNNReal _ hεC]
    have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
    have hsmall : ε*W.rho*C ≤ ε*C := by
      have hh := mul_le_mul_of_nonneg_left hρone hεC
      nlinarith only [hh]
    exact ⟨(hf x hx).2.1,(hf x hx).2.2.trans hsmall⟩
  obtain ⟨Q,hβ1,hβ2,hsol,hgrad,hhess,hsup,hss,hsh,hbs,hbd,hbh⟩ :=
    costaGTFlatObliqueProblem_replace_boundary K W.problem β₁ β₂ F dF
      (Real.toNNReal B) (Real.toNNReal (ε*C))
      (by simpa [Real.coe_toNNReal _ hB.le] using hbb) hb1 hb2 hreg hcont hdcont hdf hf' hbH hrobin
  have hder' : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧ |d₁ x| ≤ B ∧ |d₂ x| ≤ B := by
    intro x hx
    obtain ⟨h1,h2,hb1,hb2⟩ := hder x hx
    have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
    have hh : W.rho*B ≤ B := by nlinarith only [mul_le_mul_of_nonneg_right hρone hB.le]
    exact ⟨h1,h2,hb1.trans hh,hb2.trans hh⟩
  have hderH' : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |d₁ x-d₁ y| ≤ B*|x-y|^(K'.alpha:ℝ) ∧ |d₂ x-d₂ y| ≤ B*|x-y|^(K'.alpha:ℝ) := by
    intro x hx y hy
    have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
    have hpow : W.rho^(α:ℝ) ≤ 1 := Real.rpow_le_one W.rho_pos.le hρone (NNReal.coe_nonneg α)
    have hscale : W.rho*W.rho^(α:ℝ) ≤ 1 := by
      nlinarith only [mul_le_mul hρone hpow (Real.rpow_nonneg W.rho_pos.le _) (by norm_num : (0:ℝ) ≤ 1)]
    have hb' : (B*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ≤ B*|x-y|^(α:ℝ) := by
      have ht := mul_le_mul_of_nonneg_left hscale hB.le
      nlinarith only [mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (abs_nonneg (x-y)) (α:ℝ))]
    have hh := hderH x hx y hy
    simpa only [show K'.alpha = α from hK] using And.intro (hh.1.trans hb') (hh.2.trans hb')
  have hctrl : CostaGTBoundaryVectorFirstOrderControls K' Q (Real.toNNReal B) (Real.toNNReal B) :=
    costaGTBoundaryVectorFirstOrderControls_of_components K' Q B hB.le β₁ β₂ d₁ d₂
      (fun x hx => congrFun hβ1 x) (fun x hx => congrFun hβ2 x) hder' hderH'
  exact ⟨Q,hsol,hgrad,hhess,hsup,hss,hsh,hbs,hbd,hbh,hctrl⟩

end SteklovLean.Costa
