module

public import SteklovLean.Costa.MeridianActualFlatBoundaryEquation
public import SteklovLean.Costa.MeridianNormalizedBoundaryEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- A solution of the actual geometric boundary condition satisfies the
uniformly controlled unit-Robin equation on each assembled chart. -/
theorem costaMeridian_assembledChart_unitRobin_of_boundary_solution
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ B > 0, ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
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
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∃ β₁ β₂ d₁ d₂ F dF : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β₁ x ∧ ContDiffAt ℝ ∞ β₂ x) ∧
        (∀ x ∈ costaGTBoundaryInterval, |β₁ x| ≤ B ∧ |β₂ x| ≤ B ∧ (1/24:ℝ) ≤ β₂ x) ∧
        HolderOnWith (Real.toNNReal B) α β₁ costaGTBoundaryInterval ∧
        HolderOnWith (Real.toNNReal B) α β₂ costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryInterval,
          HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
          |d₁ x| ≤ W.rho*B ∧ |d₂ x| ≤ W.rho*B) ∧
        (∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
          |d₁ x-d₁ y| ≤ (B*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ∧
          |d₂ x-d₂ y| ≤ (B*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ)) ∧
        ContDiffOn ℝ 1 F costaGTBoundaryIntervalInterior ∧
        ContinuousOn F costaGTBoundaryInterval ∧ ContinuousOn dF costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (dF x) x ∧
          |F x| ≤ ε*C ∧ |dF x| ≤ ε*W.rho*C) ∧
        HolderOnWith (Real.toNNReal (ε*C)) α dF costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryIntervalInterior, dF x = deriv F x) ∧
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ dF x) ∧
        (∀ x ∈ costaGTBoundaryInterval,
          β₁ x * W.problem.solutionGradient (x,0) (1,0) +
            β₂ x * W.problem.solutionGradient (x,0) (0,1) + W.problem.solution (x,0) = F x) ∧
        ∀ Q : CostaGTFlatObliqueProblem K,
          Set.EqOn Q.beta1 β₁ costaGTBoundaryInterval → Set.EqOn Q.beta2 β₂ costaGTBoundaryInterval →
          CostaGTBoundaryVectorFirstOrderControls K Q (Real.toNNReal B) (Real.toNNReal B) := by
  obtain ⟨B,hB,C,hC,a,ha',hpackage⟩ := costaMeridian_assembledChart_normalized_boundary_equation H D ha α hα hα1 K R hR
  obtain ⟨T,hT,b,hb,hflat⟩ := costaChallenge_weighted_flow_time_flat_boundary_equation H D ha α K
  refine ⟨B,hB,C,hC,min a b,lt_min ha' hb,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W hRρ hboundary
  obtain ⟨hn,β₁,β₂,d₁,d₂,F,dF,hβsmooth,hbb,hbh1,hbh2,hder,hderH,hreg,hcont,hdcont,hf,hfH,hdf,hdsmooth,hnormal,hcontrols⟩ :=
    hpackage ε hε (he.trans_le (min_le_left _ _)) hr u t₀ W hRρ
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  obtain ⟨g,G,hg,hG,hsize,hflatW⟩ := hflat ε hε (he.trans_le (min_le_right _ _)) hr hn
  refine ⟨hn,β₁,β₂,d₁,d₂,F,dF,hβsmooth,hbb,hbh1,hbh2,hder,hderH,hreg,hcont,hdcont,hf,hfH,hdf,hdsmooth,?_,hcontrols⟩
  intro x hx
  obtain ⟨hsq,p,hpb,hpoint,hpfront,hiff⟩ := hflatW u t₀ W x hx
  obtain ⟨v,⟨hv,hformula,_,_,_,_,_⟩,_⟩ := hiff.mp (hboundary p hpb)
  exact hnormal x hx p hpfront hpoint v hv hformula

end SteklovLean.Costa
