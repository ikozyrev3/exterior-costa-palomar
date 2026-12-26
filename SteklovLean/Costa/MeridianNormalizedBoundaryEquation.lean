module

public import SteklovLean.Costa.MeridianNormalizedActualForcing
public import SteklovLean.Costa.MeridianNormalizedObliqueControls
public import SteklovLean.Costa.MeridianRobinNormalization

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual meridian boundary equation has the exact unit-Robin form,
with the separately established normalized vector and geometric forcing. -/
theorem costaMeridian_assembledChart_normalized_boundary_equation
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ B > 0, ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K), R ≤ W.rho →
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
        (∀ (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
          (p : costaRegularExteriorSet ε) (hp : p.val ∈ frontier (costaPhysicalHoleDomain ε)),
          p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (x,0)) →
          ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) p v =
            D.position p.val - (inner ℝ (D.normal p.val) (D.position p.val) / D.theta p.val) •
              D.field (D.position p.val) →
          let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x,0) ⟨hx,by norm_num⟩
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) p v
          let Θ := fun a : CostaGTPlane => D.theta (costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart a))
          ε * W.problem.solutionGradient (x,0) (E.symm V) -
            ((ε*W.problem.solution (x,0))/D.theta p.val) * fderiv ℝ Θ (x,0) (E.symm V) -
            ε*W.problem.solution (x,0) = inner ℝ (D.normal p.val) (D.position p.val) →
          β₁ x * W.problem.solutionGradient (x,0) (1,0) +
            β₂ x * W.problem.solutionGradient (x,0) (0,1) + W.problem.solution (x,0) = F x) ∧
        ∀ Q : CostaGTFlatObliqueProblem K,
          Set.EqOn Q.beta1 β₁ costaGTBoundaryInterval → Set.EqOn Q.beta2 β₂ costaGTBoundaryInterval →
          CostaGTBoundaryVectorFirstOrderControls K Q (Real.toNNReal B) (Real.toNNReal B) := by
  obtain ⟨B,hB,a,ha',hvector⟩ := costaMeridian_assembledChart_normalized_oblique_controls H D ha α hα hα1 K R hR
  obtain ⟨C,hC,b,hb,hforcing⟩ := costaMeridian_assembledChart_normalized_actual_forcing H D ha α hα hα1 K
  obtain ⟨c,hc,hpositive⟩ := costaMeridian_assembledChart_robin_normalization_positive H D ha α K
  refine ⟨B,hB,C,hC,min a (min b c),by positivity,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W hRρ
  have hs : ε < a ∧ ε < b ∧ ε < c := by simpa [lt_min_iff] using he
  obtain ⟨hn,β₁,β₂,d₁,d₂,hβsmooth,hbb,hbh1,hbh2,hder,hderH,hidentity,hcontrols⟩ := hvector ε hε hs.1 hr u t₀ W hRρ
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  obtain ⟨F,dF,hreg,hcont,hdcont,hf,hfH,hdf,hdsmooth,hforcingeq⟩ := hforcing ε hε hs.2.1 hr u t₀ W
  refine ⟨hn,β₁,β₂,d₁,d₂,F,dF,hβsmooth,hbb,hbh1,hbh2,hder,hderH,hreg,hcont,hdcont,hf,hfH,hdf,hdsmooth,?_,hcontrols⟩
  intro x hx p hp hpoint v hv E V Θ heq
  let J := W.problem.solutionGradient (x,0)
  let T := fderiv ℝ Θ (x,0)
  let w := E.symm V
  let β : CostaGTPlane := -(W.rho • w)
  let κ : ℝ := W.rho-T β / D.theta p.val
  have hregp : p.val ∈ costaRegular := by rw [costaChallenge_regular]; exact p.property.1
  have hθ : D.theta p.val ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound p.val hregp))
  have hkpos := (hpositive ε hε hs.2.2 hr u t₀ W x hx p hp hpoint v hv).1
  change W.rho/2 ≤ κ at hkpos
  have hk : κ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by have := W.rho_pos; positivity : 0 < W.rho/2) hkpos)
  have hnorm := costaGTMeridian_normalize_robin_equation ε W.rho (D.theta p.val)
    (inner ℝ (D.normal p.val) (D.position p.val)) (W.problem.solution (x,0)) J T w hε.ne' hθ heq hk
  have hβ := hidentity x hx p hp hpoint v hv
  change κ⁻¹ • β = (β₁ x,β₂ x) at hβ
  have hF := hforcingeq x hx p hp hpoint v hv
  change F x = -(W.rho * inner ℝ (D.normal p.val) (D.position p.val))/(ε*κ) at hF
  change (κ⁻¹ • β).1*J (1,0)+(κ⁻¹ • β).2*J (0,1)+W.problem.solution (x,0) = _ at hnorm
  rw [hβ,← hF] at hnorm
  exact hnorm

end SteklovLean.Costa
