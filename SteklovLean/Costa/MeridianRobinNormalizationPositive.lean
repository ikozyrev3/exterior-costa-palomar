module

public import SteklovLean.Costa.MeridianActualThetaBoundaryChain
public import SteklovLean.Costa.MeridianThetaDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual meridian Robin zero-order coefficient is strictly positive
and comparable to the chart dilation uniformly for small physical holes. -/
theorem costaMeridian_assembledChart_robin_normalization_positive
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K)
        (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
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
        let β : CostaGTPlane := -(W.rho • E.symm V)
        let κ := W.rho - fderiv ℝ Θ (x,0) β / D.theta p.val
        W.rho/2 ≤ κ ∧ κ ≤ 3*W.rho/2 := by
  obtain ⟨M,hM,a,ha',hθ⟩ := costaChallenge_theta_meridian_quadratic H D ha
  let δ : ℝ := min a (min 1 (1/(4*(M+1))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W x hx p hp hpoint v hv E V Θ β κ
  have hs : ε < a ∧ ε < 1 ∧ ε < 1/(4*(M+1)) := by simpa [δ,lt_min_iff] using he
  have hε2 : ε^2 ≤ ε := by nlinarith [hs.2.1]
  have hsmall : M*ε^2 ≤ 1/4 := by
    have hh : ε*(4*(M+1)) < 1 := (lt_div_iff₀ (by positivity : 0 < 4*(M+1))).mp hs.2.2
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hε2)]
  let t : ℝ := mvfderiv SurfaceModel (fun q : costaRegularExteriorSet ε => D.theta q.val) p v
  have ht : |t| ≤ M*ε^2 := hθ ε hε hs.1 hr p hp v hv
  have hreg : p.val ∈ costaRegular := by rw [costaChallenge_regular]; exact p.property.1
  have hlower : (1/2:ℝ) ≤ D.theta p.val := D.theta_bound p.val hreg
  have hθpos : 0 < D.theta p.val := by linarith
  have hratio : |t / D.theta p.val| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hθpos]
    apply (div_le_iff₀ hθpos).2
    nlinarith [abs_nonneg t]
  have hsq : (x,0) ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num⟩
  have hchain := costaActualGTChartAssembly_theta_boundary_chain H D ha ε hε hr α u t₀ K W (x,0) hsq p hpoint v
  change t = fderiv ℝ Θ (x,0) (E.symm V) at hchain
  have hβ : fderiv ℝ Θ (x,0) β = -W.rho*t := by
    change fderiv ℝ Θ (x,0) (-(W.rho • E.symm V)) = _
    rw [map_neg,map_smul,← hchain]
    simp [smul_eq_mul]
  have hκ : κ = W.rho*(1+t/D.theta p.val) := by
    change W.rho - fderiv ℝ Θ (x,0) β / D.theta p.val = _
    rw [hβ]
    ring
  rw [hκ]
  have hrange := abs_le.mp hratio
  have hleft := mul_le_mul_of_nonneg_left hrange.1 W.rho_pos.le
  have hright := mul_le_mul_of_nonneg_left hrange.2 W.rho_pos.le
  constructor <;> nlinarith

end SteklovLean.Costa
