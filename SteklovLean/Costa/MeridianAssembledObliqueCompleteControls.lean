module

public import SteklovLean.Costa.MeridianAssembledObliqueFirstOrder
public import SteklovLean.Costa.MeridianChartScalarOblique

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The true assembled meridian oblique vector simultaneously has uniform
value, Hölder, positive normal and first-order Hölder controls. -/
theorem costaMeridian_assembledChart_oblique_complete_controls
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ B > 0, ∃ L : ℝ≥0, ∃ C > 0, ∃ δ > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∃ β₁ β₂ d₁ d₂ : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β₁ x ∧ ContDiffAt ℝ ∞ β₂ x) ∧
        (∀ x ∈ costaGTBoundaryInterval, ‖β₁ x‖ ≤ B ∧ ‖β₂ x‖ ≤ B ∧ (1/16:ℝ) ≤ β₂ x) ∧
        HolderOnWith L α β₁ costaGTBoundaryInterval ∧ HolderOnWith L α β₂ costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryInterval,
          HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
          |d₁ x| ≤ W.rho*C ∧ |d₂ x| ≤ W.rho*C) ∧
        (∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
          |d₁ x-d₁ w| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-w|^(α:ℝ) ∧
          |d₂ x-d₂ w| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-w|^(α:ℝ)) ∧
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
          ((- (W.rho • E.symm V)) : CostaGTPlane) = (β₁ x,β₂ x)) ∧
        ∀ Q : CostaGTFlatObliqueProblem K,
          Set.EqOn Q.beta1 β₁ costaGTBoundaryInterval → Set.EqOn Q.beta2 β₂ costaGTBoundaryInterval →
          CostaGTBoundaryVectorFirstOrderControls K Q (Real.toNNReal C) (Real.toNNReal C) := by
  obtain ⟨C,hC,a,ha',hfirst⟩ := costaMeridian_assembledChart_oblique_first_order H D ha α hα hα1 K
  obtain ⟨B,hB,L,b,hb,hscalar⟩ := costaActualGTChart_oblique_scalar_coefficients H D ha α hα1 K
  obtain ⟨c,hc,hpoints⟩ := costaActualGTChartAssembly_boundary_points H α K
  obtain ⟨T,hT,d,hd,hdir⟩ := costaChallenge_meridian_direction_cubic H D ha
  let δ := min a (min b (min c (min d (costaPhysicalHoleFrontierRadius H))))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min ha' (lt_min hb (lt_min hc (lt_min hd (costaPhysicalHoleFrontierRadius_pos H))))
  refine ⟨B,hB,L,C,hC,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W
  have hs : ε < a ∧ ε < b ∧ ε < c ∧ ε < d ∧ ε < costaPhysicalHoleFrontierRadius H := by
    simpa [δ,lt_min_iff] using he
  obtain ⟨hn,β₁,β₂,d₁,d₂,hsmooth,hder,hderH,hidentity,hcontrols⟩ := hfirst ε hε hs.1 hr u t₀ W
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  obtain ⟨g,hg,hcharts⟩ := hscalar ε hε hs.2.1 hr hn
  obtain ⟨q,b₁,b₂,hq,hbval,hbound,hhold₁,hhold₂⟩ := hcharts u t₀ W
  have heq : ∀ x ∈ costaGTBoundaryInterval, b₁ x = β₁ x ∧ b₂ x = β₂ x := by
    intro x hx
    obtain ⟨hsq,p,hpb,hpoint⟩ := hpoints ε hε hs.2.2.1 hr u t₀ W x hx
    have hlevel := (costaRegularExterior_boundary_iff H ε hε hr hs.2.2.2.2 p).mp hpb
    have hpos : ‖costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = ε := by
      change ‖ε⁻¹ • costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = 1 at hlevel
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε)] at hlevel
      have hh := congrArg (fun a : ℝ => ε*a) hlevel
      simpa [← mul_assoc,hε.ne'] using hh
    have hpfront : p.val ∈ frontier (costaPhysicalHoleDomain ε) := by
      rw [costaPhysicalHoleDomain_frontier_eq_sphere H ε hε hs.2.2.2.2]
      exact ⟨p.property.1,hpos⟩
    obtain ⟨_,_,v,⟨hv,_,_,_⟩,_⟩ := hdir ε hε hs.2.2.2.1 hr p hpfront
    let xx : costaGTBoundaryInterval := ⟨x,hx⟩
    have hqeq : q xx = (⟨p.val,hpfront⟩ : CostaPhysicalHoleBoundary ε) := by
      apply Subtype.ext
      exact (hq xx).trans hpoint.symm
    have hgval := hg p hpfront v hv
    let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
      (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) p v
    let N : ℂ := costaBoundaryMUnitConormal H ε hat ⟨p.val,hpfront⟩
    have hvec : (-ε) • N + g (q xx) = V := by
      rw [hqeq]
      change (-ε) • N + g ⟨p.val,hpfront⟩ = V
      rw [show g ⟨p.val,hpfront⟩ = V+ε • N from hgval]
      simp
    let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
      W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x,0) hsq
    have hb' := hbval xx hsq
    rw [hqeq] at hb'
    change b₁ x = -(W.rho • E.symm ((-ε) • N + g ⟨p.val,hpfront⟩)).1 ∧
      b₂ x = -(W.rho • E.symm ((-ε) • N + g ⟨p.val,hpfront⟩)).2 at hb'
    have hvec' : (-ε) • N + g ⟨p.val,hpfront⟩ = V := by simpa [hqeq] using hvec
    rw [hvec'] at hb'
    have hi := hidentity x hx p hpfront hpoint v hv
    change -(W.rho • E.symm V) = (β₁ x,β₂ x) at hi
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.snd hi
    simp only [Prod.fst_neg,Prod.snd_neg] at h1 h2
    exact ⟨hb'.1.trans h1,hb'.2.trans h2⟩
  have hnewbound : ∀ x ∈ costaGTBoundaryInterval, ‖β₁ x‖ ≤ B ∧ ‖β₂ x‖ ≤ B ∧ (1/16:ℝ) ≤ β₂ x := by
    intro x hx
    obtain ⟨h1,h2⟩ := heq x hx
    simpa [← h1,← h2] using hbound x hx
  have hnewhold₁ : HolderOnWith L α β₁ costaGTBoundaryInterval := by
    intro x hx y hy
    rw [← (heq x hx).1,← (heq y hy).1]
    exact hhold₁ x hx y hy
  have hnewhold₂ : HolderOnWith L α β₂ costaGTBoundaryInterval := by
    intro x hx y hy
    rw [← (heq x hx).2,← (heq y hy).2]
    exact hhold₂ x hx y hy
  exact ⟨hn,β₁,β₂,d₁,d₂,hsmooth,hnewbound,hnewhold₁,hnewhold₂,hder,hderH,hidentity,hcontrols⟩

end SteklovLean.Costa
