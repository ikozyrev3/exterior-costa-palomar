module

public import SteklovLean.Costa.ArticlePhysicalConormalPackaged
public import SteklovLean.Costa.MeridianActualChartProfileFirstOrder
public import SteklovLean.Costa.ObliqueConormalCorrection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The true meridian oblique direction on the selected article boundary has
uniform first-order Hölder chart coefficients, at the same physical point. -/
theorem costaMeridian_actualBoundary_oblique_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ y : ℂ, ‖y‖ = 1 →
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
      ∃ hfront : ∀ t : ℝ, costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) * saddleRescaledBoundaryArticleCoordinate ε radius y t) ∈
          frontier (costaPhysicalHoleDomain ε),
      (∀ r' : ℝ → ℝ, (∀ t : ℝ, r' t ∈ Ioo (1/2) (3/2) ∧
        ε • (r' t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r' t • saddleUnitCircleDirection y t)‖^2 +
          saddleGraphHeight (ε • (r' t • saddleUnitCircleDirection y t))^2 = ε^2) → r' = radius) ∧
      let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
      let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
      let q := costaPhysicalHoleFrontierCurve ε z hfront
      ∀ (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
      ∃ β₁ β₂ d₁ d₂ : ℝ → ℝ,
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β₁ x ∧ ContDiffAt ℝ ∞ β₂ x) ∧
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
        |d₁ x| ≤ ρ*C ∧ |d₂ x| ≤ ρ*C) ∧
      (∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
        |d₁ x-d₁ w| ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) ∧
        |d₂ x-d₂ w| ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ)) ∧
      ∀ (hγ' : ContDiff ℝ ∞ γ) (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖)
        (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
        (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
        (p : costaRegularExteriorSet ε) (hp : p.val ∈ frontier (costaPhysicalHoleDomain ε)),
        p.val = costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c (x,0)) →
        ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) p v =
          D.position p.val - (inner ℝ (D.normal p.val) (D.position p.val) / D.theta p.val) •
            D.field (D.position p.val) →
        let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ' t₀ c
          hspeed hsecond (x,0) ⟨hx,by norm_num⟩
        let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
          (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) p v
        ((- (ρ • E.symm V)) : CostaGTPlane) = (β₁ x,β₂ x) := by
  obtain ⟨A,hA,a,ha',hconormal⟩ := costaArticleBoundary_physicalConormal_components_packaged H α hα hα1
  obtain ⟨P,hP,B,hB,b,hb,hcorrection⟩ := costaMeridian_actualBoundary_correction_first_order H D ha α hα1
  refine ⟨A+B,by positivity,min a (min b 1),by positivity,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro y hy
  have hs : ε < a ∧ ε < b ∧ ε < 1 := by simpa [lt_min_iff] using he
  obtain ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,hcharts⟩ := hconormal ε hε hs.1 y hy
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  refine ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,?_⟩
  intro γ z q t₀ c ρ hρ hρle
  obtain ⟨u,v,du,dv,hsmooth,hcone,hder,hdu,hdv⟩ := hcharts t₀ c ρ hρ hρle
  let ff : ℝ → ℂ := fun x => P (ε,Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x)))
  let qq : ℝ → ℝ × ℝ := fun x => costaBoundaryProjectionVectorCoordinates γ t₀ (ff x)
  let g : ℝ → ℝ := fun x => (ε^2*Real.pi)*(qq x).1
  let h : ℝ → ℝ := fun x => (ε^2*Real.pi)*((qq x).2-deriv c.graphFunction (ρ*x)*(qq x).1)
  obtain ⟨dg,dh,hcorrder,hcorrH,hcorr⟩ :=
    hcorrection ε hε hs.2.1 hr hn y hy radius hspec hγ t₀ c ρ hρ hρle
  have hconeH : ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
      |du x-du w| ≤ (A*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) ∧
      |dv x-dv w| ≤ (A*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) := fun x hx w hw =>
        ⟨hdu x hx w hw,hdv x hx w hw⟩
  have hε2 : ε^2 ≤ 1 := by nlinarith [sq_nonneg (ε-1)]
  obtain ⟨hfirst,hholder⟩ := costaGTBoundary_conormal_sub_correction_first_order α ε ρ A B hε2 hρ.le hA.le hB.le
    u v du dv g h dg dh hder hcorrder hconeH hcorrH
  have hgsmooth : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ h x := by
    intro x hx
    exact costaArticleBoundary_chartCorrection_smooth P hP ε γ hγ t₀ c ρ hρ hρle x hx
  refine ⟨fun x => u x-g x,fun x => v x-h x,fun x => du x-dg x,fun x => dv x-dh x,
    ?_,hfirst,hholder,?_⟩
  · intro x hx
    exact ⟨(hsmooth x hx).1.sub (hgsmooth x hx).1,(hsmooth x hx).2.sub (hgsmooth x hx).2⟩
  ·
    intro hγ' hspeed hsecond x hx p hp hpoint v' hv E V
    have hmap := costaGTPhysicalArticleMap_boundary_graph_point γ t₀ c (by linarith : 0 < ‖deriv γ t₀‖) ε ρ hρ hρle x hx
    have hpq : q (c.parameterChart.symm (ρ*x)) = (⟨p.val,hp⟩ : CostaPhysicalHoleBoundary ε) := by
      apply Subtype.ext
      change costaTorusProjection (omega + ((ε/Real.pi:ℝ):ℂ)*γ (c.parameterChart.symm (ρ*x))) = p.val
      rw [hpoint,hmap]
      simp [smul_eq_mul]
    have hc := hcone hγ' hspeed hsecond x hx
    change (ε*ρ) • E.symm (show ℂ from costaBoundaryMUnitConormal H ε hat
      (q (c.parameterChart.symm (ρ*x)))) = (u x,v x) at hc
    rw [hpq] at hc
    have hh := hcorr x hx hspeed hsecond p hp hpoint v' hv
    change ρ • E.symm (V + ε • (show ℂ from costaBoundaryMUnitConormal H ε hat ⟨p.val,hp⟩)) = (g x,h x) at hh
    exact costaGT_normalizedOblique_eq_conormal_sub_correction ε ρ E
      (show ℂ from costaBoundaryMUnitConormal H ε hat ⟨p.val,hp⟩) V (u x) (v x) (g x) (h x) hc hh

end SteklovLean.Costa
