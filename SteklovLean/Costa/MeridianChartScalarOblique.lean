module

public import SteklovLean.Costa.BoundaryVectorCoefficientAdapter
public import SteklovLean.Costa.MeridianChartActualObliqueHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The exact Costa meridian direction supplies the scalar coefficient
functions, bounds and positive normal component required by the flat GT
problem, uniformly over actual assembled charts. -/
theorem costaActualGTChart_oblique_scalar_coefficients
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ B > 0, ∃ C : ℝ≥0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∃ g : C(CostaPhysicalHoleBoundary s,ℂ),
        (∀ (p : costaRegularExteriorSet s) (hp : p.val ∈ frontier (costaPhysicalHoleDomain s)),
          let X := fun q : costaRegularExteriorSet s => D.position q.val
          let b := inner ℝ (D.normal p.val) (X p)
          ∀ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / D.theta p.val) • D.field (X p) →
            let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
              (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
            g ⟨p.val,hp⟩ = V + s • (show ℂ from costaBoundaryMUnitConormal H s hat ⟨p.val,hp⟩)) ∧
        ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
          (W : CostaActualGTChartAssembly H s hs α u t₀ K),
        ∃ q : costaGTBoundaryInterval → CostaPhysicalHoleBoundary s,
        ∃ β₁ β₂ : ℝ → ℝ,
          (∀ x, (q x).val = costaTorusProjection
            (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x.val,0))) ∧
          (∀ (x : costaGTBoundaryInterval) (hx : (x.val,0) ∈ costaGTOuterHalfSquare),
            let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
              W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x.val,0) hx
            let v := W.rho • E.symm
              ((-s) • (show ℂ from costaBoundaryMUnitConormal H s hat (q x)) + g (q x))
            β₁ x.val = -v.1 ∧ β₂ x.val = -v.2) ∧
          (∀ x ∈ costaGTBoundaryInterval, ‖β₁ x‖ ≤ B ∧ ‖β₂ x‖ ≤ B ∧ (1/16 : ℝ) ≤ β₂ x) ∧
          HolderOnWith C α β₁ costaGTBoundaryInterval ∧
          HolderOnWith C α β₂ costaGTBoundaryInterval := by
  obtain ⟨B,hB,C,e,he,hactual⟩ := costaActualGTChart_actualObliqueDirection_holder H D harticle α hα K
  refine ⟨B,hB,C,e,he,?_⟩
  intro s hs hse hr hn
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  obtain ⟨g,hg,hcharts⟩ := hactual s hs hse hr hn
  refine ⟨g,hg,?_⟩
  intro u t₀ W
  obtain ⟨q,v,hq,hv,hbound,_,hsign,hholder⟩ := hcharts u t₀ W
  let F := costaGTBoundaryNegVectorExtension v
  have hc := costaGTBoundaryNegVectorExtension_controls v α C B (1/16) hbound hholder hsign
  refine ⟨q,fun x => (F x).1,fun x => (F x).2,hq,?_,hc⟩
  intro x hx E w
  have heq := hv x hx
  dsimp only [F,costaGTBoundaryNegVectorExtension]
  simp only [dif_pos x.property,Prod.fst_neg,Prod.snd_neg]
  rw [heq]
  exact ⟨rfl,rfl⟩

end SteklovLean.Costa
