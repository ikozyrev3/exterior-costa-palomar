module

public import SteklovLean.Costa.MeridianChartObliqueCorrection
public import SteklovLean.Costa.MeridianDirectionProfile

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual meridian-flow direction correction from the article is
quadratically small after pullback to every assembled GT boundary chart,
with the same quantitative control of its Hölder modulus. -/
theorem costaActualGTChart_actualObliqueCorrection_holder
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ B > 0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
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
        MemHolder α g ∧ costaScaledHolderSize s α g ≤ B*s^3 ∧
        ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
          (W : CostaActualGTChartAssembly H s hs α u t₀ K),
        ∃ q : costaGTBoundaryInterval → CostaPhysicalHoleBoundary s,
        ∃ v : costaGTBoundaryInterval → CostaGTPlane,
          (∀ x, (q x).val = costaTorusProjection
            (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x.val,0))) ∧
          (∀ x, ∀ hx : (x.val,0) ∈ costaGTOuterHalfSquare,
            let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
              W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x.val,0) hx
            v x = W.rho • E.symm (g (q x))) ∧
          (∀ x, ‖v x‖ ≤ (4*Real.pi*B)*s^2) ∧
          HolderOnWith (Real.toNNReal ((260*Real.pi*B)*s^2)) α v Set.univ := by
  obtain ⟨B,hB,d,hd,hprofile⟩ := costa_meridian_direction_first_order H D harticle
  obtain ⟨e,he,hcorrection⟩ := costaActualGTChart_scaledObliqueCorrection_holder H α hα K
  refine ⟨B,hB,min d e,lt_min hd he,?_⟩
  intro s hs hslt hr hn
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  obtain ⟨g,G,hval,_,_,hbound⟩ := hprofile s hs (hslt.trans_le (min_le_left _ _)) hr hn
  obtain ⟨hg,_,hsize⟩ := hbound α hα
  have hGnonneg : 0 ≤ costaScaledHolderSize s α G := by
    unfold costaScaledHolderSize
    positivity
  have hgsize : costaScaledHolderSize s α g ≤ B*s^3 := by
    nlinarith only [hsize,mul_nonneg hs.le hGnonneg]
  refine ⟨g,hval,hg,hgsize,?_⟩
  intro u t₀ W
  exact hcorrection s hs (hslt.trans_le (min_le_right _ _)) hr u t₀ W B hB.le g hg hgsize

end SteklovLean.Costa
