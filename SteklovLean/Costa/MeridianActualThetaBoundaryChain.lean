module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.BoundaryHessianActualChart
public import SteklovLean.Costa.ChallengeClosedRegularity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The geometric factor θ has the same directional derivative on the
physical exterior and on the actual assembled GT chart, including at its
boundary, after applying the inverse chart differential. -/
theorem costaActualGTChartAssembly_theta_boundary_chain
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (K : CostaGTFlatObliqueControls) (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ p : costaRegularExteriorSet s,
      p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a) →
      ∀ v : Plane,
        let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
          (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
        let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
          W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
        mvfderiv SurfaceModel (fun q : costaRegularExteriorSet s => D.theta q.val) p v =
          fderiv ℝ (fun x : CostaGTPlane => D.theta
            (costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart x))) a (E.symm V) := by
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro p hp v V E
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  let T : CostaParameterTorus → ℝ := fun q => D.theta q
  have hp' : p.val = costaTorusProjection (ψ a) := hp
  have hn : costaTorusPosition p.val ≠ 0 := norm_pos_iff.mp (hs.trans_le
    (costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H)) p).property)
  have hθ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ T p.val :=
    costaChallenge_theta_smooth D harticle p.val p.property.1 hn
  have hsub := (costaChallenge_exterior_inclusion_smooth H s hr hs p).mdifferentiableAt (by simp)
  have hθd := hθ.mdifferentiableAt (by simp)
  have hψ := (costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le
    W.gamma t₀ W.chart a ha).differentiableAt (by simp)
  have hproj := (contMDiff_costaTorusProjection (ψ a)).mdifferentiableAt (by simp)
  have hθψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) T (costaTorusProjection (ψ a)) := by
    rw [← hp']
    exact hθd
  have hcover := mvfderiv_comp_apply (f := costaTorusProjection) (g := T)
    (ψ a) hθψ hproj V
  have hexterior := mvfderiv_comp_apply (f := (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus))
    (g := T) p hθd hsub v
  have hθlift : DifferentiableAt ℝ (T ∘ costaTorusProjection) (ψ a) :=
    (((show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ T (costaTorusProjection (ψ a)) from hp' ▸ hθ).comp
      (ψ a) (contMDiff_costaTorusProjection (ψ a))).contDiffAt).differentiableAt (by simp)
  have hE : fderiv ℝ ψ a (E.symm V) = V := E.apply_symm_apply V
  have hchain := fderiv_comp a hθlift hψ
  change mvfderiv SurfaceModel (T ∘ (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus)) p v = _
  rw [hexterior]
  change _ = fderiv ℝ ((T ∘ costaTorusProjection) ∘ ψ) a (E.symm V)
  rw [hchain,ContinuousLinearMap.comp_apply,hE]
  have hprojid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) costaTorusProjection (ψ a) V = V := by
    rw [mfderiv_costaTorusProjection_id]; rfl
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) T p.val) V = _
  have hc := hcover
  rw [mvfderiv,mfderiv_eq_fderiv,hprojid] at hc
  rw [← hp'] at hc
  exact hc.symm

end SteklovLean.Costa
