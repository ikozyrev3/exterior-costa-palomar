module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.MeridianC3PhysicalInverse

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Every positive chart dilation transfers any finite order through the genuine inverse. -/
theorem costaActualGTChartAssembly_contDiffWithinAt_of_scaledSection
    (n : ℕ) (r : ℝ) (hr : 0 < r)
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (t₀ : ℝ) (K : CostaGTFlatObliqueControls)
    (W : CostaActualGTChartAssembly H ε hε α u t₀ K) (f : ℂ → Space)
    (hf : ContDiffOn ℝ n (fun q => f (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
      (costaGTSpatialDilation r q))) costaGTQuarterHalfSquare) :
    ContDiffWithinAt ℝ n f (costaPhysicalHoleClosedLift ε)
      (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart 0) := by
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
  have houter : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hquarter : (0 : CostaGTPlane) ∈ costaGTQuarterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 128 : ℝ)) (1 / 128) ∧ (0 : ℝ) ∈ Icc (-(1 / 128 : ℝ)) 0
    norm_num
  have hψ : ContDiffAt ℝ ∞ ψ 0 :=
    costaGTPhysicalArticleMap_contDiffAt_smooth ε W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart 0 houter
  let L := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
    W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound 0 houter
  have hderiv : HasFDerivAt ψ (L : CostaGTPlane →L[ℝ] ℂ) 0 := by
    change HasFDerivAt ψ (fderiv ℝ ψ 0) 0
    exact (hψ.differentiableAt (by simp)).hasFDerivAt
  let g : ℂ → CostaGTPlane := hψ.localInverse hderiv (by simp)
  have hg : ContDiffAt ℝ ∞ g (ψ 0) := hψ.to_localInverse hderiv (by simp)
  have hg0 : g (ψ 0) = 0 := hψ.localInverse_apply_image hderiv (by simp)
  have hright : ∀ᶠ z : ℂ in 𝓝 (ψ 0), ψ (g z) = z := by
    have hs := hψ.hasStrictFDerivAt' hderiv (by simp)
    have hh := hs.eventually_right_inverse
    simpa [g, ContDiffAt.localInverse] using hh
  let a := min (r/128) (1/512:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hsmall : ∀ᶠ z : ℂ in 𝓝 (ψ 0), ‖g z‖ < a := by
    have h := hg.continuousAt.eventually (Metric.ball_mem_nhds (g (ψ 0)) ha)
    filter_upwards [h] with z hz
    simpa [Metric.mem_ball, dist_eq_norm, hg0] using hz
  let j : ℂ → CostaGTPlane := fun z => r⁻¹ • g z
  have hj0 : j (ψ 0) = 0 := by simp [j,hg0]
  have hj : ContDiffWithinAt ℝ n j (costaPhysicalHoleClosedLift ε) (ψ 0) := by
    exact ((hg.of_le (by simp)).const_smul r⁻¹).contDiffWithinAt
  have hmaps : j ⁻¹' costaGTQuarterHalfSquare ∈ 𝓝[costaPhysicalHoleClosedLift ε] (ψ 0) := by
    filter_upwards [hright.filter_mono nhdsWithin_le_nhds, hsmall.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hzright hzsmall hzclosed
    have hbound : ‖g z‖ < r/128 ∧ ‖g z‖ < (1/512:ℝ) := by
      simpa [a,lt_min_iff] using hzsmall
    have hzside : (g z).2 ≤ 0 := by
      apply (costaActualGTChartAssembly_closedLift_iff_near_center H ε hε α u t₀ K W (g z) hbound.2).mp
      simpa only [ψ, hzright] using hzclosed
    have hinv : 0 < r⁻¹ := inv_pos.mpr hr
    have hcoord (i : Fin 2) : r⁻¹ * |![ (g z).1,(g z).2 ] i| < (1/128:ℝ) := by
      have hi : |![ (g z).1,(g z).2 ] i| < r/128 := by
        fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one] <;>
          first | exact (norm_fst_le (g z)).trans_lt hbound.1 | exact (norm_snd_le (g z)).trans_lt hbound.1
      have hh := mul_lt_mul_of_pos_left hi hinv
      have he : r⁻¹ * (r/128) = (1/128:ℝ) := by field_simp
      rw [he] at hh
      exact hh
    have hp1abs : |r⁻¹ * (g z).1| < (1/128:ℝ) := by
      rw [abs_mul,abs_of_pos hinv]
      simpa using hcoord 0
    have hp2abs : |r⁻¹ * (g z).2| < (1/128:ℝ) := by
      rw [abs_mul,abs_of_pos hinv]
      simpa using hcoord 1
    have hp1 := abs_lt.mp hp1abs
    have hp2 := abs_lt.mp hp2abs
    change (r⁻¹ * (g z).1 ∈ Icc (-(1 / 128 : ℝ)) (1 / 128)) ∧
      (r⁻¹ * (g z).2 ∈ Icc (-(1 / 128 : ℝ)) 0)
    exact ⟨⟨hp1.1.le,hp1.2.le⟩,⟨hp2.1.le,mul_nonpos_of_nonneg_of_nonpos hinv.le hzside⟩⟩
  have hcomp := (hf 0 hquarter).comp_of_preimage_mem_nhdsWithin_of_eq (ψ 0) hj hmaps hj0
  have heq : (fun z => f (ψ (costaGTSpatialDilation r (j z)))) =ᶠ[𝓝[costaPhysicalHoleClosedLift ε] (ψ 0)] f := by
    filter_upwards [hright.filter_mono nhdsWithin_le_nhds] with z hz
    have hjz : costaGTSpatialDilation r (j z) = g z := by
      simp [costaGTSpatialDilation,j,smul_smul,hr.ne']
    simp only [hjz,hz]
  have heq0 : f (ψ (costaGTSpatialDilation r (j (ψ 0)))) = f (ψ 0) := by
    simp [j,hg0,costaGTSpatialDilation]
  exact hcomp.congr_of_eventuallyEq heq.symm heq0.symm

/-- The local torus lift preserves arbitrary finite regularity. -/
theorem costaRegularExterior_contMDiffAt_order_of_physicalLift
    (n : ℕ)
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hr : ε < costaExteriorAtlasRadius H)
    (F : CostaParameterTorus → Space) (f : ℂ → Space)
    (p : costaRegularExteriorSet ε) (z₀ : ℂ) (hz₀ : costaTorusProjection z₀ = p.val)
    (hf : ContDiffWithinAt ℝ n f (costaPhysicalHoleClosedLift ε) z₀)
    (heq : ∀ z ∈ costaPhysicalHoleClosedLift ε, f z = F (costaTorusProjection z)) :
    letI := costaExteriorChartedSpace H ε hε hr
    letI := costaExteriorChartedSpace_isManifold H ε hε hr
    ContMDiffAt SurfaceModel 𝓘(ℝ, Space) n (fun q : costaRegularExteriorSet ε => F q.val) p := by
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  obtain ⟨c,hz,hc⟩ := isLocalHomeomorph_costaTorusProjection z₀
  have hcproj : (c : ℂ → CostaParameterTorus) = costaTorusProjection := hc.symm
  have hpTarget : p.val ∈ c.target := by
    have h := c.map_source hz
    simpa only [hcproj,hz₀] using h
  have hbase : c.symm p.val = z₀ := by
    rw [← hz₀, ← hcproj]
    exact c.left_inv hz
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm p.val :=
    contMDiffAt_costa_cover_inverse c hcproj p.val hpTarget
  have hinc := (costaChallenge_exterior_inclusion_smooth H ε hr hε p).of_le
    (show (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by norm_num)
  let g : costaRegularExteriorSet ε → ℂ := fun q => c.symm q.val
  have hg : ContMDiffAt SurfaceModel 𝓘(ℝ, ℂ) n g p := (hL.of_le (by norm_num)).comp p hinc
  let U : Set (costaRegularExteriorSet ε) := {q | q.val ∈ c.target}
  have hU : U ∈ 𝓝 p := (c.open_target.preimage continuous_subtype_val).mem_nhds hpTarget
  have hmap : MapsTo g U (costaPhysicalHoleClosedLift ε) := by
    intro q hq
    change costaTorusProjection (c.symm q.val) ∈ costaPhysicalHoleDomain ε
    rw [← hcproj, c.right_inv hq]
    exact q.property.2
  have hc3 := (hf.contMDiffWithinAt.comp_of_eq hg.contMDiffWithinAt hmap hbase)
  have hlocal := hc3.contMDiffAt hU
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hU] with q hq
  change F q.val = f (c.symm q.val)
  have hz : c.symm q.val ∈ costaPhysicalHoleClosedLift ε := hmap hq
  rw [heq _ hz]
  rw [← hcproj,c.right_inv hq]


end SteklovLean.Costa
