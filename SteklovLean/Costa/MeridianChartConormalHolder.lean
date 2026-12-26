module

public import SteklovLean.Costa.FlatNormalCurvature
public import SteklovLean.Costa.MeridianChartObliqueCorrection
public import SteklovLean.Costa.RobinConormalReplacement
public import SteklovLean.Costa.UniformConormalScale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal Topology ContDiff Manifold
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual unit conormal pulled back by the normalized inverse GT chart
has uniform norm and Hölder bounds on the fixed boundary interval. -/
theorem costaActualGTChart_normalizedConormal_holder
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ B > 0, ∃ C : ℝ≥0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      ∃ q : costaGTBoundaryInterval → CostaPhysicalHoleBoundary s,
      ∃ v : costaGTBoundaryInterval → CostaGTPlane,
        (∀ x, (q x).val = costaTorusProjection
          (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x.val,0))) ∧
        (∀ x, ∀ hx : (x.val,0) ∈ costaGTOuterHalfSquare,
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x.val,0) hx
          v x = (s*W.rho) • E.symm (show ℂ from costaBoundaryMUnitConormal H s hat (q x))) ∧
        (∀ x, ‖v x‖ ≤ B) ∧ HolderOnWith C α v Set.univ := by
  obtain ⟨A,hA,d,hd,hquad⟩ := costaBoundaryMUnitConormal_quadratic H
  obtain ⟨f,hf,hflat⟩ := costaBoundaryFlatOutwardNormal_scaled_holder H
  obtain ⟨r,hr,hcorrection⟩ := costaActualGTChart_scaledObliqueCorrection_holder H α hα K
  let Nbound : ℝ := (1/Real.pi)*(1+8*Real.pi^2)+A
  have hNbound : 0 < Nbound := by dsimp [Nbound]; positivity
  let e := min d (min f (min r 1))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨4*Real.pi*Nbound,by positivity,Real.toNNReal (260*Real.pi*Nbound),e,he,?_⟩
  intro s hs hse hrat hn
  letI := costaExteriorChartedSpace H s hs hrat
  letI := costaExteriorChartedSpace_isManifold H s hs hrat
  intro hat
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  have hsall : s < d ∧ s < f ∧ s < r ∧ s < 1 := by simpa [e,lt_min_iff] using hse
  obtain ⟨W,hWspec,hWmem,hWsize⟩ := hquad s hs hsall.1 hn α hα
  let N0 : C(CostaPhysicalHoleBoundary s,ℂ) :=
    ⟨costaBoundaryFlatOutwardNormal s,
      (contMDiff_costaBoundaryFlatOutwardNormal H s hs hn).continuous⟩
  have hN0 := hflat s hs hsall.2.1 hn α hα
  change MemHolder α N0 ∧ costaScaledHolderSize s α N0 ≤ _ at hN0
  let N : C(CostaPhysicalHoleBoundary s,ℂ) := (1/Real.pi : ℝ) • N0 + W
  have hNspec (q : CostaPhysicalHoleBoundary s) :
      N q = (show ℂ from costaBoundaryMUnitConormal H s hat q) := by
    change (1/Real.pi : ℝ) • costaBoundaryFlatOutwardNormal s q + W q = _
    rw [hWspec q]
    abel
  have hNmem : MemHolder α N := hN0.1.smul.add hWmem
  have hNs : costaScaledHolderSize s α N ≤ Nbound := by
    have hh := costaScaledHolderSize_add_complex s hs α ((1/Real.pi : ℝ) • N0) W hN0.1.smul hWmem
    rw [costaScaledHolderSize_const_smul s α N0 hN0.1,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1/Real.pi)] at hh
    have hs2 : s^2 ≤ 1 := by nlinarith only [hs.le,hsall.2.2.2.le,sq_nonneg (s-1)]
    have hWb : costaScaledHolderSize s α W ≤ A := by
      exact hWsize.trans (by nlinarith only [hs2,hA])
    dsimp [Nbound,N]
    nlinarith only [hh,hN0.2,hWb,show 0 < 1/Real.pi by positivity]
  let g : C(CostaPhysicalHoleBoundary s,ℂ) := s • N
  have hg : MemHolder α g := hNmem.smul
  let b : ℝ := Nbound / s^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hgsize : costaScaledHolderSize s α g ≤ b*s^3 := by
    dsimp [g,b]
    rw [costaScaledHolderSize_const_smul s α N hNmem,Real.norm_eq_abs,abs_of_pos hs]
    calc
      _ ≤ s*Nbound := mul_le_mul_of_nonneg_left hNs hs.le
      _ = (Nbound/s^2)*s^3 := by field_simp [ne_of_gt hs]
  intro u t₀ W'
  obtain ⟨q,v,hq,hvspec,hvbound,hvholder⟩ :=
    hcorrection s hs hsall.2.2.1 hrat u t₀ W' b hb g hg hgsize
  refine ⟨q,v,hq,?_,?_,?_⟩
  · intro x hx E
    rw [hvspec x hx]
    change W'.rho • E.symm (s • N (q x)) = _
    rw [hNspec,map_smul,smul_smul]
    congr 1
    ring
  · intro x
    have hh := hvbound x
    have hfactor : (4*Real.pi*b)*s^2 = 4*Real.pi*Nbound := by
      dsimp [b]
      field_simp [ne_of_gt hs]
    simpa only [hfactor] using hh
  · have hfactor : ((260*Real.pi*b)*s^2) = 260*Real.pi*Nbound := by
      dsimp [b]
      field_simp [ne_of_gt hs]
    simpa only [hfactor] using hvholder

end SteklovLean.Costa
