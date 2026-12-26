module

public import SteklovLean.Costa.MeridianChartActualObliqueCorrection
public import SteklovLean.Costa.MeridianChartBoundarySpeed
public import SteklovLean.Costa.MeridianChartConormalHolder
public import SteklovLean.Costa.MeridianChartConormalLower

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The exact normalized meridian-flow boundary direction has uniform norm
and Hölder bounds, and its normal component is at most −1/16 on the GT
boundary interval. The physical direction profile is retained explicitly. -/
theorem costaActualGTChart_actualObliqueDirection_holder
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
        ∃ β : costaGTBoundaryInterval → CostaGTPlane,
          (∀ x, (q x).val = costaTorusProjection
            (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x.val,0))) ∧
          (∀ x, ∀ hx : (x.val,0) ∈ costaGTOuterHalfSquare,
            let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
              W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x.val,0) hx
            β x = W.rho • E.symm
              ((-s) • (show ℂ from costaBoundaryMUnitConormal H s hat (q x)) + g (q x))) ∧
          (∀ x, ‖β x‖ ≤ B) ∧ (∀ x, (1/48 : ℝ) ≤ ‖β x‖) ∧
          (∀ x, (β x).2 ≤ -(1/16 : ℝ)) ∧ HolderOnWith C α β Set.univ := by
  obtain ⟨Bc,hBc,ec,hec,hcorrection⟩ := costaActualGTChart_actualObliqueCorrection_holder H D harticle α hα K
  obtain ⟨Bn,hBn,Cn,en,hen,hconormal⟩ := costaActualGTChart_normalizedConormal_holder H α hα K
  obtain ⟨el,hel,hlower⟩ := costaActualGTChart_normalizedConormal_norm_lower H α K
  obtain ⟨ep,hep,hpositive⟩ := costaActualGTChart_normalizedConormal_normal_lower H α K
  let B : ℝ := Bn + 4*Real.pi*Bc
  let L : ℝ := (Cn : ℝ) + 260*Real.pi*Bc
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let e := min ep (min ec (min en (min el (min 1 (1/(1+192*Real.pi*Bc))))))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨B,hB,Real.toNNReal L,e,he,?_⟩
  intro s hs hse hrat hn
  letI := costaExteriorChartedSpace H s hs hrat
  letI := costaExteriorChartedSpace_isManifold H s hs hrat
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  have hsall : s < ec ∧ s < en ∧ s < el ∧ s < 1 ∧ s < 1/(1+192*Real.pi*Bc) := by
    have hh := hse.trans_le (min_le_right ep _)
    simpa [lt_min_iff] using hh
  have hs2 : s^2 ≤ 1 := by nlinarith only [hs.le,hsall.2.2.2.1.le,sq_nonneg (s-1)]
  have hsq : s^2 ≤ s := by nlinarith only [hs.le,hsall.2.2.2.1.le]
  have hsmall : (4*Real.pi*Bc)*s^2 < 1/48 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 1+192*Real.pi*Bc)).mp hsall.2.2.2.2
    have hc := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4*Real.pi*Bc by positivity)
    nlinarith only [hh,hc,hs.le]
  obtain ⟨g,hg,_,_,hfields⟩ := hcorrection s hs hsall.1 hrat hn
  refine ⟨g,hg,?_⟩
  intro u t₀ W
  obtain ⟨q₁,v₁,hq₁,hv₁,hv₁bound,hv₁holder⟩ := hfields u t₀ W
  obtain ⟨q₂,v₂,hq₂,hv₂,hv₂bound,hv₂holder⟩ := hconormal s hs hsall.2.1 hrat hn u t₀ W
  have hqeq (x : costaGTBoundaryInterval) : q₁ x = q₂ x := by
    apply Subtype.ext
    exact (hq₁ x).trans (hq₂ x).symm
  let β := fun x => v₁ x - v₂ x
  refine ⟨q₁,β,hq₁,?_,?_,?_,?_,?_⟩
  · intro x hx E
    change v₁ x - v₂ x = _
    rw [hv₁ x hx,hv₂ x hx,← hqeq x]
    rw [map_add]
    let n : ℂ := costaBoundaryMUnitConormal H s hat (q₁ x)
    change W.rho • E.symm (g (q₁ x)) - (s*W.rho) • E.symm n =
      W.rho • (E.symm ((-s) • n) + E.symm (g (q₁ x)))
    rw [E.symm.map_smul,smul_add,smul_smul]
    module
  · intro x
    have hc : (4*Real.pi*Bc)*s^2 ≤ 4*Real.pi*Bc := by
      nlinarith only [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 4*Real.pi*Bc by positivity)]
    change ‖v₁ x - v₂ x‖ ≤ B
    exact (norm_sub_le _ _).trans (by dsimp [B]; linarith only [hv₁bound x,hv₂bound x,hc])
  · intro x
    have hx : (x.val,0) ∈ costaGTOuterHalfSquare := by
      change x.val ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
      exact ⟨x.property,by norm_num⟩
    have hn := hlower s hs hsall.2.2.1 hn u t₀ W (x.val,0) hx (q₁ x)
    have hmain : (1/24 : ℝ) ≤ ‖v₂ x‖ := by
      rw [hv₂ x hx,← hqeq x]
      exact hn
    have hd := norm_sub_norm_le (v₂ x) (v₁ x)
    rw [norm_sub_rev] at hd
    change (1/48 : ℝ) ≤ ‖v₁ x - v₂ x‖
    nlinarith only [hmain,hv₁bound x,hsmall,hd]
  · intro x
    have hx : (x.val,0) ∈ costaGTOuterHalfSquare := by
      change x.val ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
      exact ⟨x.property,by norm_num⟩
    have hp := hpositive s hs (hse.trans_le (min_le_left _ _)) hn
      u t₀ W x.val x.property (q₁ x) (hq₁ x)
    have hmain : (1/8 : ℝ) ≤ (v₂ x).2 := by
      rw [hv₂ x hx,← hqeq x]
      exact hp
    have hcoord := norm_snd_le (v₁ x)
    rw [Real.norm_eq_abs] at hcoord
    have hc := (abs_le.mp hcoord).2
    change (v₁ x - v₂ x).2 ≤ -(1/16 : ℝ)
    simp only [Prod.snd_sub]
    nlinarith only [hmain,hv₁bound x,hsmall,hc]
  · apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    have hh₁ := hv₁holder.dist_le hx hy
    have hh₂ := hv₂holder.dist_le hx hy
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 260*Real.pi*Bc*s^2)] at hh₁
    have hc : (260*Real.pi*Bc)*s^2 ≤ 260*Real.pi*Bc := by
      nlinarith only [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 260*Real.pi*Bc by positivity)]
    change dist (v₁ x - v₂ x) (v₁ y - v₂ y) ≤ _
    calc
      _ ≤ dist (v₁ x) (v₁ y) + dist (v₂ x) (v₂ y) := dist_sub_sub_le _ _ _ _
      _ ≤ ((260*Real.pi*Bc)*s^2) * dist x y ^ (α : ℝ) +
          (Cn : ℝ) * dist x y ^ (α : ℝ) := add_le_add hh₁ hh₂
      _ ≤ L * dist x y ^ (α : ℝ) := by
        dsimp [L]
        calc
          _ ≤ (260*Real.pi*Bc) * dist x y ^ (α : ℝ) +
              (Cn : ℝ) * dist x y ^ (α : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg _)) le_rfl
          _ = _ := by ring

end SteklovLean.Costa
