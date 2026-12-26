module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.RealBoundaryNormalForm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff Manifold Classical

/-- Coordinates on the two-dimensional model, with the normal coordinate first. -/
def costaPairPlane : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

lemma costaPairPlane_zero (x : ℝ × ℝ) : costaPairPlane x 0 = x.1 := by
  rfl


def costaHalfPair (x : EuclideanHalfSpace 2) : ℝ × ℝ :=
  costaPairPlane.symm x.val

lemma costaHalfPair_nonneg (x : EuclideanHalfSpace 2) : 0 ≤ (costaHalfPair x).1 := by
  change 0 ≤ (costaPairPlane.symm x.val).1
  rw [← costaPairPlane_zero, ContinuousLinearEquiv.apply_symm_apply]
  exact x.property

def costaPairHalf (p : ℝ × ℝ) (hp : 0 ≤ p.1) : EuclideanHalfSpace 2 :=
  ⟨costaPairPlane p, by rw [costaPairPlane_zero]; exact hp⟩

@[simp] lemma costaHalfPair_pairHalf (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    costaHalfPair (costaPairHalf p hp) = p := costaPairPlane.symm_apply_apply p

@[simp] lemma costaPairHalf_halfPair (x : EuclideanHalfSpace 2) :
    costaPairHalf (costaHalfPair x) (costaHalfPair_nonneg x) = x := by
  apply Subtype.ext
  exact costaPairPlane.apply_symm_apply _

lemma continuous_costaHalfPair : Continuous costaHalfPair :=
  costaPairPlane.symm.continuous.comp continuous_subtype_val


section Restriction
variable {X : Type*} [TopologicalSpace X] (S : Set X)
    (d : OpenPartialHomeomorph X (ℝ × ℝ)) (q₀ : S)
    (hs : ∀ x ∈ d.source, x ∈ S ↔ 0 ≤ (d x).1)
include S d q₀ hs

/-- Inverse of the restricted chart, with an arbitrary value outside its target. -/
def costaHalfChartInv (y : EuclideanHalfSpace 2) : S :=
  if hy : costaHalfPair y ∈ d.target then
    ⟨d.symm (costaHalfPair y), (hs _ (d.map_target hy)).2
      (by rw [d.right_inv hy]; exact costaHalfPair_nonneg y)⟩
  else q₀

lemma costaHalfChartInv_val (y : EuclideanHalfSpace 2) (hy : costaHalfPair y ∈ d.target) :
    (costaHalfChartInv S d q₀ hs y).val = d.symm (costaHalfPair y) := by
  simp only [costaHalfChartInv, dif_pos hy]

lemma costaHalfChart_forward_eq (q : S) (hq : q.val ∈ d.source) :
    (𝓡∂ 2).symm (costaPairPlane (d q.val)) =
      costaPairHalf (d q.val) ((hs _ hq).1 q.property) := by
  apply modelWithCornersEuclideanHalfSpace_symm_apply_of_le

/-- Restriction of an adapted ambient chart to its closed half-space side. -/
def costaHalfChart : OpenPartialHomeomorph S (EuclideanHalfSpace 2) where
  toFun q := (𝓡∂ 2).symm (costaPairPlane (d q.val))
  invFun := costaHalfChartInv S d q₀ hs
  source := {q | q.val ∈ d.source}
  target := {y | costaHalfPair y ∈ d.target}
  map_source' := by
    intro q hq
    change costaHalfPair ((𝓡∂ 2).symm (costaPairPlane (d q.val))) ∈ d.target
    rw [costaHalfChart_forward_eq S d q₀ hs q hq, costaHalfPair_pairHalf]
    exact d.map_source hq
  map_target' := by
    intro y hy
    change (costaHalfChartInv S d q₀ hs y).val ∈ d.source
    rw [costaHalfChartInv_val S d q₀ hs y hy]
    exact d.map_target hy
  left_inv' := by
    intro q hq
    apply Subtype.ext
    have he : costaHalfPair ((𝓡∂ 2).symm (costaPairPlane (d q.val))) = d q.val := by
      rw [costaHalfChart_forward_eq S d q₀ hs q hq, costaHalfPair_pairHalf]
    have ht : costaHalfPair ((𝓡∂ 2).symm (costaPairPlane (d q.val))) ∈ d.target :=
      he.symm ▸ d.map_source hq
    rw [costaHalfChartInv_val S d q₀ hs _ ht, he, d.left_inv hq]
  right_inv' := by
    intro y hy
    change (𝓡∂ 2).symm (costaPairPlane (d (costaHalfChartInv S d q₀ hs y).val)) = y
    rw [costaHalfChartInv_val S d q₀ hs y hy, d.right_inv hy]
    have he : costaPairPlane (costaHalfPair y) = y.val := costaPairPlane.apply_symm_apply _
    rw [he]
    exact (𝓡∂ 2).left_inv y
  open_source := d.open_source.preimage continuous_subtype_val
  open_target := d.open_target.preimage continuous_costaHalfPair
  continuousOn_toFun := by
    exact (𝓡∂ 2).continuous_symm.comp_continuousOn
      (costaPairPlane.continuous.comp_continuousOn
        (d.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)))
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc : ContinuousOn (fun y => d.symm (costaHalfPair y))
        {y | costaHalfPair y ∈ d.target} :=
      d.symm.continuousOn.comp continuous_costaHalfPair.continuousOn (fun _ h => h)
    exact hc.congr (fun y hy => costaHalfChartInv_val S d q₀ hs y hy)

end Restriction

/-- Smoothness of transitions for two adapted half-space charts. -/
lemma costaHalfChart_transition
    (S : Set CostaParameterTorus) (q₀ q₁ : S)
    (c d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hc : ∀ x ∈ c.source, x ∈ S ↔ 0 ≤ (c x).1)
    (hd : ∀ x ∈ d.source, x ∈ S ↔ 0 ≤ (d x).1)
    (hci : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hdd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source) :
    let a := costaHalfChart S c q₀ hc
    let b := costaHalfChart S d q₁ hd
    ContDiffOn ℝ ∞
      ((𝓡∂ 2) ∘ (a.symm ≫ₕ b) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (a.symm ≫ₕ b).source ∩ range (𝓡∂ 2)) := by
  dsimp only
  let a := costaHalfChart S c q₀ hc
  let b := costaHalfChart S d q₁ hd
  change ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (a.symm ≫ₕ b) ∘ (𝓡∂ 2).symm) _
  have htr := costa_smooth_chart_transition_contDiffOn c d hci hdd
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => costaPairPlane (d (c.symm (costaPairPlane.symm x)))
  have hF : ContDiffOn ℝ ∞ F
      (costaPairPlane.symm ⁻¹' (c.target ∩ c.symm ⁻¹' d.source)) :=
    costaPairPlane.contDiff.comp_contDiffOn
      (htr.comp costaPairPlane.symm.contDiff.contDiffOn (fun _ h => h))
  apply (hF.mono ?_).congr
  · intro x hx
    obtain ⟨hxtr, ⟨y, hy⟩⟩ := hx
    change (𝓡∂ 2).symm x ∈ (a.symm ≫ₕ b).source at hxtr
    have hya : (𝓡∂ 2).symm x ∈ a.target := hxtr.1
    have hyb : a.symm ((𝓡∂ 2).symm x) ∈ b.source := hxtr.2
    have hpair : costaHalfPair ((𝓡∂ 2).symm x) = costaPairPlane.symm x := by
      rw [← hy]
      change costaHalfPair ((𝓡∂ 2).symm ((𝓡∂ 2) y)) = _
      rw [(𝓡∂ 2).left_inv y]
      rfl
    have hct : costaHalfPair ((𝓡∂ 2).symm x) ∈ c.target := hya
    have hinv : (a.symm ((𝓡∂ 2).symm x)).val =
        c.symm (costaPairPlane.symm x) := by
      change (costaHalfChartInv S c q₀ hc ((𝓡∂ 2).symm x)).val = _
      rw [costaHalfChartInv_val S c q₀ hc _ hct, hpair]
    have hds : (a.symm ((𝓡∂ 2).symm x)).val ∈ d.source := hyb
    have hbs := costaHalfChart_forward_eq S d q₁ hd
      (a.symm ((𝓡∂ 2).symm x)) hyb
    change (𝓡∂ 2) (b (a.symm ((𝓡∂ 2).symm x))) = F x
    change (𝓡∂ 2) ((𝓡∂ 2).symm (costaPairPlane (d (a.symm ((𝓡∂ 2).symm x)).val))) = _
    rw [hbs]
    change costaPairPlane (d (a.symm ((𝓡∂ 2).symm x)).val) = F x
    rw [hinv]
  · intro x hx
    obtain ⟨hxtr, ⟨y, hy⟩⟩ := hx
    have hct : costaHalfPair ((𝓡∂ 2).symm x) ∈ c.target := hxtr.1
    have hds : (a.symm ((𝓡∂ 2).symm x)).val ∈ d.source := hxtr.2
    have hpair : costaHalfPair ((𝓡∂ 2).symm x) = costaPairPlane.symm x := by
      rw [← hy]
      change costaHalfPair ((𝓡∂ 2).symm ((𝓡∂ 2) y)) = _
      rw [(𝓡∂ 2).left_inv y]
      rfl
    have hinv : (a.symm ((𝓡∂ 2).symm x)).val =
        c.symm (costaPairPlane.symm x) := by
      change (costaHalfChartInv S c q₀ hc ((𝓡∂ 2).symm x)).val = _
      rw [costaHalfChartInv_val S c q₀ hc _ hct, hpair]
    refine ⟨?_, ?_⟩
    · change costaPairPlane.symm x ∈ c.target
      rwa [hpair] at hct
    · change c.symm (costaPairPlane.symm x) ∈ d.source
      rwa [hinv] at hds

/-- An atlas obtained by restricting smooth adapted ambient charts to a
closed side. -/
@[instance_reducible]
def costaHalfChartedSpace
    (S : Set CostaParameterTorus)
    (d : S → OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hs : ∀ q : S, ∀ x ∈ (d q).source, x ∈ S ↔ 0 ≤ ((d q) x).1)
    (hq : ∀ q : S, q.val ∈ (d q).source) :
    ChartedSpace (EuclideanHalfSpace 2) S where
  atlas := Set.range (fun q => costaHalfChart S (d q) q (hs q))
  chartAt := fun q => costaHalfChart S (d q) q (hs q)
  mem_chart_source := hq
  chart_mem_atlas q := Set.mem_range_self q

lemma costaHalfChartedSpace_isManifold
    (S : Set CostaParameterTorus)
    (d : S → OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hs : ∀ q : S, ∀ x ∈ (d q).source, x ∈ S ↔ 0 ≤ ((d q) x).1)
    (hq : ∀ q : S, q.val ∈ (d q).source)
    (hd : ∀ q, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (d q) (d q).source)
    (hdi : ∀ q, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (d q).symm (d q).target) :
    letI := costaHalfChartedSpace S d hs hq
    IsManifold (𝓡∂ 2) ∞ S := by
  letI := costaHalfChartedSpace S d hs hq
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := he
  obtain ⟨q', rfl⟩ := he'
  exact costaHalfChart_transition S q q' (d q) (d q') (hs q) (hs q') (hdi q) (hd q')

/-- Translate a smooth ambient chart by a constant in its coordinates. -/
def costaTranslatedChart (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (v : ℝ × ℝ) : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ) :=
  d.trans (Homeomorph.addRight v).toOpenPartialHomeomorph

lemma costaTranslatedChart_smooth
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ)) (v : ℝ × ℝ)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (costaTranslatedChart d v)
        (costaTranslatedChart d v).source ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (costaTranslatedChart d v).symm
        (costaTranslatedChart d v).target := by
  have ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : ℝ × ℝ => x + v) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : ℝ × ℝ => x - v) :=
    (contDiff_id.sub contDiff_const).contMDiff
  constructor
  · exact ha.comp_contMDiffOn (hd.mono (by
      intro x hx
      exact hx.1))
  · exact hi.comp (hb.contMDiffOn) (by
      intro x hx
      exact hx.2)

/-- Restrict an ambient chart to an open set in its source. -/
lemma costaRestrOpen_smooth
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (U : Set CostaParameterTorus) (hU : IsOpen U)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (d.restrOpen U hU) (d.restrOpen U hU).source ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (d.restrOpen U hU).symm (d.restrOpen U hU).target := by
  constructor
  · exact hd.mono (by intro x hx; exact hx.1)
  · exact (hi.mono (by
      intro x hx
      exact hx.1)).congr (by
        intro x hx
        rfl)

/-- A chart centred at an interior point, restricted to a positive coordinate
and to the interior of the chosen side. -/
lemma costaInteriorHalfChart
    (S : Set CostaParameterTorus) (q : CostaParameterTorus) (hq : q ∈ interior S) :
    ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
      q ∈ d.source ∧ (∀ x ∈ d.source, x ∈ S ↔ 0 ≤ (d x).1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target := by
  let c := (costaTorusChart q).trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph
  have hc : q ∈ c.source := ⟨mem_costaTorusChart_source q, mem_univ _⟩
  let v : ℝ × ℝ := (1 - (c q).1, 0)
  let d := costaTranslatedChart c v
  have hd : q ∈ d.source := ⟨hc, mem_univ _⟩
  have hdq : (d q).1 = 1 := by change (c q).1 + (1 - (c q).1) = 1; ring
  have hpos : IsOpen (d.source ∩ (fun x => (d x).1) ⁻¹' Ioi 0) :=
    (continuous_fst.comp_continuousOn d.continuousOn).isOpen_inter_preimage
      d.open_source isOpen_Ioi
  let U := interior S ∩ (d.source ∩ (fun x => (d x).1) ⁻¹' Ioi 0)
  have hU : IsOpen U := isOpen_interior.inter hpos
  have hqU : q ∈ U := ⟨hq, hd, by change 0 < (d q).1; rw [hdq]; norm_num⟩
  have hcsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c.symm c.target := by
    have hmem : costaTorusChart q ∈ atlas ℂ CostaParameterTorus :=
      ⟨q, rfl⟩
    have h₁ := contMDiffOn_of_mem_maximalAtlas
      (I := 𝓘(ℝ, ℂ)) (n := ∞) (show costaTorusChart q ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ _ from
        (IsManifold.subset_maximalAtlas hmem))
    have h₂ := contMDiffOn_symm_of_mem_maximalAtlas
      (I := 𝓘(ℝ, ℂ)) (n := ∞) (IsManifold.subset_maximalAtlas hmem)
    constructor
    · have h₁' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (costaTorusChart q) c.source :=
        h₁.mono (fun _ h => h.1)
      exact Complex.equivRealProdCLM.contDiff.contMDiff.comp_contMDiffOn h₁'
    · have h₂' := h₂.comp Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn
          (show c.target ⊆ Complex.equivRealProdCLM.symm ⁻¹' (costaTorusChart q).target from
            fun _ h => h.2)
      exact h₂'
  have hdsm := costaTranslatedChart_smooth c v hcsm.1 hcsm.2
  have husm := costaRestrOpen_smooth d U hU hdsm.1 hdsm.2
  refine ⟨d.restrOpen U hU, ⟨hd, hqU⟩, ?_, husm.1, husm.2⟩
  intro x hx
  have hxU : x ∈ U := hx.2
  exact ⟨fun _ => (show 0 < (d x).1 from hxU.2.2).le,
    fun _ => interior_subset hxU.1⟩

/-- The regular portion of the physical exterior in the torus. -/
def costaRegularExteriorSet (ε : ℝ) : Set CostaParameterTorus :=
  costaRegularTorusDomain ∩ costaPhysicalHoleDomain ε

lemma costaExteriorBoundaryHalfChart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (q : CostaParameterTorus) (hq : q ∈ frontier (costaPhysicalHoleDomain ε))
    (z : ℂ) (d : OpenPartialHomeomorph CostaParameterTorus
      (ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker))
    (hfin : Module.finrank ℝ (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker = 1)
    (hdq : q ∈ d.source) (hdv : d q = (ε, 0))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ)
      𝓘(ℝ, ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker) ∞ d d.source)
    (hdi : ContMDiffOn
      𝓘(ℝ, ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker) 𝓘(ℝ, ℂ) ∞ d.symm d.target)
    (hs : ∀ x ∈ d.source, x ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d x).1)
    (hreg : q ∈ costaRegularTorusDomain) :
    ∃ c : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
      q ∈ c.source ∧ (∀ x ∈ c.source, x ∈ costaRegularExteriorSet ε ↔ 0 ≤ (c x).1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c.symm c.target := by
  obtain ⟨c, hc, hfst, hzero, hcs, hci⟩ := costa_normal_form_real_model hfin d hd hdi
  let b := costaTranslatedChart c (-ε, 0)
  have hb := costaTranslatedChart_smooth c (-ε, 0) hcs hci
  let e := b.restrOpen costaRegularTorusDomain isOpen_costaRegularTorusDomain
  have he := costaRestrOpen_smooth b costaRegularTorusDomain isOpen_costaRegularTorusDomain hb.1 hb.2
  have hqc : q ∈ c.source := hc.symm ▸ hdq
  have hqb : q ∈ b.source := ⟨hqc, mem_univ _⟩
  refine ⟨e, ⟨hqb, hreg⟩, ?_, he.1, he.2⟩
  intro x hx
  have hxc : x ∈ c.source := hx.1.1
  have hxr : x ∈ costaRegularTorusDomain := hx.2
  change (x ∈ costaRegularTorusDomain ∧ x ∈ costaPhysicalHoleDomain ε) ↔
    0 ≤ (c x).1 + -ε
  rw [hs x (hc ▸ hxc), ← hfst x]
  constructor
  · intro hh
    linarith [hh.2]
  · intro hh
    exact ⟨hxr, by linarith⟩

/-- Adapted charts at every point of the regular exterior, including its
boundary. The radius is uniform over the whole physical frontier. -/
theorem costaRegularExterior_charts_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ q : costaRegularExteriorSet ε,
      ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
        q.val ∈ d.source ∧
        (∀ x ∈ d.source, x ∈ costaRegularExteriorSet ε ↔ 0 ≤ (d x).1) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target := by
  classical
  obtain ⟨ρ, hρ, _, hb⟩ := costa_exists_smooth_physical_hole_open_torus_charts hHM
  refine ⟨ρ, hρ, fun ε hε hερ q => ?_⟩
  by_cases hi : q.val ∈ interior (costaRegularExteriorSet ε)
  · exact costaInteriorHalfChart _ _ hi
  · have hnot : q.val ∉ interior (costaPhysicalHoleDomain ε) := by
      intro h
      apply hi
      have ho : IsOpen (costaRegularTorusDomain ∩ interior (costaPhysicalHoleDomain ε)) :=
        isOpen_costaRegularTorusDomain.inter isOpen_interior
      exact interior_maximal (inter_subset_inter_right _ interior_subset) ho ⟨q.property.1, h⟩
    have hfront : q.val ∈ frontier (costaPhysicalHoleDomain ε) :=
      (mem_frontier_iff_notMem_interior q.property.2).2 hnot
    obtain ⟨z, _, hf, d, hdq, hdv, hd, hdi, hs⟩ := hb ε hε hερ q.val hfront
    exact costaExteriorBoundaryHalfChart hHM ε hε q.val hfront z d hf hdq hdv hd hdi
      (fun x hx => (hs x hx).2) q.property.1

/-- A common radius on which the regular exterior carries the adapted atlas. -/
def costaExteriorAtlasRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  min (costaRegularExterior_charts_radius hHM).choose (costaArticleScaleRadius hHM)

lemma costaExteriorAtlasRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaExteriorAtlasRadius hHM :=
  lt_min (costaRegularExterior_charts_radius hHM).choose_spec.1 (costaArticleScaleRadius_pos hHM)

lemma costaExteriorAtlasRadius_le (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaExteriorAtlasRadius hHM ≤ costaArticleScaleRadius hHM := min_le_right _ _

def costaExteriorAtlasChart (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaExteriorAtlasRadius hHM)
    (q : costaRegularExteriorSet ε) : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ) :=
  ((costaRegularExterior_charts_radius hHM).choose_spec.2 ε hε
    (hερ.trans_le (min_le_left _ _)) q).choose

lemma costaExteriorAtlasChart_spec (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaExteriorAtlasRadius hHM)
    (q : costaRegularExteriorSet ε) :
    let d := costaExteriorAtlasChart hHM ε hε hερ q
    q.val ∈ d.source ∧
      (∀ x ∈ d.source, x ∈ costaRegularExteriorSet ε ↔ 0 ≤ (d x).1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target :=
  ((costaRegularExterior_charts_radius hHM).choose_spec.2 ε hε
    (hερ.trans_le (min_le_left _ _)) q).choose_spec

@[instance_reducible]
def costaExteriorChartedSpace (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaExteriorAtlasRadius hHM) :
    ChartedSpace (EuclideanHalfSpace 2) (costaRegularExteriorSet ε) :=
  costaHalfChartedSpace _ (costaExteriorAtlasChart hHM ε hε hερ)
    (fun q => (costaExteriorAtlasChart_spec hHM ε hε hερ q).2.1)
    (fun q => (costaExteriorAtlasChart_spec hHM ε hε hερ q).1)

lemma costaExteriorChartedSpace_isManifold (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaExteriorAtlasRadius hHM) :
    letI := costaExteriorChartedSpace hHM ε hε hερ
    IsManifold (𝓡∂ 2) ∞ (costaRegularExteriorSet ε) :=
  costaHalfChartedSpace_isManifold _ (costaExteriorAtlasChart hHM ε hε hερ)
    (fun q => (costaExteriorAtlasChart_spec hHM ε hε hερ q).2.1)
    (fun q => (costaExteriorAtlasChart_spec hHM ε hε hερ q).1)
    (fun q => (costaExteriorAtlasChart_spec hHM ε hε hερ q).2.2.1)
    (fun q => (costaExteriorAtlasChart_spec hHM ε hε hερ q).2.2.2)

end SteklovLean.Costa
