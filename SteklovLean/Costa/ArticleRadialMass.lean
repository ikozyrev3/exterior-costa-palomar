module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.ArticleMassFactorization
public import SteklovLean.Costa.PhysicalHolePolarAreaDomain
public import SteklovLean.Costa.PhysicalHolePolarInteriorAnnulus
public import SteklovLean.Costa.PolarBoundaryFlux
public import SteklovLean.LpMeasureRestriction

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option maxHeartbeats 2000000

lemma radial_algebra (R t x y z : ℝ) (ht : 0 ≤ t) (hr : t ≤ R) (hR : R ≤ 1)
    (hy : y^2 ≤ z^2) :
    ((1*t + (t-R)*1)*x^2 + (t-R)*t*(2*x*y)) ≤ 2*(t*(z^2+x^2)) := by
  have h : -2*x*y ≤ z^2+x^2 := by nlinarith [sq_nonneg (x+y)]
  have h' : (R-t)*(-2*x*y) ≤ z^2+x^2 :=
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  nlinarith only [mul_le_mul_of_nonneg_left h' ht,
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg x),mul_nonneg ht (sq_nonneg z)]

/-- The estimate uses only the part of the ray outside the evaluation point. -/
theorem costa_radial_mass_pointwise {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1)
    (u d z : ℝ → ℝ) (hu : ∀ t ∈ Icc r R, HasDerivAt u (d t) t)
    (hd : ContinuousOn d (Icc r R)) (hz : ContinuousOn z (Icc r R))
    (hb : ∀ t ∈ Icc r R, d t ^ 2 ≤ z t ^ 2) :
    (R-r)*r*u r^2 ≤ 2 * ∫ t in Icc r R, t * (z t^2 + u t^2) := by
  let F := fun t => (t-R)*t*u t^2
  let G := fun t => (1*t + (t-R)*1)*u t^2 + (t-R)*t*(2*u t*d t)
  have hc : ContinuousOn u (Icc r R) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hG (t) (ht : t ∈ uIcc r R) : HasDerivAt F (G t) t := by
    rw [uIcc_of_le hrR] at ht
    simpa [F,G,Pi.pow_def] using
      (((hasDerivAt_id' t).sub_const R).fun_mul (hasDerivAt_id' t)).fun_mul ((hu t ht).pow 2)
  have hi : IntervalIntegrable G volume r R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hrR
    unfold G
    fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hrR,
    ← intervalIntegral.integral_const_mul]
  have he : (R-r)*r*u r^2 = ∫ t in r..R, G t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi]
    unfold F
    ring
  rw [he]
  apply intervalIntegral.integral_mono_on hrR hi
  · apply ContinuousOn.intervalIntegrable_of_Icc hrR
    fun_prop
  · intro t ht
    exact radial_algebra R t _ _ _ (hr.le.trans ht.1) ht.2 hR (hb t ht)

open Classical in
def costaRadialDatum (s : ℝ) (f : CostaPhysicalHoleCarrier s → ℝ) (θ r : ℝ) : ℝ :=
  if h : costaTorusProjection (Complex.polarCoord.symm (r, θ) + omega) ∈ costaPhysicalHoleDomain s
  then f ⟨_, h⟩ else 0

lemma radial_read {s θ t : ℝ} (f : CostaPhysicalHoleCarrier s → ℝ)
    (h : omega + t • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift s) :
    costaRadialDatum s f θ t = f (costaPhysicalHoleInteriorReading s ⟨_,h⟩) := by
  unfold costaRadialDatum
  have he : Complex.polarCoord.symm (t,θ) + omega = omega + t • costaPolarUnitDirection θ := by
    rw [costaPolarCoord_symm_eq_smul,add_comm]
  split
  · apply congrArg f
    exact Subtype.ext (congrArg costaTorusProjection he)
  · rename_i hn
    exact (hn (he.symm ▸ (show costaTorusProjection (omega + t • costaPolarUnitDirection θ) ∈ costaPhysicalHoleDomain s from interior_subset h))).elim

theorem costaArticle_radial_mass_pointwise
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α)
    (θ r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1)
    (hint : ∀ t ∈ Icc r R, omega + t • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift s) :
    (R-r)*r*(costaRadialDatum s (costaPhysicalHoleWeightedSourceValue H s hs α u) θ r)^2 ≤
      2 * ∫ t in Icc r R, t * costaRadialDatum s (costaArticlePhysicalHoleH1Density H s hs α u) θ t := by
  let y := costaPolarUnitDirection θ
  let p := fun t : ℝ => omega + t • y
  let S := costaPhysicalHoleInteriorLift s
  let π := costaPhysicalHoleInteriorReading s
  let f := costaPhysicalHoleWeightedSourceValue H s hs α u
  let U := fun t => openLiftReading S π f (p t)
  let A := fun t => openLiftReading S π u.val.2.1 (p t)
  have hπ : Continuous π := (isCoveringMap_costaTorusProjection.continuous.comp
    continuous_subtype_val).subtype_mk _
  have hc : ContinuousOn A (Icc r R) :=
    (openLiftReading_continuousOn S π hπ _).comp (by unfold p; fun_prop) hint
  have hu (t) (ht : t ∈ Icc r R) : HasDerivAt U (A t y) t := by
    have hp : HasDerivAt p y t := by
      simpa [p] using ((hasDerivAt_id' t).smul_const y).const_add omega
    have he : A t = u.val.2.1 (π ⟨p t,hint t ht⟩) :=
      openLiftReading_mem S π _ ⟨_,hint t ht⟩
    rw [he]
    exact (costaPhysicalHoleWeightedSource_value_hasFDerivAt H s hs α u
      ⟨_,hint t ht⟩).comp_hasDerivAt t hp
  have hb (t) (_ : t ∈ Icc r R) : (A t y)^2 ≤ ‖A t‖^2 := by
    have h := (A t).le_opNorm y
    rw [show ‖y‖ = 1 from costaPolarUnitDirection_norm θ,mul_one,Real.norm_eq_abs] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have h := costa_radial_mass_pointwise hr hrR hR U (fun t => A t y) (fun t => ‖A t‖)
    hu (hc.clm_apply continuousOn_const) hc.norm hb
  have hv (t) (ht : t ∈ Icc r R) : costaRadialDatum s f θ t = U t :=
    (radial_read f (hint t ht)).trans (openLiftReading_mem S π f ⟨_,hint t ht⟩).symm
  rw [hv r (left_mem_Icc.mpr hrR)]
  refine h.trans_eq (congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Icc ?_))
  intro t ht
  dsimp only
  rw [radial_read _ (hint t ht)]
  have he : A t = u.val.2.1 (π ⟨p t,hint t ht⟩) := openLiftReading_mem S π _ ⟨_,hint t ht⟩
  have he' : U t = f (π ⟨p t,hint t ht⟩) := openLiftReading_mem S π _ ⟨_,hint t ht⟩
  rw [he,he']
  rfl

open Metric in
lemma radial_dist_lower (θ r : ℝ) (hr : 0 ≤ r) (hc : r ≤ costaSquarePolarRadius θ) :
    min r (1/4) ≤ dist (costaTorusProjection (Complex.polarCoord.symm (r,θ) + omega))
      (costaTorusProjection omega) := by
  have hm := costaSquarePolarMax_ge_half θ
  have hcos := le_max_left |Real.cos θ| |Real.sin θ|
  have hsin := le_max_right |Real.cos θ| |Real.sin θ|
  change _ ≤ costaSquarePolarMax θ at hcos hsin
  have hm' : 2/3 ≤ costaSquarePolarMax θ := by
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_abs (Real.sin θ),sq_abs (Real.cos θ),
      pow_le_pow_left₀ (abs_nonneg _) hcos 2,pow_le_pow_left₀ (abs_nonneg _) hsin 2]
  have hr' : r ≤ 3/4 := hc.trans (by
    unfold costaSquarePolarRadius
    apply (div_le_iff₀ (by linarith : 0 < 2*costaSquarePolarMax θ)).mpr
    linarith)
  rw [costaPolarCoord_symm_eq_smul]
  let v := r • costaPolarUnitDirection θ
  change _ ≤ dist ((v + omega : ℂ) : CostaParameterTorus) (omega : CostaParameterTorus)
  rw [costaTorus_dist_coe,add_sub_cancel_right]
  have hv : ‖v‖ = r := by
    unfold v
    rw [norm_smul,costaPolarUnitDirection_norm,Real.norm_eq_abs,abs_of_nonneg hr,mul_one]
  apply (isGLB_infDist (x := v) (show (squareLattice : Set ℂ).Nonempty from ⟨0,zero_mem _⟩)).2
  rintro _ ⟨l,hl,rfl⟩
  change _ ≤ dist v l
  by_cases h : l = 0
  · rw [h,dist_zero_right,hv]
    exact min_le_left _ _
  have hn : (⟨l,hl⟩ : squareLattice) ≠ 0 := fun he => h (congrArg Subtype.val he)
  have h1 : 1 ≤ ‖l‖ := costaSquareLattice_norm_ge_one ⟨l,hl⟩ hn
  have htri := norm_le_norm_sub_add l v
  rw [norm_sub_rev] at htri
  rw [dist_eq_norm]
  exact (min_le_right _ _).trans (by linarith)

def costaSaddleMassRegion (s b : ℝ) : Set (CostaPhysicalHoleCarrier s) :=
  {q | dist q.val (costaTorusProjection omega) < b}

def polarIntegrand (s : ℝ) (a : ℝ → ℝ) (f : CostaPhysicalHoleCarrier s → ℝ) :=
  (costaPolarRadialGraphRegion a costaSquarePolarRadius (-Real.pi) Real.pi).indicator
    (fun p => p.1 * costaRadialDatum s f p.2 p.1)

lemma polar_nonneg {s : ℝ} {a : ℝ → ℝ} (ha : ∀ θ, 0 < a θ)
    {f : CostaPhysicalHoleCarrier s → ℝ} (hf : ∀ q, 0 ≤ f q) (p : ℝ × ℝ) :
    0 ≤ polarIntegrand s a f p := by
  apply indicator_nonneg
  intro x hx
  apply mul_nonneg ((ha x.2).le.trans hx.2.1)
  unfold costaRadialDatum
  split
  · exact hf _
  · exact le_rfl

theorem radial_slice (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α)
    (R b : ℝ) (hR : 0 < R) (hR' : R ≤ 1/4) (hb : 0 < b) (hb' : b ≤ R/4)
    (a : ℝ → ℝ) (ha : ∀ θ, 0 < a θ)
    (hi : ∀ θ t, t ∈ Ioo 0 R → a θ < t →
      omega + t • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift s)
    (θ : ℝ) :
    let D := costaArticlePhysicalHoleH1Density H s hs α u
    let M := (costaSaddleMassRegion s b).indicator
      (fun q => (costaPhysicalHoleWeightedSourceValue H s hs α u q)^2)
    let G := fun r => polarIntegrand s a D (r,θ)
    Integrable G → (∫ r, polarIntegrand s a M (r,θ)) ≤ (8*b/R) * ∫ r, G r := by
  intro D M G hG
  have hn (t) : 0 ≤ G t := polar_nonneg ha (fun q => add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  let C := (8/R) * ∫ r, G r
  have hc : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg hn)
  have he : (8*b/R) * (∫ r, G r) = ∫ r : ℝ, (Icc 0 b).indicator (fun _ => C) r := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le hb.le,
      smul_eq_mul]
    unfold C
    ring
  rw [he]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall (fun r => polar_nonneg ha
      (f := M) (fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) (r,θ))
  · exact (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (a θ)] with r hr
  have hn' : 0 ≤ (Icc 0 b).indicator (fun _ => C) r := indicator_nonneg (fun _ _ => hc) _
  unfold polarIntegrand
  by_cases hp : (r,θ) ∈ costaPolarRadialGraphRegion a costaSquarePolarRadius (-Real.pi) Real.pi
  · rw [indicator_of_mem hp]
    have har : a θ < r := lt_of_le_of_ne hp.2.1 (Ne.symm hr)
    have hr0 := (ha θ).trans har
    by_cases hrb : r ≤ b
    · rw [indicator_of_mem (show r ∈ Icc 0 b from ⟨hr0.le,hrb⟩)]
      have hi' (t) (ht : t ∈ Icc r (R/2)) := hi θ t
        ⟨hr0.trans_le ht.1,by linarith [ht.2]⟩ (har.trans_le ht.1)
      have h := costaArticle_radial_mass_pointwise H s hs α u θ r (R/2) hr0
        (by linarith) (by linarith) hi'
      have heq : (∫ t in Icc r (R/2), t * costaRadialDatum s D θ t) =
          ∫ t in Icc r (R/2), G t := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        exact (indicator_of_mem (show (t,θ) ∈ costaPolarRadialGraphRegion a costaSquarePolarRadius
          (-Real.pi) Real.pi from ⟨hp.1,har.le.trans ht.1,by
            change t ≤ costaSquarePolarRadius θ
            linarith [ht.2,costaSquarePolarRadius_lower θ]⟩) (fun p => p.1 * costaRadialDatum s D p.2 p.1)).symm
      rw [heq] at h
      have hle := setIntegral_le_integral hG (Eventually.of_forall hn) (s := Icc r (R/2))
      have hrr := hi' r (left_mem_Icc.mpr (by linarith))
      rw [radial_read _ hrr] at h
      dsimp only
      rw [radial_read M hrr]
      unfold M
      rw [Set.indicator]
      split_ifs
      · unfold C
        rw [div_mul_eq_mul_div,le_div_iff₀ hR]
        nlinarith only [h,hle,mul_nonneg (show 0 ≤ R - 4*r by linarith)
          (mul_nonneg hr0.le (sq_nonneg (costaPhysicalHoleWeightedSourceValue H s hs α u
            (costaPhysicalHoleInteriorReading s ⟨_,hrr⟩))))]
      · simpa using hc
    · dsimp only
      unfold costaRadialDatum
      split
      · rename_i hq
        have hout : (⟨_,hq⟩ : CostaPhysicalHoleCarrier s) ∉ costaSaddleMassRegion s b :=
          not_lt.mpr ((le_min (by linarith) (by linarith)).trans (radial_dist_lower θ r hr0.le hp.2.2))
        unfold M
        rw [indicator_of_notMem hout,mul_zero]
        exact hn'
      · simpa using hn'
  · rw [indicator_of_notMem hp]
    exact hn'

/-- Uniform nonconcentration for the actual moving exterior, in torus distance. -/
theorem costaArticle_saddle_mass_H1 (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α)
        (b : ℝ), 0 < b → b ≤ R/4 →
      (∫ q in costaSaddleMassRegion s b, (costaPhysicalHoleWeightedSourceValue H s hs α u q)^2
        ∂costaPhysicalHoleFlatAreaMeasure s) ≤
      (8*b/R) * costaArticlePhysicalHoleH1Energy H s hs α u := by
  obtain ⟨R,_,d,hR,hR',_,_,hd,_,_,hg⟩ :=
    costaPhysicalHolePolarGreen_frontierToThirdCircleBalance H
  obtain ⟨e,he,hp⟩ := costaPhysicalHoleSaddlePolar_eq_smoothRadialGraph_ae H
  refine ⟨R,min d e,hR,lt_min hd he,?_⟩
  intro s hs h α u b hb hb'
  obtain ⟨hd',he'⟩ := lt_min_iff.mp h
  obtain ⟨a,ha,_,hl,_,_,hi,_⟩ := hg s hs hd' α u u
  obtain ⟨a',_,_,hl',_,hgraph⟩ := hp s hs he'
  have heq : a' = a := costaPhysicalHolePolarRadius_eq_of_actualLevel s a' a
    (fun θ => ⟨(hl' θ).1,(hl' θ).2.2⟩) hl
  subst a'
  have ha' (θ) : 0 < a θ := (hl θ).1.1
  have hcap : Continuous costaSquarePolarRadius := by
    apply continuous_const.div (continuous_const.mul (Real.continuous_cos.abs.max Real.continuous_sin.abs))
    intro θ
    change 2 * costaSquarePolarMax θ ≠ 0
    linarith [costaSquarePolarMax_ge_half θ]
  have hm := costaPolarRadialGraphRegion_measurable a costaSquarePolarRadius
    (-Real.pi) Real.pi ha.continuous hcap
  have harea (f : CostaPhysicalHoleCarrier s → ℝ) :
      (∫ q, f q ∂costaPhysicalHoleFlatAreaMeasure s) =
      ∫ p, polarIntegrand s a f p ∂volume.prod volume := by
    unfold polarIntegrand
    rw [integral_indicator hm]
    exact costaPhysicalHoleFlatAreaMeasure_integral_eq_radialGraph_carrierDatum s f a hgraph
  let D := costaArticlePhysicalHoleH1Density H s hs α u
  let F := fun q => (costaPhysicalHoleWeightedSourceValue H s hs α u q)^2
  let M := (costaSaddleMassRegion s b).indicator F
  have hD : Continuous D := (u.val.2.1.continuous.norm.pow 2).add
    ((costaPhysicalHoleWeightedSourceValue H s hs α u).continuous.pow 2)
  have hInt (f : CostaPhysicalHoleCarrier s → ℝ) (hf : Continuous f) :
      Integrable (polarIntegrand s a f) (volume.prod volume) :=
    costaPhysicalHoleCarrier_continuousDatum_radialGraph_integrable s f hf a ha.continuous
      (fun θ _ => (ha' θ).le)
  have hM : MeasurableSet (costaSaddleMassRegion s b) :=
    measurableSet_lt (continuous_subtype_val.dist continuous_const).measurable measurable_const
  let P := fun p : ℝ × ℝ => costaTorusProjection (Complex.polarCoord.symm p + omega)
  have hP : Measurable P := isCoveringMap_costaTorusProjection.continuous.measurable.comp
    (by simp only [Complex.polarCoord_symm_apply]; fun_prop)
  have hMI : Integrable (polarIntegrand s a M) (volume.prod volume) := by
    let A := {p | dist (P p) (costaTorusProjection omega) < b}
    have hA : MeasurableSet A := measurableSet_lt (hP.dist measurable_const) measurable_const
    have hEq : polarIntegrand s a M = A.indicator (polarIntegrand s a F) := by
      funext p
      unfold polarIntegrand
      rw [indicator_indicator,inter_comm,← indicator_indicator]
      by_cases hreg : p ∈ costaPolarRadialGraphRegion a costaSquarePolarRadius (-Real.pi) Real.pi
      · rw [indicator_of_mem hreg,indicator_of_mem hreg]
        unfold costaRadialDatum
        split
        · rename_i hq
          by_cases hx : p ∈ A
          · rw [indicator_of_mem hx]
            unfold M
            rw [indicator_of_mem (show (⟨_,hq⟩ : CostaPhysicalHoleCarrier s) ∈ costaSaddleMassRegion s b from hx)]
            rw [dite_eq_left hq]
          · rw [indicator_of_notMem hx]
            unfold M
            rw [indicator_of_notMem (show (⟨_,hq⟩ : CostaPhysicalHoleCarrier s) ∉ costaSaddleMassRegion s b from hx),mul_zero]
        · rename_i hq
          by_cases hx : p ∈ A
          · rw [indicator_of_mem hx,dite_eq_right hq]
          · rw [indicator_of_notMem hx,mul_zero]
      · rw [indicator_of_notMem hreg,indicator_of_notMem hreg]
    rw [hEq]
    exact (hInt F ((costaPhysicalHoleWeightedSourceValue H s hs α u).continuous.pow 2)).indicator hA
  have hDI := hInt D hD
  rw [← integral_indicator hM]
  change (∫ q, M q ∂costaPhysicalHoleFlatAreaMeasure s) ≤
    (8*b/R) * ∫ q, D q ∂costaPhysicalHoleFlatAreaMeasure s
  rw [harea,harea,integral_prod_symm _ hMI,integral_prod_symm _ hDI,← integral_const_mul]
  apply integral_mono_ae hMI.integral_prod_right (hDI.integral_prod_right.const_mul _)
  filter_upwards [hDI.prod_left_ae] with θ ht
  exact radial_slice H s hs α u R b hR hR' hb hb' a ha' hi θ ht

lemma continuous_local_mass (s b : ℝ) :
    Continuous (fun v : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure s) =>
      ∫ q in costaSaddleMassRegion s b, (v q)^2 ∂costaPhysicalHoleFlatAreaMeasure s) := by
  let μ := costaPhysicalHoleFlatAreaMeasure s
  let A := costaSaddleMassRegion s b
  let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict A) :=
    LpMeasureRestriction.continuous Measure.restrict_le_self
  have he (v : Lp ℝ 2 μ) : (∫ q in A, (v q)^2 ∂μ) = inner ℝ (P v) (P v) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hp : ⇑(P v) =ᵐ[μ.restrict A] ⇑v :=
      LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) Measure.restrict_le_self v
    filter_upwards [hp] with q hq
    simp [hq,sq]
  exact (P.continuous.inner P.continuous).congr (fun v => (he v).symm)

/-- Uniform volume tightness at the saddle for the completed energy ball. -/
theorem costaArticle_completed_saddle_mass (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0) (b : ℝ), 0 < b → b ≤ R/4 →
      ∀ U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α,
        (∫ q in costaSaddleMassRegion s b,
          (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α U q)^2
            ∂costaPhysicalHoleFlatAreaMeasure s) ≤ (8*b/R)*‖U‖^2 := by
  obtain ⟨R,δ,hR,hδ,h⟩ := costaArticle_saddle_mass_H1 H
  refine ⟨R,δ,hR,hδ,?_⟩
  intro s hs hsmall ha hn α b hb hb' U
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α
  have hd : DenseRange E := UniformSpace.Completion.denseRange_coe
  refine hd.induction_on U ?_ ?_
  · exact isClosed_le ((continuous_local_mass s b).comp
      (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α).continuous)
      (continuous_const.mul (continuous_norm.pow 2))
  intro u
  unfold E
  rw [costaArticlePhysicalHoleCompletedValueL2_apply,LinearIsometry.norm_map]
  let μ := costaPhysicalHoleFlatAreaMeasure s
  let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite s
  let f := costaPhysicalHoleWeightedSourceValue H s hs α u.toSource
  have he : ⇑(costaPhysicalHoleValueL2 s f) =ᵐ[μ] ⇑f :=
    ContinuousMap.coeFn_toLp μ f
  have hu := costaArticlePhysicalHoleShiftedEnergy_controls_h1 H s hs ha α u.toSource
  rw [← costaArticlePhysicalHoleShiftedPairing_self_eq_energy] at hu
  have hu' : costaArticlePhysicalHoleH1Energy H s hs α u.toSource ≤ ‖u‖^2 :=
    hu.trans_eq (real_inner_self_eq_norm_sq u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 8*b/R))
  refine le_trans ?_ (h s hs hsmall α u.toSource b hb hb')
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [he.filter_mono (ae_mono Measure.restrict_le_self)] with q hq
  exact congrArg (· ^ 2) hq


end SteklovLean.Costa
