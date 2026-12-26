module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

def costaHeightVerticalBump : ContDiffBump (-1/128 : ℝ) :=
  ⟨1/512,1/256,by norm_num,by norm_num⟩

def costaHeightCutoff (z : CostaGTPlane) : ℝ := costaHeightVerticalBump z.2

theorem costaHeightCutoff_smooth : ContDiff ℝ ∞ costaHeightCutoff :=
  costaHeightVerticalBump.contDiff.comp contDiff_snd

theorem costaHeightCutoff_center (w : CostaGTPlane → ℝ) :
    (fun z => costaHeightCutoff z * w z) =ᶠ[𝓝 ((0,-1/128) : CostaGTPlane)] w := by
  have h : ContinuousAt Prod.snd ((0,-1/128) : CostaGTPlane) := continuousAt_snd
  filter_upwards [h.eventually costaHeightVerticalBump.eventuallyEq_one] with z hz
  exact (congrArg (fun a => a * w z) (show costaHeightCutoff z = 1 from hz)).trans (one_mul _)

theorem costaHeightCutoff_boundary (w : CostaGTPlane → ℝ) (t : ℝ) :
    let v := fun z => costaHeightCutoff z * w z
    v (t,0) = 0 ∧ fderiv ℝ v (t,0) = 0 := by
  intro v
  have h : ContinuousAt (fun z : CostaGTPlane => dist z.2 (-1/128)) (t,0) :=
    continuousAt_snd.dist continuousAt_const
  have he : v =ᶠ[𝓝 (t,0)] fun _ => 0 := by
    filter_upwards [h.eventually (lt_mem_nhds
      (show costaHeightVerticalBump.rOut < dist (0:ℝ) (-1/128) by
        change 1/256 < _
        norm_num [Real.dist_eq]))] with z hz
    exact (congrArg (fun a => a * w z) (costaHeightVerticalBump.zero_of_le_dist
      (x := z.2) (le_of_lt hz))).trans (zero_mul _)
  exact ⟨he.eq_of_nhds,he.fderiv_eq.trans (by simp)⟩

local notation "Plane" => CostaGTPlane
local notation "Grad" => (CostaGTPlane →L[ℝ] ℝ)

def costaHeightCutoffSource (z : Plane) (q : ℝ × ℝ × ℝ) (F u : ℝ) (g : Grad) : ℝ :=
  let χ := costaHeightCutoff
  let R := fun x y => fderiv ℝ (fderiv ℝ χ) z x y * u +
    fderiv ℝ χ z y * g x + fderiv ℝ χ z x * g y
  χ z * F + q.1 * R (1,0) (1,0) + q.2.1 * (R (1,0) (0,1) + R (0,1) (1,0)) +
    q.2.2 * R (0,1) (0,1)

theorem costaHeightCutoffSource_smooth :
    ContDiff ℝ ∞ (fun p : Plane × (ℝ × ℝ × ℝ) × ℝ × ℝ × Grad =>
      costaHeightCutoffSource p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hc := costaHeightCutoff_smooth
  have hd := hc.fderiv_right (m := ∞) (by simp)
  have hh := hd.fderiv_right (m := ∞) (by simp)
  dsimp only [costaHeightCutoffSource]
  fun_prop

theorem costaHeightCutoff_operator (q : Plane → ℝ × ℝ × ℝ) (w : Plane → ℝ)
    (z : Plane) (hw : ContDiffAt ℝ 2 w z) (F : ℝ)
    (he : costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
      (fun y => (q y).2.2) 0 0 0 w z = F) :
    costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
      (fun y => (q y).2.2) 0 0 0 (fun y => costaHeightCutoff y * w y) z =
      costaHeightCutoffSource z (q z) F (w z) (fderiv ℝ w z) := by
  have hc : ContDiffAt ℝ 2 costaHeightCutoff z :=
    costaHeightCutoff_smooth.contDiffAt.of_le (by simp)
  have hd (f : Plane → ℝ) (hf : ContDiffAt ℝ 2 f z) (x y : Plane) :
      fderiv ℝ (fun p => fderiv ℝ f p y) z x = fderiv ℝ (fderiv ℝ f) z x y := by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero) (differentiableAt_const y)]
    simp
  have hm (x y : Plane) := fderiv_fderiv_mul_apply_of_contDiffAt costaHeightCutoff w z y x hc hw
  simp only [hd _ (hc.mul hw),hd _ hc,hd _ hw] at hm
  rw [← he]
  simp only [costaHeightCutoffSource,costaGTFlatOperator,iteratedFDeriv_two_apply,
    hm,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply,zero_mul,add_zero]
  ring

abbrev CostaHeightCutoffInput := Plane × (ℝ × ℝ × ℝ) × ℝ × ℝ × Grad

def costaHeightCutoffEval (p : CostaHeightCutoffInput) :=
  costaHeightCutoffSource p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem costaHeightCutoff_uniform (M L α : ℝ≥0) :
    ∃ B C : ℝ≥0, ∀ J : Plane → CostaHeightCutoffInput,
      (∀ z ∈ costaGTOuterHalfSquare, ‖J z‖ ≤ (M : ℝ)) →
      HolderOnWith L α J costaGTOuterHalfSquare →
      (∀ z ∈ costaGTOuterHalfSquare, ‖costaHeightCutoffEval (J z)‖ ≤ (B : ℝ)) ∧
      HolderOnWith C α (costaHeightCutoffEval ∘ J) costaGTOuterHalfSquare := by
  let S := closedBall (0 : CostaHeightCutoffInput) (M : ℝ)
  have hc : ContDiffOn ℝ ∞ costaHeightCutoffEval S :=
    costaHeightCutoffSource_smooth.contDiffOn
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨K*M + ‖costaHeightCutoffEval 0‖₊,K*L,?_⟩
  intro J hm hl
  have hs : Set.MapsTo J costaGTOuterHalfSquare S := fun z hz =>
    mem_closedBall.mpr (by rw [dist_zero_right]; exact hm z hz)
  constructor
  · intro z hz
    have h := hK.dist_le_mul _ (hs hz) 0 (mem_closedBall_self M.coe_nonneg)
    rw [dist_zero_right] at h
    push_cast
    have hb := h.trans (mul_le_mul_of_nonneg_left (hm z hz) K.coe_nonneg)
    rw [dist_eq_norm] at hb
    linarith [norm_sub_norm_le (costaHeightCutoffEval (J z)) (costaHeightCutoffEval 0)]
  · intro z hz y hy
    refine (hK (hs hz) (hs hy)).trans ?_
    rw [ENNReal.coe_mul,mul_assoc]
    exact mul_le_mul_right (hl z hz y hy) _

theorem costaHeightCutoff_uniform_operator (M L α : ℝ≥0) :
    ∃ B C : ℝ≥0, ∀ (q : Plane → ℝ × ℝ × ℝ) (w F : Plane → ℝ),
      let J := fun z => (z,q z,F z,w z,fderiv ℝ w z)
      let P := costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
        (fun y => (q y).2.2) 0 0 0
      (∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ 2 w z ∧ P w z = F z) →
      (∀ z ∈ costaGTOuterHalfSquare, ‖J z‖ ≤ (M : ℝ)) →
      HolderOnWith L α J costaGTOuterHalfSquare →
      let v := fun z => costaHeightCutoff z * w z
      (∀ z ∈ costaGTOuterHalfSquare, ‖P v z‖ ≤ (B : ℝ)) ∧
      HolderOnWith C α (P v) costaGTOuterHalfSquare ∧
      ∀ t : ℝ, fderiv ℝ v (t,0) (0,1) + v (t,0) = 0 := by
  obtain ⟨B,C,he⟩ := costaHeightCutoff_uniform M L α
  refine ⟨B,C,?_⟩
  intro q w F J P hw hm hl v
  obtain ⟨hb,hc⟩ := he J hm hl
  have hp (z) (hz : z ∈ costaGTOuterHalfSquare) :
      P v z = (costaHeightCutoffEval ∘ J) z :=
    costaHeightCutoff_operator q w z (hw z hz).1 _ (hw z hz).2
  refine ⟨fun z hz => by rw [hp z hz]; exact hb z hz,?_,?_⟩
  · intro z hz y hy
    rw [hp z hz,hp y hy]
    exact hc z hz y hy
  intro t
  obtain ⟨h0,h1⟩ := costaHeightCutoff_boundary w t
  change v (t,0) = 0 at h0
  change fderiv ℝ v (t,0) = 0 at h1
  rw [h0,h1]
  simp

end SteklovLean.Costa
