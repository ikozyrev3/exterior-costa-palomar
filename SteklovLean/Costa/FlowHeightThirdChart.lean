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

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local instance localInstance_5529b510_1 : NormedAddCommGroup (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_5529b510_2 : NormedSpace ℝ (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_5529b510_3 : NormedAddCommGroup (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_5529b510_4 : NormedSpace ℝ (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

def costaPlaneThirdCurry :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 3 => CostaGTPlane) ℝ) ≃ₗᵢ[ℝ]
      (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 2 CostaGTPlane ℝ).trans
    ((continuousMultilinearCurryRightEquiv' ℝ 1 CostaGTPlane (CostaGTPlane →L[ℝ] ℝ)).trans
      (continuousMultilinearCurryFin1 ℝ CostaGTPlane
        (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ)))

theorem costaPlaneThirdCurry_iterated (u : CostaGTPlane → ℝ) (z : CostaGTPlane) :
    costaPlaneThirdCurry (iteratedFDeriv ℝ 3 u z) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro b
  simp [costaPlaneThirdCurry,continuousMultilinearCurryFin1_apply,
    continuousMultilinearCurryRightEquiv_apply',iteratedFDeriv_succ_apply_right, Fin.init]

theorem costaPlaneThirdIterated_holder (u : CostaGTPlane → ℝ) (S : Set CostaGTPlane)
    (α C : ℝ≥0)
    (h : HolderOnWith C α (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) S) :
    HolderOnWith C α (iteratedFDeriv ℝ 3 u) S := by
  intro x hx y hy
  have hh := h x hx y hy
  have he : edist (iteratedFDeriv ℝ 3 u x) (iteratedFDeriv ℝ 3 u y) =
      edist (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y) := by
    rw [← costaPlaneThirdCurry_iterated,← costaPlaneThirdCurry_iterated]
    exact costaPlaneThirdCurry.isometry.edist_eq _ _ |>.symm
  rw [he]
  exact hh

theorem costaIteratedFDeriv_affine_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (a : F) (u : F → ℝ) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun y => u (a+e y)) x =
      (iteratedFDeriv ℝ n u (a+e x)).compContinuousLinearMap (fun _ => e.toContinuousLinearMap) := by
  let g := fun y => u (a+y)
  have he := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (e x)) n
  rw [Set.preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at he
  change iteratedFDeriv ℝ n (g ∘ e) x = _
  rw [he]
  have hg : iteratedFDeriv ℝ n g (e x) = iteratedFDeriv ℝ n u (a+e x) := by
    dsimp [g]
    rw [iteratedFDeriv_comp_add_left]
  rw [hg]

theorem costaIteratedFDeriv_affine_holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (a : F) (u : F → ℝ) (n : ℕ) (α C : ℝ≥0) (S : Set F)
    (h : HolderOnWith C α (iteratedFDeriv ℝ n u) S) :
    ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ n (fun y => u (a+e y)))
      ((fun y => a+e y) ⁻¹' S) := by
  let φ := fun y : E => a+e y
  let T := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin n => e.toContinuousLinearMap)
  have hφ : LipschitzWith ‖e.toContinuousLinearMap‖₊ φ := by
    intro x y
    simpa [φ,edist_add_left] using e.toContinuousLinearMap.lipschitzWith x y
  have hh := h.comp hφ.lipschitzOnWith.holderOnWith (show MapsTo φ (φ ⁻¹' S) S from fun _ hz => hz)
  have ht := T.lipschitzWith.holderWith.comp_holderOnWith hh
  refine ⟨‖T‖₊ * (C * ‖e.toContinuousLinearMap‖₊ ^ (α:ℝ)),?_⟩
  have heq : (T ∘ iteratedFDeriv ℝ n u ∘ φ) =
      iteratedFDeriv ℝ n (fun y => u (a+e y)) := by
    funext x
    exact (costaIteratedFDeriv_affine_equiv e a u n x).symm
  rw [heq] at ht
  simpa using ht


end SteklovLean.Costa
