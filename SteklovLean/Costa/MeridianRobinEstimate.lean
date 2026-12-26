module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.BoundaryGradientCorrection
public import SteklovLean.Costa.RobinConormalReplacement

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 2000000

lemma size_sub {X : Type} [MetricSpace X] [CompactSpace X]
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0) (f g : C(X,ℝ))
    (hf : MemHolder α f) (hg : MemHolder α g) :
    MemHolder α (f-g) ∧ costaScaledHolderSize s α (f-g) ≤
      costaScaledHolderSize s α f + costaScaledHolderSize s α g := by
  have he : f-g = f + (-1:ℝ) • g := by simp [sub_eq_add_neg]
  rw [he]
  have hn : MemHolder α ((-1:ℝ) • g) := hg.smul
  refine ⟨hf.add hn,(costaScaledHolderSize_add s hs α f _ hf hn).trans_eq ?_⟩
  rw [costaScaledHolderSize_const_smul s α g hg]
  simp

/-- Regularity and size of a trace, using the physical flat arclength. -/
def costaRobinTraceBound (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ)
    (hs : 0 < s) (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
    (f : C(CostaPhysicalHoleBoundary s,ℝ)) (A : ℝ) : Prop :=
  let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  ∃ J : C(CostaPhysicalHoleBoundary s,ℝ),
    (∀ p, J p = costaBoundaryArclengthDerivative H s hs hn f p) ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f ∧ MemHolder α f ∧ MemHolder α J ∧
    costaScaledHolderSize s α f + s * costaScaledHolderSize s α J ≤ A

theorem costaRobinTraceBound_sub {H : HoffmanMeeks1985CostaEmbeddedness} {s : ℝ}
    {hs : 0 < s} {hn : s < costaBoundaryNormalRadius H} {α : ℝ≥0}
    {f g : C(CostaPhysicalHoleBoundary s,ℝ)} {A B : ℝ}
    (hf : costaRobinTraceBound H s hs hn α f A)
    (hg : costaRobinTraceBound H s hs hn α g B) :
    costaRobinTraceBound H s hs hn α (f-g) (A+B) := by
  let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨F,hF,df,mf,mF,bf⟩ := hf
  obtain ⟨G,hG,dg,mg,mG,bg⟩ := hg
  obtain ⟨m,h⟩ := size_sub s hs α f g mf mg
  obtain ⟨M,h'⟩ := size_sub s hs α F G mF mG
  refine ⟨F-G,?_,df.sub dg,m,M,?_⟩
  · intro p
    rw [ContinuousMap.sub_apply,hF,hG]
    exact (congrArg (fun L => L (costaBoundaryCanonicalTangent H s hs hn p))
      (mvfderiv_sub ((df p).mdifferentiableAt (by simp))
        ((dg p).mdifferentiableAt (by simp)))).symm
  · refine (add_le_add h (mul_le_mul_of_nonneg_left h' hs.le)).trans ?_
    rw [mul_add,add_add_add_comm]
    exact add_le_add bf bg


end SteklovLean.Costa
