module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Product estimates for the actual gradient/acceleration correction in the
physical Hessian chain rule. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa

open Set
open scoped NNReal

/-- Composing a Hölder field of scalar-valued continuous linear maps with a
bounded Lipschitz field of input maps preserves the exponent. -/
theorem costa_holderOnWith_clm_compContinuousLinearMap
    {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set X) (α K_A K_B M_A M_B : ℝ≥0)
    (A : X → E →L[ℝ] ℝ)
    (B : X → F →L[ℝ] E)
    (hA : HolderOnWith K_A α A s)
    (hB : LipschitzOnWith K_B B s)
    (hA_bound : ∀ p ∈ s, ‖A p‖ ≤ (M_A : ℝ))
    (hB_bound : ∀ p ∈ s, ‖B p‖ ≤ (M_B : ℝ))
    (hdiam : ∀ p ∈ s, ∀ q ∈ s, edist p q ≤ 1)
    (hα : α ≤ 1) :
    HolderOnWith
      (Real.toNNReal (((K_A : ℝ) * (M_B : ℝ) +
        (M_A : ℝ) * (K_B : ℝ))))
      α (fun p => (A p).comp (B p)) s := by
  let C : ℝ := (K_A : ℝ) * (M_B : ℝ) + (M_A : ℝ) * (K_B : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBα : HolderOnWith K_B α B s := by
    simpa using hB.holderOnWith.of_le hdiam hα
  intro p hp q hq
  let d : ℝ := dist p q
  let r : ℝ := d ^ (α : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; exact dist_nonneg
  have hAd : ‖A p - A q‖ ≤ (K_A : ℝ) * r := by
    have h := hA.dist_le hp hq
    simpa [d, r, dist_eq_norm] using h
  have hBd : ‖B p - B q‖ ≤ (K_B : ℝ) * r := by
    have h := hBα.dist_le hp hq
    simpa [d, r, dist_eq_norm] using h
  have hdecomp : (A p).comp (B p) - (A q).comp (B q) =
      (A p - A q).comp (B p) + (A q).comp (B p - B q) := by
    ext x
    change A p (B p x) - A q (B q x) =
      (A p (B p x) - A q (B p x)) + A q (B p x - B q x)
    rw [map_sub]
    abel
  have hnorm : dist ((A p).comp (B p)) ((A q).comp (B q)) ≤
      C * dist p q ^ (α : ℝ) := by
    rw [dist_eq_norm]
    calc
      ‖(A p).comp (B p) - (A q).comp (B q)‖ =
          ‖(A p - A q).comp (B p) + (A q).comp (B p - B q)‖ := by rw [hdecomp]
      _ ≤ ‖(A p - A q).comp (B p)‖ +
          ‖(A q).comp (B p - B q)‖ := norm_add_le _ _
      _ ≤ ‖A p - A q‖ * ‖B p‖ + ‖A q‖ * ‖B p - B q‖ := by
        exact add_le_add
          (ContinuousLinearMap.opNorm_comp_le (h := A p - A q) (B p))
          (ContinuousLinearMap.opNorm_comp_le (h := A q) (B p - B q))
      _ ≤ (K_A : ℝ) * r * (M_B : ℝ) +
          (M_A : ℝ) * ((K_B : ℝ) * r) := by
        exact add_le_add
          (mul_le_mul hAd (hB_bound p hp) (norm_nonneg _) (by positivity))
          (mul_le_mul (hA_bound q hq) hBd (norm_nonneg _) (by positivity))
      _ = C * dist p q ^ (α : ℝ) := by dsimp [C, r, d]; ring
  change edist ((A p).comp (B p)) ((A q).comp (B q)) ≤
    (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ)
  calc
    _ = ENNReal.ofReal (dist ((A p).comp (B p)) ((A q).comp (B q))) :=
      edist_dist _ _
    _ ≤ ENNReal.ofReal (C * dist p q ^ (α : ℝ)) :=
      ENNReal.ofReal_le_ofReal hnorm
    _ = (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ) := by
      rw [edist_dist]
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_eq_coe_nnreal hC]
      congr 1
      · exact congrArg (fun z : ℝ≥0 => (z : ENNReal))
          (Real.toNNReal_of_nonneg hC).symm
      · exact (ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist p q)
          (NNReal.coe_nonneg α)).symm


/-- Postcomposing a Hölder field of bilinear maps with a Hölder field of
continuous linear maps preserves the exponent. -/
theorem costa_holderOnWith_clm_compContinuousMultilinearMap_fin2
    {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (s : Set X) (α K_L K_A M_L M_A : ℝ≥0)
    (L : X → F →L[ℝ] G)
    (A : X → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F)
    (hL : HolderOnWith K_L α L s)
    (hA : HolderOnWith K_A α A s)
    (hL_bound : ∀ p ∈ s, ‖L p‖ ≤ (M_L : ℝ))
    (hA_bound : ∀ p ∈ s, ‖A p‖ ≤ (M_A : ℝ)) :
    HolderOnWith
      (Real.toNNReal (((K_L : ℝ) * (M_A : ℝ) +
        (M_L : ℝ) * (K_A : ℝ))))
      α (fun p => (L p).compContinuousMultilinearMap (A p)) s := by
  let C : ℝ := (K_L : ℝ) * (M_A : ℝ) + (M_L : ℝ) * (K_A : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro p hp q hq
  let d : ℝ := dist p q
  let r : ℝ := d ^ (α : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; exact dist_nonneg
  have hLd : ‖L p - L q‖ ≤ (K_L : ℝ) * r := by
    have h := hL.dist_le hp hq
    simpa [d, r, dist_eq_norm] using h
  have hAd : ‖A p - A q‖ ≤ (K_A : ℝ) * r := by
    have h := hA.dist_le hp hq
    simpa [d, r, dist_eq_norm] using h
  have hdecomp : (L p).compContinuousMultilinearMap (A p) -
      (L q).compContinuousMultilinearMap (A q) =
      (L p - L q).compContinuousMultilinearMap (A p) +
        (L q).compContinuousMultilinearMap (A p - A q) := by
    ext m
    change L p (A p m) - L q (A q m) =
      (L p (A p m) - L q (A p m)) + L q (A p m - A q m)
    rw [map_sub]
    abel
  have hnorm : dist ((L p).compContinuousMultilinearMap (A p))
      ((L q).compContinuousMultilinearMap (A q)) ≤
      C * dist p q ^ (α : ℝ) := by
    rw [dist_eq_norm]
    calc
      ‖(L p).compContinuousMultilinearMap (A p) -
          (L q).compContinuousMultilinearMap (A q)‖ =
          ‖(L p - L q).compContinuousMultilinearMap (A p) +
            (L q).compContinuousMultilinearMap (A p - A q)‖ := by rw [hdecomp]
      _ ≤ ‖(L p - L q).compContinuousMultilinearMap (A p)‖ +
          ‖(L q).compContinuousMultilinearMap (A p - A q)‖ := norm_add_le _ _
      _ ≤ ‖L p - L q‖ * ‖A p‖ + ‖L q‖ * ‖A p - A q‖ := by
        exact add_le_add
          (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _)
          (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _)
      _ ≤ (K_L : ℝ) * r * (M_A : ℝ) +
          (M_L : ℝ) * ((K_A : ℝ) * r) := by
        exact add_le_add
          (mul_le_mul hLd (hA_bound p hp) (norm_nonneg _) (by positivity))
          (mul_le_mul (hL_bound q hq) hAd (norm_nonneg _) (by positivity))
      _ = C * dist p q ^ (α : ℝ) := by dsimp [C, r, d]; ring
  change edist ((L p).compContinuousMultilinearMap (A p))
      ((L q).compContinuousMultilinearMap (A q)) ≤
    (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ)
  calc
    _ = ENNReal.ofReal (dist ((L p).compContinuousMultilinearMap (A p))
        ((L q).compContinuousMultilinearMap (A q))) := edist_dist _ _
    _ ≤ ENNReal.ofReal (C * dist p q ^ (α : ℝ)) :=
      ENNReal.ofReal_le_ofReal hnorm
    _ = (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ) := by
      rw [edist_dist]
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_eq_coe_nnreal hC]
      congr 1
      · exact congrArg (fun z : ℝ≥0 => (z : ENNReal))
          (Real.toNNReal_of_nonneg hC).symm
      · exact (ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist p q)
          (NNReal.coe_nonneg α)).symm

/-- A fixed scalar multiple of the difference of two Hölder fields is Hölder,
with the sum of the two moduli scaled by the absolute value of the scalar. -/
theorem costa_holderOnWith_smul_sub
    {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set X) (α K_f K_g : ℝ≥0) (a : ℝ)
    (f g : X → E)
    (hf : HolderOnWith K_f α f s)
    (hg : HolderOnWith K_g α g s) :
    HolderOnWith
      (Real.toNNReal (‖a‖ * ((K_f : ℝ) + (K_g : ℝ))))
      α (fun x => a • (f x - g x)) s := by
  let C : ℝ := ‖a‖ * ((K_f : ℝ) + (K_g : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro p hp q hq
  have hfd := hf.dist_le hp hq
  have hgd := hg.dist_le hp hq
  rw [dist_eq_norm] at hfd hgd
  have hdist : dist (a • (f p - g p)) (a • (f q - g q)) ≤
      C * dist p q ^ (α : ℝ) := by
    rw [dist_eq_norm]
    have hdiff : (f p - g p) - (f q - g q) =
        (f p - f q) - (g p - g q) := by abel
    calc
      ‖a • (f p - g p) - a • (f q - g q)‖ =
          ‖a • ((f p - g p) - (f q - g q))‖ := by rw [← smul_sub]
      _ = ‖a‖ * ‖(f p - g p) - (f q - g q)‖ := by rw [norm_smul]
      _ = ‖a‖ * ‖(f p - f q) - (g p - g q)‖ := by rw [hdiff]
      _ ≤ ‖a‖ * (‖f p - f q‖ + ‖g p - g q‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖a‖ * ((K_f : ℝ) * dist p q ^ (α : ℝ) +
          (K_g : ℝ) * dist p q ^ (α : ℝ)) := by gcongr
      _ = C * dist p q ^ (α : ℝ) := by dsimp [C]; ring
  change edist (a • (f p - g p)) (a • (f q - g q)) ≤
    (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ)
  calc
    _ = ENNReal.ofReal (dist (a • (f p - g p)) (a • (f q - g q))) := edist_dist _ _
    _ ≤ ENNReal.ofReal (C * dist p q ^ (α : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdist
    _ = (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ) := by
      rw [edist_dist]
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_eq_coe_nnreal hC]
      congr 1
      · exact congrArg (fun z : ℝ≥0 => (z : ENNReal))
          (Real.toNNReal_of_nonneg hC).symm
      · exact (ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist p q)
          (NNReal.coe_nonneg α)).symm

end SteklovLean.Costa
