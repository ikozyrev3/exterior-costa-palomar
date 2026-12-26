module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Covering.Quotient
public import SteklovLean.Costa.GlobalParametrization

@[expose] public section

/-! Exact symmetries of the actual global Weierstrass primitive and its saddle value. -/
noncomputable section
namespace SteklovLean.Costa
open Complex
open scoped ComplexConjugate

lemma wpPrimitive_conj (z : ℂ) : wpPrimitive (conj z) = conj (wpPrimitive z) := by
  unfold wpPrimitive
  rw [Complex.conj_tsum, ← latticeConj.tsum_eq]
  simp [wpPrimitiveSummand, latticeConj]

lemma wpPrimitive_neg (z : ℂ) : wpPrimitive (-z) = -wpPrimitive z := by
  unfold wpPrimitive
  rw [← (Equiv.neg squareLattice).tsum_eq, ← tsum_neg]
  apply tsum_congr
  intro l
  change wpPrimitiveSummand (-l) (-z) = -wpPrimitiveSummand l z
  unfold wpPrimitiveSummand
  simp only [Submodule.coe_neg]
  rw [show -z - -(l : ℂ) = -(z - l) by ring]
  simp only [div_neg, neg_sq, neg_div, neg_neg]
  ring

lemma wpPrimitive_I_mul (z : ℂ) : wpPrimitive (I * z) = -I * wpPrimitive z := by
  unfold wpPrimitive
  rw [← latticeQuarterTurn.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro l
  change wpPrimitiveSummand ⟨I * (l : ℂ), _⟩ (I * z) = -I * wpPrimitiveSummand l z
  unfold wpPrimitiveSummand
  rw [← mul_sub, mul_pow, I_sq]
  simp [div_eq_mul_inv]
  ring_nf

lemma wpPrimitive_omega : wpPrimitive omega = -(Real.pi : ℂ) / 2 + (Real.pi : ℂ) / 2 * I := by
  have hn : -omega ∉ squareLattice := by
    intro h
    exact omega_not_mem_squareLattice (by simpa using squareLattice.neg_mem h)
  let l : squareLattice := ⟨1 + I, squareLattice.add_mem squarePeriods.ω₁_mem_lattice squarePeriods.ω₂_mem_lattice⟩
  have h := wpPrimitive_add_period hn l
  have he : -omega + (l : ℂ) = omega := by dsimp [l, omega]; ring
  rw [he, wpPrimitive_neg, wpQuasiPeriod_value] at h
  simp only [l, map_add, map_one, conj_I] at h
  linear_combination h / 2

lemma costaHorizontalCorrection_omega : costaHorizontalCorrection omega = 0 := by
  simp [costaHorizontalCorrection, wpPrime_omega]

lemma costaFirstPrimitive_omega_re : (costaFirstPrimitive omega).re = 0 := by
  rw [costaFirstPrimitive, wpPrimitive_omega, costaHorizontalCorrection_omega]
  simp [omega,
    Complex.mul_re]
  ring

lemma costaSecondPrimitive_omega_re : (costaSecondPrimitive omega).re = 0 := by
  rw [costaSecondPrimitive, wpPrimitive_omega, costaHorizontalCorrection_omega]
  simp [omega,
    Complex.mul_re, Complex.mul_im]
  ring

lemma costaGlobalParametrization_unshifted (z : ℂ) :
    costaGlobalParametrization z =
      ![(costaFirstPrimitive z).re, (costaSecondPrimitive z).re, costaVerticalLogPotential z] := by
  simp only [costaGlobalParametrization, Complex.sub_re,
    costaFirstPrimitive_omega_re, costaSecondPrimitive_omega_re, sub_zero]

lemma costaHorizontalCorrection_conj (z : ℂ) :
    costaHorizontalCorrection (conj z) = conj (costaHorizontalCorrection z) := by
  simp [costaHorizontalCorrection, wp_conj, wpPrime_conj, e₁_conj]

lemma costaHorizontalCorrection_neg (z : ℂ) :
    costaHorizontalCorrection (-z) = -costaHorizontalCorrection z := by
  simp [costaHorizontalCorrection, wp_neg, wpPrime_neg, neg_div]

lemma costaHorizontalCorrection_I_mul (z : ℂ) :
    costaHorizontalCorrection (I * z) = I * costaHorizontalCorrection z := by
  simp [costaHorizontalCorrection, wp_I_mul, wpPrime_I_mul, mul_div_assoc]

lemma costaVerticalLogPotential_conj (z : ℂ) :
    costaVerticalLogPotential (conj z) = costaVerticalLogPotential z := by
  have hQ : costaVerticalQuotient (conj z) = conj (costaVerticalQuotient z) := by
    simp [costaVerticalQuotient, wp_conj, e₁_conj]
  simp [costaVerticalLogPotential, hQ]

lemma costaVerticalLogPotential_neg (z : ℂ) :
    costaVerticalLogPotential (-z) = costaVerticalLogPotential z := by
  simp [costaVerticalLogPotential, costaVerticalQuotient, wp_neg]

lemma costaVerticalLogPotential_I_mul (z : ℂ) :
    costaVerticalLogPotential (I * z) = -costaVerticalLogPotential z := by
  have hQ : costaVerticalQuotient (I * z) = (costaVerticalQuotient z)⁻¹ := by
    unfold costaVerticalQuotient
    rw [wp_I_mul, inv_div]
    rw [show -wp z - e₁ = -(wp z + e₁) by ring,
      show -wp z + e₁ = -(wp z - e₁) by ring]
    exact neg_div_neg_eq _ _
  simp [costaVerticalLogPotential, hQ, Real.log_inv]

lemma costaGlobalParametrization_conj (z : ℂ) :
    costaGlobalParametrization (conj z) =
      ![costaGlobalParametrization z 0, -costaGlobalParametrization z 1, costaGlobalParametrization z 2] := by
  ext j
  fin_cases j <;>
    simp [costaGlobalParametrization_unshifted, costaFirstPrimitive, costaSecondPrimitive,
      wpPrimitive_conj, costaHorizontalCorrection_conj, costaVerticalLogPotential_conj,
      Complex.mul_re, Complex.mul_im]
  ring

lemma costaGlobalParametrization_neg (z : ℂ) :
    costaGlobalParametrization (-z) =
      ![-costaGlobalParametrization z 0, -costaGlobalParametrization z 1, costaGlobalParametrization z 2] := by
  ext j
  fin_cases j <;>
    simp [costaGlobalParametrization_unshifted, costaFirstPrimitive, costaSecondPrimitive,
      wpPrimitive_neg, costaHorizontalCorrection_neg, costaVerticalLogPotential_neg,
      Complex.mul_re, Complex.mul_im] <;> ring

lemma costaGlobalParametrization_I_mul (z : ℂ) :
    costaGlobalParametrization (I * z) =
      ![-costaGlobalParametrization z 1, costaGlobalParametrization z 0, -costaGlobalParametrization z 2] := by
  ext j
  fin_cases j <;>
    simp [costaGlobalParametrization_unshifted, costaFirstPrimitive, costaSecondPrimitive,
      wpPrimitive_I_mul, costaHorizontalCorrection_I_mul, costaVerticalLogPotential_I_mul,
      Complex.mul_re, Complex.mul_im] <;> ring


end SteklovLean.Costa
