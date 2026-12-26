module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.ConformalMetricDerivatives
public import SteklovLean.Costa.EndParameterRecovery
public import SteklovLean.Costa.FlowEndPole

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

def costaPoleEnergy (c : Fin 3 → ℂ) : ℝ :=
  (∑ j, normSq (c j)) / 2

lemma costaPoleEnergy_pos {c : Fin 3 → ℂ} (h : c 0 ≠ 0) : 0 < costaPoleEnergy c := by
  unfold costaPoleEnergy
  exact div_pos (Finset.sum_pos' (fun _ _ => normSq_nonneg _)
    ⟨0,Finset.mem_univ _,normSq_pos.mpr h⟩) (by norm_num)

lemma costaPoleEnergy_smooth {F : ℂ → Fin 3 → ℂ}
    (hf : ∀ j, AnalyticAt ℂ (fun w => F w j) 0) :
    ContDiffAt ℝ ∞ (fun w => costaPoleEnergy (F w)) 0 := by
  have hc (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => F w j) 0 :=
    (hf j).contDiffAt.restrict_scalars ℝ
  have hr (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => (F w j).re) 0 := reCLM.contDiff.contDiffAt.comp 0 (hc j)
  have hi (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => (F w j).im) 0 := imCLM.contDiff.contDiffAt.comp 0 (hc j)
  simp only [costaPoleEnergy,Fin.sum_univ_three,normSq_apply]
  fun_prop

lemma costaPoleEnergy_metric {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaPoleEnergy (saddleDifferential z) =
      ⟪fderiv ℝ costaEuclideanCover z 1,fderiv ℝ costaEuclideanCover z 1⟫ := by
  rw [costaEuclideanCover_conformal_metric hz,saddleRealDifferential_one]
  have he := complex_null_real_dot_eq _ (costaDifferential_null hz)
  simp only [costaPoleEnergy,normSq_apply,Finset.sum_add_distrib,dotProduct] at *
  rw [← he]
  simp

lemma costaPoleEnergy_scale (w : ℂ) (c : Fin 3 → ℂ) :
    costaPoleEnergy (fun j => w ^ 2 * c j) = normSq w ^ 2 * costaPoleEnergy c := by
  simp only [costaPoleEnergy,map_mul,map_pow,← Finset.mul_sum]
  ring

def costaInverseCoverMetric (z : ℂ) : ℝ :=
  ⟪fderiv ℝ costaEuclideanCover z 1,fderiv ℝ costaEuclideanCover z 1⟫⁻¹

lemma costaInverseCoverMetric_pole {w z : ℂ} (hw : w ≠ 0) (hz : z ∈ costaRegularParameters)
    {c : Fin 3 → ℂ} (he : ∀ j, c j = w ^ 2 * saddleDifferential z j) :
    costaInverseCoverMetric z = normSq w ^ 2 * (costaPoleEnergy c)⁻¹ := by
  rw [funext he,costaPoleEnergy_scale,costaPoleEnergy_metric hz,mul_inv,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (normSq_pos.mpr hw).ne'),one_mul]
  rfl

lemma costaPoleTangent_component {w z : ℂ} (hw : w ≠ 0) (hz : z ∈ costaRegularParameters)
    {c : Fin 3 → ℂ} (he : ∀ j, c j = w ^ 2 * saddleDifferential z j) (v : ℂ) (j : Fin 3) :
    (costaInverseCoverMetric z • fderiv ℝ costaEuclideanCover z v) j =
      (costaPoleEnergy c)⁻¹ * (conj w ^ 2 * c j * v).re := by
  rw [costaInverseCoverMetric_pole hw hz he,fderiv_costaEuclideanCover hz]
  change normSq w ^ 2 * (costaPoleEnergy c)⁻¹ * (saddleDifferential z j * v).re = _
  rw [he j,← mul_assoc,← mul_pow,mul_comm (conj w) w,Complex.mul_conj, mul_assoc _ (saddleDifferential z j)]
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring

theorem costaEnd_regular_germ {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), a + w ∈ costaRegularParameters := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · simpa using costaRegularParameters_eventually_planar
  · exact costaRegularParameters_eventually_half
  · filter_upwards [tendsto_negative_quarter_turn_nhdsNE.eventually
      costaRegularParameters_eventually_half] with w hw
    have he : I / 2 + w = I * (1 / 2 + -I * w) := by
      rw [mul_add, ← mul_assoc I (-I), mul_neg, I_mul_I]
      ring
    rw [he]
    exact (costaRegularParameters_I_mul _).mpr hw

theorem costaEndMetric_extension {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ m : ℂ → ℝ, ContDiffAt ℝ ∞ m 0 ∧ 0 < m 0 ∧
      ContDiffAt ℝ ∞ (fun w => normSq w ^ 2 * m w) 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaInverseCoverMetric (a + w) = ‖w‖ ^ 4 * m w := by
  obtain ⟨F,hf,h₀,_,he⟩ := costaEndPole_analytic ha
  have hp := costaPoleEnergy_pos h₀
  have hm := (costaPoleEnergy_smooth hf).inv hp.ne'
  refine ⟨fun w => (costaPoleEnergy (F w))⁻¹,hm,inv_pos.mpr hp,?_,?_⟩
  · have hn : ContDiffAt ℝ ∞ normSq 0 := by
      simp only [show (normSq : ℂ → ℝ) = fun z => z.re * z.re + z.im * z.im from
        funext normSq_apply]
      exact (reCLM.contDiff.contDiffAt.mul reCLM.contDiff.contDiffAt).add
        (imCLM.contDiff.contDiffAt.mul imCLM.contDiff.contDiffAt)
    exact (hn.pow 2).mul hm
  filter_upwards [self_mem_nhdsWithin,costaEnd_regular_germ ha] with w hw hz
  rw [costaInverseCoverMetric_pole hw hz (he w hw),normSq_eq_norm_sq,← pow_mul]

theorem costaEndTangent_extension {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) (v : ℂ) :
    ∃ T : ℂ → CostaAmbient, ContDiffAt ℝ ∞ T 0 ∧ T 0 = 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), T w =
        costaInverseCoverMetric (a + w) • fderiv ℝ costaEuclideanCover (a + w) v := by
  obtain ⟨F,hf,h₀,_,he⟩ := costaEndPole_analytic ha
  let U := fun w : ℂ => fun j => (costaPoleEnergy (F w))⁻¹ * (conj w ^ 2 * F w j * v).re
  have hu : ContDiffAt ℝ ∞ U 0 := by
    apply contDiffAt_pi.mpr
    intro j
    have hc : ContDiffAt ℝ ∞ (fun w => F w j) 0 :=
      (hf j).contDiffAt.restrict_scalars ℝ
    have hd : ContDiffAt ℝ ∞ (fun w : ℂ => conj w ^ 2 * F w j * v) 0 :=
      ((conjCLE.contDiff.contDiffAt.pow 2).mul hc).mul contDiffAt_const
    exact ((costaPoleEnergy_smooth hf).inv (costaPoleEnergy_pos h₀).ne').mul
      (reCLM.contDiff.contDiffAt.comp 0 hd)
  refine ⟨costaAmbientCoordinates ∘ U,costaAmbientCoordinates.contDiff.contDiffAt.comp 0 hu,?_,?_⟩
  · simp [show U 0 = 0 by ext; simp [U]]
  filter_upwards [self_mem_nhdsWithin,costaEnd_regular_germ ha] with w hw hz
  ext j
  exact (costaPoleTangent_component hw hz (he w hw) v j).symm

open Asymptotics


end SteklovLean.Costa
