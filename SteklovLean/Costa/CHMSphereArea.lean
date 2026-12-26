module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.CHMConformalImmersion
public import SteklovLean.Costa.CHMKillingSmooth
public import SteklovLean.Costa.CHMNormalEquation

@[expose] public section

/-!
# The area of the sphere in the Gauss coordinate and the fibres of `w`

Three facts used for the total curvature of the CHM surfaces: the area of the
sphere in the stereographic coordinate, the energy of the unit normal of a
holomorphic Gauss coordinate, and the number of points of the curve over a
general value of `w`.
-/

noncomputable section
namespace SteklovLean.Costa
open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate ENNReal

/-- Density of the area of the unit sphere in the coordinate `w = c q`. -/
def chmSphereDensity (c : ℝ) (w : ℂ) : ℝ := 4*c^2/(c^2+‖w‖^2)^2


/-- The chordal distance in the Gauss coordinate. -/
theorem chmNormal_chordal (a b : ℂ) :
    ‖chmAmbient (chmNormal a) - chmAmbient (chmNormal b)‖^2 =
      4*‖a-b‖^2/((1+‖a‖^2)*(1+‖b‖^2)) := by
  have ha := (chmNormal_den_pos a).ne'
  have hb := (chmNormal_den_pos b).ne'
  rw [← map_sub, ← real_inner_self_eq_norm_sq, chmAmbient_inner, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [chmPair, chmNormal, Complex.normSq_apply, Prod.fst_sub, Prod.snd_sub, sub_re, sub_im,
    re_ofReal_mul, im_ofReal_mul, conj_re, conj_im] at ha hb ⊢
  field_simp
  ring

/-- The energy of the unit normal of a holomorphic Gauss coordinate is twice
the pulled back area density of the sphere. -/
theorem chmNormal_energy {q : ℂ → ℂ} {q' z : ℂ} (hq : HasDerivAt q q' z) :
    chmNormalEnergy (chmAmbient ∘ chmNormal ∘ q) z = 8*‖q'‖^2/(1+‖q z‖^2)^2 := by
  have hN : DifferentiableAt ℝ (chmAmbient ∘ chmNormal ∘ q) z :=
    chmAmbient.differentiableAt.comp z ((chmNormal_smooth.differentiable (by simp) _).comp z
      (hq.differentiableAt.restrictScalars ℝ))
  have key (v : ℂ) : ‖fderiv ℝ (chmAmbient ∘ chmNormal ∘ q) z v‖^2 =
      4*‖q'*v‖^2/(1+‖q z‖^2)^2 := by
    have hT : HasDerivAt (fun r : ℝ => z + r*v) v 0 := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v).const_add z).congr_deriv ?_
      simp
    have h0 : z + ((0:ℝ):ℂ)*v = z := by simp
    have h1 : HasDerivAt (fun r : ℝ => (chmAmbient ∘ chmNormal ∘ q) (z + r*v))
        (fderiv ℝ (chmAmbient ∘ chmNormal ∘ q) z v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hN.hasFDerivAt hT h0.symm
    have h2 : HasDerivAt (fun r : ℝ => q (z + r*v)) (q'*v) 0 :=
      HasDerivAt.comp_of_eq (0:ℝ) hq hT h0.symm
    have t1 := ((hasDerivAt_iff_tendsto_slope.mp h1).norm).pow 2
    have t2 := ((hasDerivAt_iff_tendsto_slope.mp h2).norm).pow 2
    have hc : Tendsto (fun r : ℝ => (1+‖q (z+r*v)‖^2)*(1+‖q z‖^2)) (𝓝[≠] 0)
        (𝓝 ((1+‖q z‖^2)*(1+‖q z‖^2))) := by
      have h := (((h2.continuousAt.norm.pow 2).const_add 1).mul_const (1+‖q z‖^2)).tendsto
      have h' : (1+‖q (z+(0:ℝ)*v)‖^2)*(1+‖q z‖^2) = (1+‖q z‖^2)*(1+‖q z‖^2) := by rw [h0]
      rw [← h']
      exact h.mono_left nhdsWithin_le_nhds
    have t3 := (t2.const_mul 4).div hc (by positivity)
    rw [← sq] at t3
    refine tendsto_nhds_unique t1 (t3.congr fun r => ?_)
    simp only [slope_def_module, norm_smul, mul_pow, Function.comp_apply, sub_zero, h0,
      chmNormal_chordal, Pi.div_apply]
    ring
  rw [chmNormalEnergy, key, key]
  simp
  ring

/-! ### The fibres of `w` -/


/-- Finitely many `w` over finitely many values of the right side. -/
theorem chmPower_finite (k : ℕ) (a : ℂ) : {w : ℂ | w^(k+1) = a}.Finite := by
  refine (Polynomial.nthRoots (k+1) a).toFinset.finite_toSet.subset fun w hw => ?_
  simpa [Polynomial.mem_nthRoots (Nat.succ_pos k)] using hw


end SteklovLean.Costa
