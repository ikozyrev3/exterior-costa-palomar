module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Geometry.Manifold.SmoothApprox
public import SteklovLean.Costa.CompactJacobiOperator
public import SteklovLean.Costa.InnerLaplacianProduct
public import SteklovLean.Costa.TorusHaarSymmetry

@[expose] public section

/-! Actual directional derivatives of compact torus scalars in its translation
coordinates, preparing the genuine integration-by-parts argument. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter InnerProductSpace Laplacian MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

def costaCompactScalarDirectionalDerivative (u : CostaParameterTorus → ℝ) (v : ℂ)
    (q : CostaParameterTorus) : ℝ :=
  fderiv ℝ (u ∘ costaTorusProjection) (Quotient.out q) v

lemma fderiv_costaCompactScalarCover_add_period (u : CostaParameterTorus → ℝ)
    (l : squareLattice) (z : ℂ) :
    fderiv ℝ (u ∘ costaTorusProjection) (z + l) = fderiv ℝ (u ∘ costaTorusProjection) z := by
  have he : (fun w : ℂ ↦ (u ∘ costaTorusProjection) (w + l)) = u ∘ costaTorusProjection :=
    funext (costaCompactScalarCover_add_period u l)
  rw [← fderiv_comp_add_right, he]

lemma costaCompactScalarDirectionalDerivative_lift (u : CostaParameterTorus → ℝ) (v z : ℂ) :
    costaCompactScalarDirectionalDerivative u v (costaTorusProjection z) =
      fderiv ℝ (u ∘ costaTorusProjection) z v := by
  have hm : Quotient.out (z : CostaParameterTorus) - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (z : CostaParameterTorus))
  have h := fderiv_costaCompactScalarCover_add_period u ⟨_, hm⟩ z
  have he : z + (Quotient.out (z : CostaParameterTorus) - z) = Quotient.out (z : CostaParameterTorus) := by ring
  rw [he] at h
  exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h

lemma contDiff_costaCompactC1Cover (u : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) : ContDiff ℝ 1 (u ∘ costaTorusProjection) :=
  contDiff_iff_contDiffAt.mpr (fun z ↦ contDiffAt_costaCompactScalarCover u z (hu _))

lemma continuous_costaCompactScalarDirectionalDerivative (u : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (v : ℂ) :
    Continuous (costaCompactScalarDirectionalDerivative u v) := by
  have hD : Continuous (fderiv ℝ (u ∘ costaTorusProjection)) :=
    ((contDiff_costaCompactC1Cover u hu).fderiv_right (m := 0) (by norm_num)).continuous
  have hv := hD.clm_apply (continuous_const (y := v))
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  convert! hv using 1
  funext z
  exact costaCompactScalarDirectionalDerivative_lift u v z

lemma contMDiff_costaCompactScalarDirectionalDerivative (u : costaCompactC2ScalarDomain) (v : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (costaCompactScalarDirectionalDerivative u.val v) := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨(continuous_costaCompactScalarDirectionalDerivative u.val
    (u.property.of_le (by norm_num)) v).continuousAt, ?_⟩
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (u.val ∘ costaTorusProjection)) (Quotient.out q) :=
    (contDiffAt_costaCompactC2Cover u _).fderiv_right (by norm_num)
  have hv : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ (u.val ∘ costaTorusProjection) z v) (Quotient.out q) :=
    hD.clm_apply contDiffAt_const
  apply ContDiffAt.contDiffWithinAt
  convert! hv using 1
  · funext z
    change costaCompactScalarDirectionalDerivative u.val v ((costaTorusChart q).symm z) = _
    rw [costaTorusChart_symm]
    exact costaCompactScalarDirectionalDerivative_lift u.val v z
  · exact costaTorusChart_apply q

lemma costaCompactScalarDirectionalDerivative_mul (u w : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u)
    (hw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 w) (v : ℂ) (q : CostaParameterTorus) :
    costaCompactScalarDirectionalDerivative (u * w) v q =
      costaCompactScalarDirectionalDerivative u v q * w q +
        u q * costaCompactScalarDirectionalDerivative w v q := by
  have h := ((contDiff_costaCompactC1Cover u hu).differentiable (by norm_num) (Quotient.out q)).hasFDerivAt.mul
    ((contDiff_costaCompactC1Cover w hw).differentiable (by norm_num) (Quotient.out q)).hasFDerivAt
  have hh := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h.fderiv
  simpa [costaCompactScalarDirectionalDerivative, Function.comp_def,
    add_apply, ContinuousLinearMap.smulRight_apply,
    costaTorusProjection, Quotient.out_eq, mul_comm, add_comm, Pi.mul_apply] using! hh

lemma costaCompactScalarLaplacian_eq_directional_trace (u : costaCompactC2ScalarDomain)
    (q : CostaParameterTorus) :
    costaCompactScalarLaplacian u q =
      costaCompactScalarDirectionalDerivative (costaCompactScalarDirectionalDerivative u.val 1) 1 q +
      costaCompactScalarDirectionalDerivative (costaCompactScalarDirectionalDerivative u.val I) I q := by
  have he (v : ℂ) : (costaCompactScalarDirectionalDerivative u.val v ∘ costaTorusProjection) =
      (fun z : ℂ ↦ fderiv ℝ (u.val ∘ costaTorusProjection) z v) :=
    funext (costaCompactScalarDirectionalDerivative_lift u.val v)
  change laplacian (u.val ∘ costaTorusProjection) (Quotient.out q) = _
  simp only [costaCompactScalarDirectionalDerivative, he]
  rw [c2_second_direction_readout (contDiffAt_costaCompactC2Cover u _) 1,
    c2_second_direction_readout (contDiffAt_costaCompactC2Cover u _) I]
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

def costaTorusLinearFlow (v : ℂ) (t : ℝ) (q : CostaParameterTorus) : CostaParameterTorus :=
  q + costaTorusProjection ((t : ℂ) * v)

lemma continuous_costaTorusLinearFlow (v : ℂ) :
    Continuous (fun p : ℝ × CostaParameterTorus ↦ costaTorusLinearFlow v p.1 p.2) := by
  exact continuous_snd.add (QuotientAddGroup.continuous_mk.comp
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))

lemma costaTorusLinearFlow_lift (v : ℂ) (t : ℝ) (z : ℂ) :
    costaTorusLinearFlow v t (costaTorusProjection z) =
      costaTorusProjection (z + (t : ℂ) * v) := rfl

lemma costaTorusLinearFlow_zero (v : ℂ) (q : CostaParameterTorus) :
    costaTorusLinearFlow v 0 q = q := by
  change q + ((0 : ℂ) * v : CostaParameterTorus) = q
  simp

lemma costaTorusLinearFlow_one (v : squareLattice) (q : CostaParameterTorus) :
    costaTorusLinearFlow v 1 q = q := by
  have h := costaTorusProjection_add_period (Quotient.out q) v
  change ((Quotient.out q + (v : ℂ) : ℂ) : CostaParameterTorus) = _ at h
  change q + (((1 : ℂ) * (v : ℂ) : ℂ) : CostaParameterTorus) = q
  simpa only [costaTorusProjection, one_mul, QuotientAddGroup.mk_add, Quotient.out_eq] using! h

lemma hasDerivAt_costaCompactScalar_flow (u : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (v : ℂ) (q : CostaParameterTorus) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (costaTorusLinearFlow v s q))
      (costaCompactScalarDirectionalDerivative u v (costaTorusLinearFlow v t q)) t := by
  let a := Quotient.out q
  have hp : HasDerivAt (fun s : ℝ ↦ a + (s : ℂ) * v) v t := by
    have hbase : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasDerivAt
    simpa only [one_mul] using hbase.mul_const v |>.const_add a
  have h := ((contDiff_costaCompactC1Cover u hu).differentiable (by norm_num)
    (a + (t : ℂ) * v)).hasFDerivAt.comp_hasDerivAt t hp
  have hflow (s : ℝ) : costaTorusLinearFlow v s q = costaTorusProjection (a + (s : ℂ) * v) := by
    have hq : costaTorusProjection a = q := Quotient.out_eq q
    rw [← costaTorusLinearFlow_lift, hq]
  have he : (fun s : ℝ ↦ u (costaTorusLinearFlow v s q)) =
      (u ∘ costaTorusProjection) ∘ (fun s : ℝ ↦ a + (s : ℂ) * v) := by
    funext s
    exact congrArg u (hflow s)
  rw [he, hflow t, costaCompactScalarDirectionalDerivative_lift]
  exact h

lemma integral_costaCompactScalar_flow_derivative_zero (u : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (v : squareLattice) (q : CostaParameterTorus) :
    (∫ t in (0 : ℝ)..1, costaCompactScalarDirectionalDerivative u v (costaTorusLinearFlow v t q)) = 0 := by
  have hflow : Continuous (fun t : ℝ ↦ costaTorusLinearFlow v t q) :=
    (continuous_costaTorusLinearFlow v).comp (continuous_id.prodMk continuous_const)
  have hc := (continuous_costaCompactScalarDirectionalDerivative u hu v).comp hflow
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_costaCompactScalar_flow u hu v q t) (hc.intervalIntegrable 0 1)
  simpa only [costaTorusLinearFlow_one, costaTorusLinearFlow_zero, sub_self] using h

lemma integral_costaCompactScalarDirectionalDerivative_zero (u : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (v : squareLattice) :
    (∫ q, costaCompactScalarDirectionalDerivative u v q ∂costaTorusHaarProbability) = 0 := by
  have hD := continuous_costaCompactScalarDirectionalDerivative u hu v
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  let : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hc : Continuous (fun p : ℝ × CostaParameterTorus ↦
      costaCompactScalarDirectionalDerivative u v (costaTorusLinearFlow v p.1 p.2)) :=
    hD.comp (continuous_costaTorusLinearFlow v)
  have hInt : Integrable (fun p : ℝ × CostaParameterTorus ↦
      costaCompactScalarDirectionalDerivative u v (costaTorusLinearFlow v p.1 p.2))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod costaTorusHaarProbability) := by
    apply (integrable_const C).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun p ↦ hC _ (Set.mem_univ _))
  have h := intervalIntegral_integral_swap (a := (0 : ℝ)) (b := 1)
    (μ := costaTorusHaarProbability)
    (f := fun t q ↦ costaCompactScalarDirectionalDerivative u v (costaTorusLinearFlow v t q)) hInt
  have htr (t : ℝ) :
      (∫ q, costaCompactScalarDirectionalDerivative u v (costaTorusLinearFlow v t q)
        ∂costaTorusHaarProbability) =
      ∫ q, costaCompactScalarDirectionalDerivative u v q ∂costaTorusHaarProbability := by
    change (∫ q, costaCompactScalarDirectionalDerivative u v
      (q + costaTorusProjection ((t : ℂ) * v)) ∂costaTorusHaarProbability) = _
    exact integral_add_right_eq_self _ _
  simp_rw [htr, integral_costaCompactScalar_flow_derivative_zero u hu v] at h
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, integral_zero] using h

lemma integrable_costaCompactContinuous {f : CostaParameterTorus → ℝ} (hf : Continuous f) :
    Integrable f costaTorusHaarProbability :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-- The Haar integral of a torus directional derivative vanishes in every
flat direction. The proof reduces an arbitrary complex direction to the two
period generators and uses real-linearity of the differential. -/
lemma integral_costaCompactScalarDirectionalDerivative_zero_of_complex
    (u : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u) (v : ℂ) :
    (∫ q, costaCompactScalarDirectionalDerivative u v q ∂costaTorusHaarProbability) = 0 := by
  let e₁ : squareLattice := ⟨1, squarePeriods.ω₁_mem_lattice⟩
  let e₂ : squareLattice := ⟨I, squarePeriods.ω₂_mem_lattice⟩
  have h₁ := integral_costaCompactScalarDirectionalDerivative_zero u hu e₁
  have h₂ := integral_costaCompactScalarDirectionalDerivative_zero u hu e₂
  have hlin (q : CostaParameterTorus) :
      costaCompactScalarDirectionalDerivative u v q =
        v.re * costaCompactScalarDirectionalDerivative u (e₁ : ℂ) q +
          v.im * costaCompactScalarDirectionalDerivative u (e₂ : ℂ) q := by
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
      apply Complex.ext <;> simp
    let L : ℂ →L[ℝ] ℝ := fderiv ℝ (u ∘ costaTorusProjection) (Quotient.out q)
    change L v = _
    calc
      L v = L ((v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I) := congrArg L hv
      _ = v.re * L 1 + v.im * L I := by simp only [map_add, map_smul, smul_eq_mul]
      _ = _ := by simp [L, costaCompactScalarDirectionalDerivative, e₁, e₂]
  have h₁i : Integrable (costaCompactScalarDirectionalDerivative u (e₁ : ℂ))
      costaTorusHaarProbability :=
    integrable_costaCompactContinuous
      (continuous_costaCompactScalarDirectionalDerivative u hu (e₁ : ℂ))
  have h₂i : Integrable (costaCompactScalarDirectionalDerivative u (e₂ : ℂ))
      costaTorusHaarProbability :=
    integrable_costaCompactContinuous
      (continuous_costaCompactScalarDirectionalDerivative u hu (e₂ : ℂ))
  rw [show costaCompactScalarDirectionalDerivative u v =
      fun q => v.re * costaCompactScalarDirectionalDerivative u (e₁ : ℂ) q +
        v.im * costaCompactScalarDirectionalDerivative u (e₂ : ℂ) q from funext hlin,
    integral_add (h₁i.const_mul v.re) (h₂i.const_mul v.im)]
  rw [integral_const_mul, integral_const_mul, h₁, h₂]
  ring

lemma integral_costaCompactScalar_directional_by_parts (u w : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u)
    (hw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 w) (v : ℂ) :
    (∫ q, u q * costaCompactScalarDirectionalDerivative w v q ∂costaTorusHaarProbability) =
      -(∫ q, costaCompactScalarDirectionalDerivative u v q * w q ∂costaTorusHaarProbability) := by
  have h := integral_costaCompactScalarDirectionalDerivative_zero_of_complex
    (u * w) (hu.mul hw) v
  have he : costaCompactScalarDirectionalDerivative (u * w) v =
      (fun q ↦ costaCompactScalarDirectionalDerivative u v q * w q +
        u q * costaCompactScalarDirectionalDerivative w v q) :=
    funext (costaCompactScalarDirectionalDerivative_mul u w hu hw v)
  rw [he] at h
  change (∫ q, costaCompactScalarDirectionalDerivative u v q * w q +
    u q * costaCompactScalarDirectionalDerivative w v q ∂costaTorusHaarProbability) = 0 at h
  have hL : Integrable (fun q ↦ costaCompactScalarDirectionalDerivative u v q * w q)
      costaTorusHaarProbability := integrable_costaCompactContinuous
    ((continuous_costaCompactScalarDirectionalDerivative u hu v).mul hw.continuous)
  have hR : Integrable (fun q ↦ u q * costaCompactScalarDirectionalDerivative w v q)
      costaTorusHaarProbability := integrable_costaCompactContinuous
    (hu.continuous.mul (continuous_costaCompactScalarDirectionalDerivative w hw v))
  rw [integral_add hL hR] at h
  linarith

end SteklovLean.Costa
