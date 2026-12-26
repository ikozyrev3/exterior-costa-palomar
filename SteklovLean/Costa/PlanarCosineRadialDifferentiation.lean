module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import SteklovLean.Costa.PlanarCosineExpansion

@[expose] public section

/-! # Differentiation of the actual Costa circle coefficient in log radius

This is the dominated-differentiation step for the article's normalized Haar
Fourier coefficient on `AddCircle 1`. It records the actual planar readout and
the pointwise radial derivative explicitly; harmonicity and the polar Laplace
identity are separate premises of the mode equation.
-/
noncomputable section

namespace SteklovLean.Costa

open Filter MeasureTheory AddCircle Set InnerProductSpace
open scoped Topology

/-- Differentiation under the normalized Haar Fourier integral on the actual
period-one circle. -/
lemma hasDerivAt_fourierCoeff_addCircleOne
    {F ft : ℝ → AddCircle (1 : ℝ) → ℂ} {t : ℝ} {n : ℤ}
    (hF : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2))
    (hft : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2))
    (hderiv : ∀ θ s, HasDerivAt (fun y ↦ F y θ) (ft s θ) s) :
    HasDerivAt (fun x ↦ fourierCoeff (F x) n) (fourierCoeff (ft t) n) t := by
  have hchar : Continuous (fourier (-n) : AddCircle (1 : ℝ) → ℂ) :=
    (fourier (-n)).continuous
  have hslice : ∀ s, Continuous (fun θ : AddCircle (1 : ℝ) ↦ F s θ) := fun s ↦
    hF.comp (Continuous.prodMk_right s)
  have htslice : Continuous (fun θ : AddCircle (1 : ℝ) ↦ ft t θ) :=
    hft.comp (Continuous.prodMk_right t)
  have hmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • F s θ) haarAddCircle := by
    filter_upwards with s
    exact (hchar.smul (hslice s)).aestronglyMeasurable
  have hint : Integrable (fun θ ↦ fourier (-n) θ • F t θ) haarAddCircle := by
    have hcont : Continuous (fun θ ↦ fourier (-n) θ • F t θ) := hchar.smul (hslice t)
    simpa only [IntegrableOn, Measure.restrict_univ] using
      hcont.continuousOn.integrableOn_compact (μ := haarAddCircle) isCompact_univ
  have hft_meas : AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • ft t θ) haarAddCircle :=
    (hchar.smul htslice).aestronglyMeasurable
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hft.norm.continuousOn
  let s : Set ℝ := Set.Icc (t - 1) (t + 1)
  let bound : AddCircle (1 : ℝ) → ℝ := fun _ ↦ max C 0
  have hs : s ∈ 𝓝 t := by
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hbound_int : Integrable bound haarAddCircle := integrable_const _
  have hbound : ∀ᵐ θ ∂haarAddCircle, ∀ x ∈ s,
      ‖fourier (-n) θ • ft x θ‖ ≤ bound θ := by
    filter_upwards [] with θ
    intro x hx
    have hnorm : ‖ft x θ‖ ≤ C := by
      simpa only [Prod.fst, Prod.snd, norm_norm] using
        hC (x, θ) ⟨hx, Set.mem_univ θ⟩
    calc
      ‖fourier (-n) θ • ft x θ‖ = ‖ft x θ‖ := by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      _ ≤ C := hnorm
      _ ≤ max C 0 := le_max_left _ _
  have hdiff : ∀ᵐ θ ∂haarAddCircle, ∀ x ∈ s,
      HasDerivAt (fun y ↦ fourier (-n) θ • F y θ)
        (fourier (-n) θ • ft x θ) x := by
    filter_upwards [] with θ
    intro x hx
    have h := (hderiv θ x).const_smul (fourier (-n) θ)
    convert h using 1 <;> rfl
  unfold fourierCoeff
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ ↦ fourier (-n) θ • F x θ)
    (F' := fun x θ ↦ fourier (-n) θ • ft x θ)
    (μ := haarAddCircle) (x₀ := t) (s := s)
    hs hmeas hint hft_meas hbound hbound_int hdiff).2

lemma costa_hasDerivAt_of_Iic_Ici {F : ℝ → ℂ} {d : ℂ} {a : ℝ}
    (hleft : HasDerivWithinAt F d (Iic a) a)
    (hright : HasDerivWithinAt F d (Ici a) a) : HasDerivAt F d a := by
  have h := hleft.union hright
  have hcover : Iic a ∪ Ici a = Set.univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ]
    exact iff_true_intro (le_total x a)
  rw [hcover] at h
  exact hasDerivWithinAt_univ.mp h

/-- One-sided differentiation under the normalized Haar Fourier integral on
the closed exterior half-line. The affine continuation to negative log radius
is auxiliary: on the exterior the coefficient is exactly the original one.
Thus only the readout and its radial derivative are required to be continuous
on `Ici 0`, with pointwise derivatives taken within that half-line. -/
lemma hasDerivAt_fourierCoeff_addCircleOne_Ici_pair
    {F ft : ℝ → AddCircle (1 : ℝ) → ℂ} {n : ℤ}
    (hF : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hderiv : ∀ θ s, 0 ≤ s →
      HasDerivWithinAt (fun y ↦ F y θ) (ft s θ) (Ici 0) s) :
    HasDerivWithinAt (fun s ↦ fourierCoeff (F s) n)
      (fourierCoeff (ft 0) n) (Ici 0) 0 ∧
      (∀ t, 0 < t → HasDerivAt (fun s ↦ fourierCoeff (F s) n)
        (fourierCoeff (ft t) n) t) := by
  let D : Set (ℝ × AddCircle (1 : ℝ)) := Ici 0 ×ˢ Set.univ
  let maxMap : ℝ × AddCircle (1 : ℝ) → ℝ × AddCircle (1 : ℝ) :=
    fun p ↦ (max p.1 0, p.2)
  let zeroMap : ℝ × AddCircle (1 : ℝ) → ℝ × AddCircle (1 : ℝ) :=
    fun p ↦ (0, p.2)
  have hmaxMap : Continuous maxMap := by fun_prop
  have hzeroMap : Continuous zeroMap := by fun_prop
  have hmaxMapsTo : MapsTo maxMap Set.univ D := by
    intro p hp
    exact ⟨show (0 : ℝ) ≤ max p.1 0 from le_max_right p.1 0, Set.mem_univ _⟩
  have hzeroMapsTo : MapsTo zeroMap Set.univ D := by
    intro p hp
    exact ⟨show (0 : ℝ) ≤ 0 from le_rfl, Set.mem_univ _⟩
  have hFmaxOn : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      F (max p.1 0) p.2) Set.univ := by
    convert (ContinuousOn.comp' hF hmaxMap.continuousOn hmaxMapsTo) using 1
  have hFmax : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ F (max p.1 0) p.2) := by
    exact continuousOn_univ.mp hFmaxOn
  have hftmaxOn : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ft (max p.1 0) p.2) Set.univ := by
    convert (ContinuousOn.comp' hft hmaxMap.continuousOn hmaxMapsTo) using 1
  have hftmax : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft (max p.1 0) p.2) := by
    exact continuousOn_univ.mp hftmaxOn
  have hftzeroOn : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ft 0 p.2) Set.univ := by
    convert (ContinuousOn.comp' hft hzeroMap.continuousOn hzeroMapsTo) using 1
  have hftzero : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft 0 p.2) := by
    exact continuousOn_univ.mp hftzeroOn
  let Fext : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ ↦
    F (max s 0) θ + ((min s (0 : ℝ) : ℝ) : ℂ) * ft 0 θ
  let ftext : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ ↦ ft (max s 0) θ
  have hFext : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ Fext p.1 p.2) := by
    dsimp [Fext]
    have hmin : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
        ((min p.1 (0 : ℝ) : ℝ) : ℂ)) := by fun_prop
    exact hFmax.add (hmin.mul hftzero)
  have hftext : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ ftext p.1 p.2) := by
    simpa [ftext] using hftmax
  have hderivExt : ∀ θ s, HasDerivAt (fun y ↦ Fext y θ) (ftext s θ) s := by
    intro θ s
    have hcast : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 s := by
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
        using 1 <;> rfl
    have hlinear : HasDerivAt
        (fun y : ℝ ↦ F 0 θ + (y : ℂ) * ft 0 θ) (ft 0 θ) s := by
      have hmul := hcast.const_mul (ft 0 θ)
      have hadd := hmul.const_add (F 0 θ)
      simpa [mul_comm] using hadd
    by_cases hs : s < 0
    · have hevent : (fun y : ℝ ↦ Fext y θ) =ᶠ[𝓝 s]
          (fun y ↦ F 0 θ + (y : ℂ) * ft 0 θ) := by
        filter_upwards [Iio_mem_nhds hs] with y hy
        change y < 0 at hy
        simp [Fext, max_eq_right (le_of_lt hy), min_eq_left (le_of_lt hy), mul_comm]
      have h := hlinear.congr_of_eventuallyEq hevent
      simpa [ftext, max_eq_right (le_of_lt hs)] using h
    · by_cases hs0 : s = 0
      · subst s
        have hleft : HasDerivWithinAt (fun y : ℝ ↦ Fext y θ) (ft 0 θ) (Iic 0) 0 := by
          apply hlinear.hasDerivWithinAt.congr
          · intro y hy
            change y ≤ 0 at hy
            simp [Fext, max_eq_right hy, min_eq_left hy, mul_comm]
          · simp [Fext]
        have hright : HasDerivWithinAt (fun y : ℝ ↦ Fext y θ) (ft 0 θ) (Ici 0) 0 := by
          apply (hderiv θ 0 le_rfl).congr
          · intro y hy
            change 0 ≤ y at hy
            simp [Fext, max_eq_left hy, min_eq_right hy]
          · simp [Fext]
        have h := costa_hasDerivAt_of_Iic_Ici hleft hright
        simpa [ftext] using h
      · have hspos : 0 < s := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hs0)
        have hAt := (hderiv θ s (le_of_lt hspos)).hasDerivAt
          (Ici_mem_nhds hspos)
        have hevent : (fun y : ℝ ↦ Fext y θ) =ᶠ[𝓝 s] (fun y ↦ F y θ) := by
          filter_upwards [Ioi_mem_nhds hspos] with y hy
          change 0 < y at hy
          simp [Fext, max_eq_left (le_of_lt hy), min_eq_right (le_of_lt hy)]
        have h := hAt.congr_of_eventuallyEq hevent
        simpa [ftext, max_eq_left (le_of_lt hspos)] using h
  have hcoeff := hasDerivAt_fourierCoeff_addCircleOne
    (F := Fext) (ft := ftext) (t := 0) (n := n) hFext hftext hderivExt
  have hcoeffWithin : HasDerivWithinAt (fun s ↦ fourierCoeff (Fext s) n)
      (fourierCoeff (ft 0) n) (Ici 0) 0 := by
    simpa [ftext] using hcoeff.hasDerivWithinAt (s := Ici 0)
  have hslice (s : ℝ) (hs : 0 ≤ s) : Fext s = F s := by
    funext θ
    simp [Fext, max_eq_left hs, min_eq_right hs]
  have hcoeffAgree (s : ℝ) (hs : s ∈ Ici 0) :
      fourierCoeff (F s) n = fourierCoeff (Fext s) n := by
    rw [← hslice s hs]
  have hcoeffAt (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s ↦ fourierCoeff (F s) n) (fourierCoeff (ft t) n) t := by
    have hext := hasDerivAt_fourierCoeff_addCircleOne
      (F := Fext) (ft := ftext) (t := t) (n := n) hFext hftext hderivExt
    have hevent : (fun s ↦ fourierCoeff (F s) n) =ᶠ[𝓝 t]
        (fun s ↦ fourierCoeff (Fext s) n) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hslice s (le_of_lt hs)]
    have h := hext.congr_of_eventuallyEq hevent
    simpa [ftext, max_eq_left (le_of_lt ht)] using h
  exact ⟨hcoeffWithin.congr hcoeffAgree (hcoeffAgree 0 (by simp)), hcoeffAt⟩

/-- One-sided differentiation under the normalized Haar Fourier integral on
the closed exterior half-line, including its within derivative at the endpoint.
The affine continuation to negative log radius is auxiliary and is removed from
the stated coefficient. -/
lemma hasDerivWithinAt_fourierCoeff_addCircleOne_Ici
    {F ft : ℝ → AddCircle (1 : ℝ) → ℂ} {n : ℤ}
    (hF : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hderiv : ∀ θ s, 0 ≤ s →
      HasDerivWithinAt (fun y ↦ F y θ) (ft s θ) (Ici 0) s) :
    HasDerivWithinAt (fun s ↦ fourierCoeff (F s) n)
      (fourierCoeff (ft 0) n) (Ici 0) 0 :=
  (hasDerivAt_fourierCoeff_addCircleOne_Ici_pair hF hft hderiv).1

/-- Away from the endpoint, the same one-sided data determine the full
derivative of the actual Fourier coefficient because every positive radius is
an interior point of the exterior half-line. -/
lemma hasDerivAt_fourierCoeff_addCircleOne_Ici_of_pos
    {F ft : ℝ → AddCircle (1 : ℝ) → ℂ} {n : ℤ}
    (hF : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hderiv : ∀ θ s, 0 ≤ s →
      HasDerivWithinAt (fun y ↦ F y θ) (ft s θ) (Ici 0) s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ fourierCoeff (F s) n) (fourierCoeff (ft t) n) t :=
  (hasDerivAt_fourierCoeff_addCircleOne_Ici_pair hF hft hderiv).2 t ht

/-- Differentiate the actual Fourier integral at a positive parameter using
only continuity and pointwise derivatives on the open positive half-line. The
proof shifts the parameter so that the target lies in a closed half-line away
from its endpoint. -/
lemma hasDerivAt_fourierCoeff_addCircleOne_Ioi_of_pos
    {F ft : ℝ → AddCircle (1 : ℝ) → ℂ} {n : ℤ} {t : ℝ}
    (hF : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2)
      (Ioi 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ioi 0 ×ˢ Set.univ))
    (hderiv : ∀ θ s, 0 < s →
      HasDerivAt (fun y ↦ F y θ) (ft s θ) s)
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ fourierCoeff (F s) n)
      (fourierCoeff (ft t) n) t := by
  let a : ℝ := t / 2
  let s₀ : ℝ := t - a
  let D : Set (ℝ × AddCircle (1 : ℝ)) := Ici 0 ×ˢ Set.univ
  let shift : ℝ × AddCircle (1 : ℝ) → ℝ × AddCircle (1 : ℝ) :=
    fun p ↦ (p.1 + a, p.2)
  let G : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ ↦ F (s + a) θ
  let gt : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ ↦ ft (s + a) θ
  have ha : 0 < a := by dsimp [a]; linarith
  have hs₀ : 0 < s₀ := by dsimp [s₀, a]; linarith
  have hsum : s₀ + a = t := by dsimp [s₀]; ring
  have hshiftCont : Continuous shift := by fun_prop
  have hshiftMaps : MapsTo shift D (Ioi 0 ×ˢ Set.univ) := by
    intro p hp
    rcases hp with ⟨hp, hθ⟩
    change 0 ≤ p.1 at hp
    have hpos : 0 < p.1 + a := by linarith
    change (p.1 + a, p.2) ∈ Ioi 0 ×ˢ Set.univ
    exact ⟨hpos, hθ⟩
  have hG : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ G p.1 p.2) D := by
    change ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ F (p.1 + a) p.2) D
    exact hF.comp hshiftCont.continuousOn hshiftMaps
  have hgt : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ gt p.1 p.2) D := by
    change ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft (p.1 + a) p.2) D
    exact hft.comp hshiftCont.continuousOn hshiftMaps
  have hderivShift : ∀ θ s, 0 ≤ s →
      HasDerivWithinAt (fun y ↦ G y θ) (gt s θ) (Ici 0) s := by
    intro θ s hs
    have hpos : 0 < s + a := by linarith [ha, hs]
    have h := (hderiv θ (s + a) hpos).comp_add_const s a
    simpa [G, gt] using h.hasDerivWithinAt (s := Ici 0)
  have hshiftCoeff := hasDerivAt_fourierCoeff_addCircleOne_Ici_of_pos
    (F := G) (ft := gt) (n := n) (t := s₀) hG hgt hderivShift hs₀
  have hshiftAt : HasDerivAt (fun s ↦ fourierCoeff (G s) n)
      (fourierCoeff (ft t) n) s₀ := by
    simpa [G, gt, hsum] using hshiftCoeff
  have hcomp := hshiftAt.comp_sub_const t a
  simpa [G, sub_add_cancel] using hcomp

/-- Differentiate an actual planar cosine coefficient after setting `r = exp t`.
The jointly continuous derivative field supplies the local integrable majorant
on the compact circle, and `hderiv` identifies it pointwise with the derivative
of the readout. -/
lemma hasDerivAt_planarCosineCoefficient_logRadius
    {f : ℂ → ℝ} {ft : ℝ → AddCircle (1 : ℝ) → ℂ} {t : ℝ} {n : ℕ}
    (hreadout : Continuous
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planeCirclePoint (Real.exp p.1) p.2) : ℂ)))
    (hft : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2))
    (hderiv : ∀ θ s,
      HasDerivAt (fun y : ℝ ↦
        (f (planeCirclePoint (Real.exp y) θ) : ℂ)) (ft s θ) s) :
    HasDerivAt (fun s ↦ planarCosineCoefficient f (Real.exp s) n)
      (2 * (fourierCoeff (ft t) (n : ℤ)).re) t := by
  let F : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ ↦
    (f (planeCirclePoint (Real.exp s) θ) : ℂ)
  have hcoeff : HasDerivAt (fun x ↦ fourierCoeff (F x) (n : ℤ))
      (fourierCoeff (ft t) (n : ℤ)) t :=
    hasDerivAt_fourierCoeff_addCircleOne hreadout hft hderiv
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcoeff
  have hreal' : HasDerivAt (fun x ↦ (fourierCoeff (F x) (n : ℤ)).re)
      ((fourierCoeff (ft t) (n : ℤ)).re) t := by
    have hfun : (fun x : ℝ ↦ (fourierCoeff (F x) (n : ℤ)).re) =
        (Complex.reCLM ∘ fun x ↦ fourierCoeff (F x) (n : ℤ)) := by
      funext x
      rfl
    rw [hfun]
    exact hreal
  have hscaled := hreal'.const_mul 2
  simpa [F, planarCosineCoefficient] using hscaled

/-- At the unit circle, one-sided `C¹` data for an actual planar exterior
field differentiates its cosine coefficient from the exterior side. The
continuity and derivative hypotheses are imposed only for log radius `s ≥ 0`.
-/
lemma hasDerivWithinAt_planarCosineCoefficient_logRadius_Ici
    {f : ℂ → ℝ} {ft : ℝ → AddCircle (1 : ℝ) → ℂ} {n : ℕ}
    (hreadout : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planeCirclePoint (Real.exp p.1) p.2) : ℂ))
      (Ici 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hderiv : ∀ θ s, 0 ≤ s → HasDerivWithinAt
      (fun y : ℝ ↦ (f (planeCirclePoint (Real.exp y) θ) : ℂ))
      (ft s θ) (Ici 0) s) :
    HasDerivWithinAt (fun s ↦ planarCosineCoefficient f (Real.exp s) n)
      (2 * (fourierCoeff (ft 0) (n : ℤ)).re) (Ici 0) 0 := by
  let F : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ ↦
    (f (planeCirclePoint (Real.exp s) θ) : ℂ)
  have hcoeff : HasDerivWithinAt (fun x ↦ fourierCoeff (F x) (n : ℤ))
      (fourierCoeff (ft 0) (n : ℤ)) (Ici 0) 0 := by
    apply hasDerivWithinAt_fourierCoeff_addCircleOne_Ici
    · simpa [F] using hreadout
    · exact hft
    · intro θ s hs
      exact hderiv θ s hs
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hcoeff
  have hreal' : HasDerivWithinAt
      (fun x ↦ (fourierCoeff (F x) (n : ℤ)).re)
      ((fourierCoeff (ft 0) (n : ℤ)).re) (Ici 0) 0 := by
    have hfun : (fun x : ℝ ↦ (fourierCoeff (F x) (n : ℤ)).re) =
        (Complex.reCLM ∘ fun x ↦ fourierCoeff (F x) (n : ℤ)) := by
      funext x
      rfl
    rw [hfun]
    exact hreal
  have hscaled := hreal'.const_mul 2
  simpa [F, planarCosineCoefficient] using hscaled


/-- At a positive log radius, continuity and radial derivatives of the actual
field on the open exterior alone suffice to differentiate its cosine
coefficient. -/
lemma hasDerivAt_planarCosineCoefficient_logRadius_Ioi_of_pos
    {f : ℂ → ℝ} {ft : ℝ → AddCircle (1 : ℝ) → ℂ} {t : ℝ} {n : ℕ}
    (hreadout : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planeCirclePoint (Real.exp p.1) p.2) : ℂ))
      (Ioi 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ioi 0 ×ˢ Set.univ))
    (hderiv : ∀ θ s, 0 < s → HasDerivAt
      (fun y : ℝ ↦ (f (planeCirclePoint (Real.exp y) θ) : ℂ))
      (ft s θ) s)
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ planarCosineCoefficient f (Real.exp s) n)
      (2 * (fourierCoeff (ft t) (n : ℤ)).re) t := by
  let F : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ ↦
    (f (planeCirclePoint (Real.exp s) θ) : ℂ)
  have hcoeff : HasDerivAt (fun x ↦ fourierCoeff (F x) (n : ℤ))
      (fourierCoeff (ft t) (n : ℤ)) t := by
    apply hasDerivAt_fourierCoeff_addCircleOne_Ioi_of_pos
    · simpa [F] using hreadout
    · exact hft
    · intro θ s hs
      exact hderiv θ s hs
    · exact ht
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcoeff
  have hreal' : HasDerivAt (fun x ↦ (fourierCoeff (F x) (n : ℤ)).re)
      ((fourierCoeff (ft t) (n : ℤ)).re) t := by
    have hfun : (fun x : ℝ ↦ (fourierCoeff (F x) (n : ℤ)).re) =
        (Complex.reCLM ∘ fun x ↦ fourierCoeff (F x) (n : ℤ)) := by
      funext x
      rfl
    rw [hfun]
    exact hreal
  have hscaled := hreal'.const_mul 2
  simpa [F, planarCosineCoefficient] using hscaled

/-- The second log-radius derivative of the actual exterior coefficient is
obtained from the radial jets on the open exterior, at every positive radius. -/
lemma hasDerivAt_deriv_planarCosineCoefficient_logRadius_Ioi_of_pos
    {f : ℂ → ℝ} {ft ftt : ℝ → AddCircle (1 : ℝ) → ℂ}
    {t : ℝ} {n : ℕ}
    (hreadout : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planeCirclePoint (Real.exp p.1) p.2) : ℂ))
      (Ioi 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ioi 0 ×ˢ Set.univ))
    (hftt : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ftt p.1 p.2)
      (Ioi 0 ×ˢ Set.univ))
    (hderiv : ∀ θ s, 0 < s → HasDerivAt
      (fun y : ℝ ↦ (f (planeCirclePoint (Real.exp y) θ) : ℂ))
      (ft s θ) s)
    (hsecond : ∀ θ s, 0 < s → HasDerivAt
      (fun y ↦ ft y θ) (ftt s θ) s)
    (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ deriv (fun x ↦ planarCosineCoefficient f (Real.exp x) n) s)
      (2 * (fourierCoeff (ftt t) (n : ℤ)).re) t := by
  let A : ℝ → ℝ := fun s ↦ planarCosineCoefficient f (Real.exp s) n
  let B : ℝ → ℝ := fun s ↦ 2 * (fourierCoeff (ft s) (n : ℤ)).re
  have hfirst : ∀ s, 0 < s → HasDerivAt A (B s) s := by
    intro s hs
    exact hasDerivAt_planarCosineCoefficient_logRadius_Ioi_of_pos
      hreadout hft hderiv hs
  have hcoeff := hasDerivAt_fourierCoeff_addCircleOne_Ioi_of_pos
    (n := (n : ℤ)) hft hftt hsecond ht
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcoeff
  have hreal' : HasDerivAt (fun x ↦ (fourierCoeff (ft x) (n : ℤ)).re)
      ((fourierCoeff (ftt t) (n : ℤ)).re) t := by
    have hfun : (fun x : ℝ ↦ (fourierCoeff (ft x) (n : ℤ)).re) =
        (Complex.reCLM ∘ fun x ↦ fourierCoeff (ft x) (n : ℤ)) := by
      funext x
      rfl
    rw [hfun]
    exact hreal
  have hscaled := hreal'.const_mul 2
  have hB : HasDerivAt B (2 * (fourierCoeff (ftt t) (n : ℤ)).re) t := by
    simpa [B] using hscaled
  have hfirst_eq : (fun s ↦ deriv A s) =ᶠ[𝓝 t] B := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hfirst s hs).deriv
  have hgoal : HasDerivAt (fun s ↦ deriv A s)
      (2 * (fourierCoeff (ftt t) (n : ℤ)).re) t :=
    hB.congr_of_eventuallyEq hfirst_eq
  simpa [A] using hgoal

/-- Under the corresponding joint-continuity and pointwise derivative
hypotheses for both radial jets, the actual planar cosine coefficient has a
second derivative in log radius. -/
lemma hasDerivAt_deriv_planarCosineCoefficient_logRadius
    {f : ℂ → ℝ} {ft ftt : ℝ → AddCircle (1 : ℝ) → ℂ} {t : ℝ} {n : ℕ}
    (hreadout : Continuous
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planeCirclePoint (Real.exp p.1) p.2) : ℂ)))
    (hft : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2))
    (hftt : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ ftt p.1 p.2))
    (hderiv : ∀ θ s,
      HasDerivAt (fun y : ℝ ↦
        (f (planeCirclePoint (Real.exp y) θ) : ℂ)) (ft s θ) s)
    (hsecond : ∀ θ s, HasDerivAt (fun y ↦ ft y θ) (ftt s θ) s) :
    HasDerivAt
      (fun s ↦ deriv (fun x ↦ planarCosineCoefficient f (Real.exp x) n) s)
      (2 * (fourierCoeff (ftt t) (n : ℤ)).re) t := by
  let A : ℝ → ℝ := fun s ↦ planarCosineCoefficient f (Real.exp s) n
  let B : ℝ → ℝ := fun s ↦ 2 * (fourierCoeff (ft s) (n : ℤ)).re
  have hfirst : ∀ s, HasDerivAt A (B s) s := by
    intro s
    exact hasDerivAt_planarCosineCoefficient_logRadius hreadout hft hderiv
  have hcoeff := hasDerivAt_fourierCoeff_addCircleOne
    (n := (n : ℤ)) (t := t) hft hftt hsecond
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcoeff
  have hreal' : HasDerivAt (fun x ↦ (fourierCoeff (ft x) (n : ℤ)).re)
      ((fourierCoeff (ftt t) (n : ℤ)).re) t := by
    have hfun : (fun x : ℝ ↦ (fourierCoeff (ft x) (n : ℤ)).re) =
        (Complex.reCLM ∘ fun x ↦ fourierCoeff (ft x) (n : ℤ)) := by
      funext x
      rfl
    rw [hfun]
    exact hreal
  have hscaled := hreal'.const_mul 2
  have hfirst_eq : (fun s ↦ deriv A s) = B := by
    funext s
    exact (hfirst s).deriv
  have hB : HasDerivAt B (2 * (fourierCoeff (ftt t) (n : ℤ)).re) t := by
    simpa [B] using hscaled
  have hgoal : HasDerivAt (fun s ↦ deriv A s)
      (2 * (fourierCoeff (ftt t) (n : ℤ)).re) t := hfirst_eq.symm ▸ hB
  simpa [A] using hgoal

/-- The actual polar point at logarithmic radius `t` and normalized circle
coordinate `θ`. -/
def planarLogRadiusCirclePoint (t : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  planeCirclePoint (Real.exp t) θ

/-- The first radial jet of an actual planar scalar field, expressed in the
logarithmic-radius coordinate. -/
def planarLogRadiusFirstScalar (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z z

/-- The second log-radius jet of an actual planar scalar field. This includes
the acceleration term `Df(z)[z]` from differentiating `r = exp t`. -/
def planarLogRadiusSecondScalar (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (planarLogRadiusFirstScalar f) z z

def planarLogRadiusFirstJet (f : ℂ → ℝ) (t : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (planarLogRadiusFirstScalar f (planarLogRadiusCirclePoint t θ) : ℂ)

def planarLogRadiusSecondJet (f : ℂ → ℝ) (t : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (planarLogRadiusSecondScalar f (planarLogRadiusCirclePoint t θ) : ℂ)

theorem hasDerivAt_planarLogRadiusCirclePoint (t : ℝ) (θ : AddCircle (1 : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ planarLogRadiusCirclePoint s θ)
      (planarLogRadiusCirclePoint t θ) t := by
  have hreal : HasDerivAt (fun s : ℝ ↦ (Real.exp s : ℂ)) (Real.exp t : ℂ) t := by
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (Real.hasDerivAt_exp t) using 1 <;> rfl
  simpa [planarLogRadiusCirclePoint, planeCirclePoint] using
    hreal.mul_const (fourier 1 θ)


/-- A `C²` planar field on the punctured plane supplies the actual continuous
log-radius value and first two radial jets of its Costa circle readout. The two
pointwise derivative formulas are obtained by the chain rule, not postulated. -/
theorem planarLogRadiusC2Jets {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ)) :
    Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planarLogRadiusCirclePoint p.1 p.2) : ℂ)) ∧
      Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
        planarLogRadiusFirstJet f p.1 p.2) ∧
      Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
        planarLogRadiusSecondJet f p.1 p.2) ∧
      (∀ θ s, HasDerivAt (fun y : ℝ ↦
        (f (planarLogRadiusCirclePoint y θ) : ℂ))
        (planarLogRadiusFirstJet f s θ) s) ∧
      (∀ θ s, HasDerivAt (fun y : ℝ ↦ planarLogRadiusFirstJet f y θ)
        (planarLogRadiusSecondJet f s θ) s) := by
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := by simp [U]
  have hpoint : Continuous
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusCirclePoint p.1 p.2) := by
    simp only [planarLogRadiusCirclePoint, planeCirclePoint]
    fun_prop
  have hnonzero (p : ℝ × AddCircle (1 : ℝ)) :
      planarLogRadiusCirclePoint p.1 p.2 ∈ U := by
    have hn : ‖planarLogRadiusCirclePoint p.1 p.2‖ = Real.exp p.1 := by
      simp [planarLogRadiusCirclePoint, norm_planeCirclePoint, abs_of_pos (Real.exp_pos _)]
    apply Set.mem_compl_singleton_iff.mpr
    intro hz
    have := congrArg norm hz
    rw [hn, norm_zero] at this
    exact (Real.exp_ne_zero p.1) this
  have hpointOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusCirclePoint p.1 p.2) Set.univ :=
    hpoint.continuousOn
  have hreadoutReal : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ f (planarLogRadiusCirclePoint p.1 p.2)) Set.univ :=
    hf.continuousOn.comp hpointOn (by intro p _; exact hnonzero p)
  have hreadoutOn : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      (f (planarLogRadiusCirclePoint p.1 p.2) : ℂ)) Set.univ := by
    exact Complex.continuous_ofReal.continuousOn.comp hreadoutReal
      (by intro p _; exact Set.mem_univ _)
  have hreadout : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
      (f (planarLogRadiusCirclePoint p.1 p.2) : ℂ)) :=
    continuousOn_univ.mp hreadoutOn
  have hDf : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hDfOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ fderiv ℝ f
        (planarLogRadiusCirclePoint p.1 p.2)) Set.univ :=
    hDf.comp hpointOn (by intro p _; exact hnonzero p)
  have hfirstRealOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        fderiv ℝ f (planarLogRadiusCirclePoint p.1 p.2)
          (planarLogRadiusCirclePoint p.1 p.2)) Set.univ :=
    hDfOn.clm_apply hpointOn
  have hfirst : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
      planarLogRadiusFirstJet f p.1 p.2) := by
    have hfirstOn := Complex.continuous_ofReal.continuousOn.comp hfirstRealOn
      (by intro p _; exact Set.mem_univ _)
    have hfirstOn' : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
        Complex.ofReal (fderiv ℝ f (planarLogRadiusCirclePoint p.1 p.2)
          (planarLogRadiusCirclePoint p.1 p.2))) := continuousOn_univ.mp hfirstOn
    have hfun : (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusFirstJet f p.1 p.2) =
        (fun p ↦ Complex.ofReal (fderiv ℝ f (planarLogRadiusCirclePoint p.1 p.2)
          (planarLogRadiusCirclePoint p.1 p.2))) := by
      funext p
      rfl
    rw [hfun]
    exact hfirstOn'
  have hfirstScalar : ContDiffOn ℝ 1 (planarLogRadiusFirstScalar f) U := by
    unfold planarLogRadiusFirstScalar
    exact (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_id
  have hDfirst : ContinuousOn (fderiv ℝ (planarLogRadiusFirstScalar f)) U :=
    hfirstScalar.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hDfirstOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ fderiv ℝ (planarLogRadiusFirstScalar f)
        (planarLogRadiusCirclePoint p.1 p.2)) Set.univ :=
    hDfirst.comp hpointOn (by intro p _; exact hnonzero p)
  have hsecondRealOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        fderiv ℝ (planarLogRadiusFirstScalar f) (planarLogRadiusCirclePoint p.1 p.2)
          (planarLogRadiusCirclePoint p.1 p.2)) Set.univ :=
    hDfirstOn.clm_apply hpointOn
  have hsecond : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
      planarLogRadiusSecondJet f p.1 p.2) := by
    have hsecondOn := Complex.continuous_ofReal.continuousOn.comp hsecondRealOn
      (by intro p _; exact Set.mem_univ _)
    have hsecondOn' : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
        Complex.ofReal (fderiv ℝ (planarLogRadiusFirstScalar f)
          (planarLogRadiusCirclePoint p.1 p.2) (planarLogRadiusCirclePoint p.1 p.2))) :=
      continuousOn_univ.mp hsecondOn
    have hfun : (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusSecondJet f p.1 p.2) =
        (fun p ↦ Complex.ofReal (fderiv ℝ (planarLogRadiusFirstScalar f)
          (planarLogRadiusCirclePoint p.1 p.2) (planarLogRadiusCirclePoint p.1 p.2))) := by
      funext p
      rfl
    rw [hfun]
    exact hsecondOn'
  have hderiv (θ s : _) : HasDerivAt
      (fun y : ℝ ↦ (f (planarLogRadiusCirclePoint y θ) : ℂ))
      (planarLogRadiusFirstJet f s θ) s := by
    let z := planarLogRadiusCirclePoint s θ
    have hz : z ∈ U := hnonzero (s, θ)
    have hfat : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
    have hreal := (hfat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_planarLogRadiusCirclePoint s θ)
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    have hfun : (fun y : ℝ ↦ (f (planarLogRadiusCirclePoint y θ) : ℂ)) =
        Complex.ofRealCLM ∘ (fun y : ℝ ↦ f (planarLogRadiusCirclePoint y θ)) := by
      funext y
      rfl
    rw [hfun]
    exact hcomplex
  have hsecondDeriv (θ s : _) : HasDerivAt
      (fun y : ℝ ↦ planarLogRadiusFirstJet f y θ)
      (planarLogRadiusSecondJet f s θ) s := by
    let z := planarLogRadiusCirclePoint s θ
    have hz : z ∈ U := hnonzero (s, θ)
    have hqat : ContDiffAt ℝ 1 (planarLogRadiusFirstScalar f) z :=
      hfirstScalar.contDiffAt (hU.mem_nhds hz)
    have hreal := (hqat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_planarLogRadiusCirclePoint s θ)
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    have hfun : (fun y : ℝ ↦ planarLogRadiusFirstJet f y θ) =
        Complex.ofRealCLM ∘ (fun y : ℝ ↦
          planarLogRadiusFirstScalar f (planarLogRadiusCirclePoint y θ)) := by
      funext y
      rfl
    rw [hfun]
    exact hcomplex
  exact ⟨hreadout, hfirst, hsecond, hderiv, hsecondDeriv⟩

/-- A planar field that is `C²` only on the open exterior has its actual
log-radius value and first two radial jets jointly continuous there. Both
radial derivative identities are ordinary derivatives at every positive
log-radius; no extension through the unit circle is assumed. -/
theorem planarExteriorLogRadiusC2Jets_of_C2On {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f {z : ℂ | 1 < ‖z‖}) :
    ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planarLogRadiusCirclePoint p.1 p.2) : ℂ))
        (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
        planarLogRadiusFirstJet f p.1 p.2) (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
        planarLogRadiusSecondJet f p.1 p.2) (Ioi 0 ×ˢ Set.univ) ∧
      (∀ θ s, 0 < s → HasDerivAt (fun y : ℝ ↦
        (f (planarLogRadiusCirclePoint y θ) : ℂ))
        (planarLogRadiusFirstJet f s θ) s) ∧
      (∀ θ s, 0 < s → HasDerivAt (fun y : ℝ ↦ planarLogRadiusFirstJet f y θ)
        (planarLogRadiusSecondJet f s θ) s) := by
  let E : Set ℂ := {z | 1 < ‖z‖}
  let S : Set (ℝ × AddCircle (1 : ℝ)) := Ioi 0 ×ˢ Set.univ
  have hE : IsOpen E := isOpen_lt continuous_const continuous_norm
  have hpoint : Continuous
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusCirclePoint p.1 p.2) := by
    simp only [planarLogRadiusCirclePoint, planeCirclePoint]
    fun_prop
  have hpointOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusCirclePoint p.1 p.2) S :=
    hpoint.continuousOn
  have hpointMapsTo : MapsTo
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusCirclePoint p.1 p.2) S E := by
    intro p hp
    rcases hp with ⟨hs, hθ⟩
    have hn : ‖planarLogRadiusCirclePoint p.1 p.2‖ = Real.exp p.1 := by
      simp [planarLogRadiusCirclePoint, norm_planeCirclePoint,
        abs_of_pos (Real.exp_pos _)]
    change 1 < ‖planarLogRadiusCirclePoint p.1 p.2‖
    rw [hn]
    simpa using Real.exp_lt_exp.mpr hs
  have hfCont : ContinuousOn f E := hf.continuousOn
  have hreadoutReal : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        f (planarLogRadiusCirclePoint p.1 p.2)) S :=
    hfCont.comp hpointOn hpointMapsTo
  have hreadout : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      (f (planarLogRadiusCirclePoint p.1 p.2) : ℂ)) S := by
    exact Complex.continuous_ofReal.continuousOn.comp hreadoutReal
      (by intro p hp; exact Set.mem_univ _)
  have hDf : ContinuousOn (fderiv ℝ f) E :=
    hf.continuousOn_fderiv_of_isOpen hE (by norm_num)
  have hDfOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        fderiv ℝ f (planarLogRadiusCirclePoint p.1 p.2)) S :=
    hDf.comp hpointOn hpointMapsTo
  have hfirstReal : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        fderiv ℝ f (planarLogRadiusCirclePoint p.1 p.2)
          (planarLogRadiusCirclePoint p.1 p.2)) S :=
    hDfOn.clm_apply hpointOn
  have hfirst : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusFirstJet f p.1 p.2) S := by
    have hfirstCast := Complex.continuous_ofReal.continuousOn.comp hfirstReal
      (by intro p hp; exact Set.mem_univ _)
    convert hfirstCast using 1
    funext p
    rfl
  have hfirstScalar : ContDiffOn ℝ 1 (planarLogRadiusFirstScalar f) E := by
    unfold planarLogRadiusFirstScalar
    exact (hf.fderiv_of_isOpen hE (by norm_num)).clm_apply contDiffOn_id
  have hDfirst : ContinuousOn
      (fderiv ℝ (planarLogRadiusFirstScalar f)) E :=
    hfirstScalar.continuousOn_fderiv_of_isOpen hE (by norm_num)
  have hDfirstOn : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        fderiv ℝ (planarLogRadiusFirstScalar f)
          (planarLogRadiusCirclePoint p.1 p.2)) S :=
    hDfirst.comp hpointOn hpointMapsTo
  have hsecondReal : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        fderiv ℝ (planarLogRadiusFirstScalar f)
          (planarLogRadiusCirclePoint p.1 p.2)
          (planarLogRadiusCirclePoint p.1 p.2)) S :=
    hDfirstOn.clm_apply hpointOn
  have hsecond : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ planarLogRadiusSecondJet f p.1 p.2) S := by
    have hsecondCast := Complex.continuous_ofReal.continuousOn.comp hsecondReal
      (by intro p hp; exact Set.mem_univ _)
    convert hsecondCast using 1
    funext p
    rfl
  have hderiv (θ s : _) (hs : 0 < s) : HasDerivAt
      (fun y : ℝ ↦ (f (planarLogRadiusCirclePoint y θ) : ℂ))
      (planarLogRadiusFirstJet f s θ) s := by
    let z := planarLogRadiusCirclePoint s θ
    have hz : z ∈ E := hpointMapsTo (show (s, θ) ∈ S from ⟨hs, Set.mem_univ _⟩)
    have hfat : ContDiffAt ℝ 2 f z := hf.contDiffAt (hE.mem_nhds hz)
    have hreal := (hfat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_planarLogRadiusCirclePoint s θ)
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    have hfun : (fun y : ℝ ↦
        (f (planarLogRadiusCirclePoint y θ) : ℂ)) =
        Complex.ofRealCLM ∘ (fun y : ℝ ↦ f (planarLogRadiusCirclePoint y θ)) := by
      funext y
      rfl
    rw [hfun]
    exact hcomplex
  have hsecondDeriv (θ s : _) (hs : 0 < s) : HasDerivAt
      (fun y : ℝ ↦ planarLogRadiusFirstJet f y θ)
      (planarLogRadiusSecondJet f s θ) s := by
    let z := planarLogRadiusCirclePoint s θ
    have hz : z ∈ E := hpointMapsTo (show (s, θ) ∈ S from ⟨hs, Set.mem_univ _⟩)
    have hqat : ContDiffAt ℝ 1 (planarLogRadiusFirstScalar f) z :=
      hfirstScalar.contDiffAt (hE.mem_nhds hz)
    have hreal := (hqat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_planarLogRadiusCirclePoint s θ)
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    have hfun : (fun y : ℝ ↦ planarLogRadiusFirstJet f y θ) =
        Complex.ofRealCLM ∘ (fun y : ℝ ↦
          planarLogRadiusFirstScalar f (planarLogRadiusCirclePoint y θ)) := by
      funext y
      rfl
    rw [hfun]
    exact hcomplex
  exact ⟨hreadout, hfirst, hsecond, hderiv, hsecondDeriv⟩


/-- The article's actual planar cosine coefficient has a second log-radius
derivative for every `C²` scalar field on the punctured plane. The value is the
Fourier coefficient of the actual second radial jet. -/
theorem hasDerivAt_deriv_planarCosineCoefficient_logRadius_of_C2On
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set ℂ))
    (t : ℝ) (n : ℕ) :
    HasDerivAt
      (fun s ↦ deriv (fun x ↦ planarCosineCoefficient f (Real.exp x) n) s)
      (2 * (fourierCoeff (planarLogRadiusSecondJet f t) (n : ℤ)).re) t := by
  obtain ⟨hreadout, hft, hftt, hfirst, hsecond⟩ := planarLogRadiusC2Jets hf
  exact hasDerivAt_deriv_planarCosineCoefficient_logRadius
    hreadout hft hftt hfirst hsecond

end SteklovLean.Costa

section AxiomCheck


end AxiomCheck
