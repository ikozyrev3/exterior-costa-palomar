module

public import SteklovLean.Costa.SquareCapSectorFlux

@[expose] public section

/-! Periodicity and Cartesian edge-flux formulas for the four sides of the
actual square fundamental cell. -/

noncomputable section
namespace SteklovLean.Costa

open scoped NNReal

def costaSquareCapSectorPoint (j : Fin 4) (t : ℝ) : ℂ :=
  costaSquareCapSectorRadius t •
    costaPolarUnitDirection (costaSquareCapSectorAngle j t)

theorem costaPolarUnitDirection_add_pi (θ : ℝ) :
    costaPolarUnitDirection (θ + Real.pi) = -costaPolarUnitDirection θ := by
  apply Complex.ext
  · simp [costaPolarUnitDirection, Real.cos_add, Real.sin_add,
      Real.cos_pi, Real.sin_pi]
  · simp [costaPolarUnitDirection, Real.cos_add, Real.sin_add,
      Real.cos_pi, Real.sin_pi]

theorem costaPolarUnitDirection_add_pi_div_two (θ : ℝ) :
    costaPolarUnitDirection (θ + Real.pi / 2) =
      Complex.I * costaPolarUnitDirection θ := by
  apply Complex.ext
  · simp [costaPolarUnitDirection, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.mul_re, Complex.mul_im]
  · simp [costaPolarUnitDirection, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.mul_re, Complex.mul_im]

theorem costaPolarUnitDirection_hasDerivAt (θ : ℝ) :
    HasDerivAt costaPolarUnitDirection
      ((Complex.I : ℂ) • costaPolarUnitDirection θ) θ := by
  have hd : DifferentiableAt ℝ costaPolarUnitDirection θ := by
    fun_prop [costaPolarUnitDirection]
  have h := hd.hasDerivAt
  change HasDerivAt costaPolarUnitDirection
    ((fderiv ℝ costaPolarUnitDirection θ) 1) θ at h
  rw [costaPolarUnitDirection_fderiv_one θ] at h
  simpa [one_smul] using h

theorem costaSquareCapSectorPoint_right (t : ℝ) :
    costaSquareCapSectorPoint 0 t = (1 / 2 : ℂ) + (t / 2 : ℂ) * Complex.I := by
  have hsqrt : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  apply Complex.ext
  · simp [costaSquareCapSectorPoint, costaSquareCapSectorRadius,
      costaSquareCapSectorAngle, costaPolarUnitDirection_radial_expansion,
      Real.cos_arctan, Real.sin_arctan, Complex.real_smul]
    field_simp [ne_of_gt hsqrt]
  · simp [costaSquareCapSectorPoint, costaSquareCapSectorRadius,
      costaSquareCapSectorAngle, costaPolarUnitDirection_radial_expansion,
      Real.cos_arctan, Real.sin_arctan, Complex.real_smul]
    field_simp [ne_of_gt hsqrt]

theorem costaSquareCapSectorPoint_top (t : ℝ) :
    costaSquareCapSectorPoint 1 t = -(t / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I := by
  have hangle : costaSquareCapSectorAngle (1 : Fin 4) t =
      costaSquareCapSectorAngle (0 : Fin 4) t + Real.pi / 2 := by
    simp [costaSquareCapSectorAngle]
  calc
    costaSquareCapSectorPoint 1 t =
        costaSquareCapSectorRadius t •
          (Complex.I * costaPolarUnitDirection
            (costaSquareCapSectorAngle (0 : Fin 4) t)) := by
          simp only [costaSquareCapSectorPoint, hangle,
            costaPolarUnitDirection_add_pi_div_two]
    _ = Complex.I * costaSquareCapSectorPoint (0 : Fin 4) t := by
          simp [costaSquareCapSectorPoint, Complex.real_smul,
            mul_assoc, mul_comm]
    _ = _ := by
      have hterm : Complex.I * ((t / 2 : ℂ) * Complex.I) = -(t / 2 : ℂ) := by
        calc
          Complex.I * ((t / 2 : ℂ) * Complex.I) =
              (Complex.I * (t / 2 : ℂ)) * Complex.I := by rw [mul_assoc]
          _ = ((t / 2 : ℂ) * Complex.I) * Complex.I := by
              rw [mul_comm Complex.I (t / 2 : ℂ)]
          _ = (t / 2 : ℂ) * (Complex.I * Complex.I) := by rw [mul_assoc]
          _ = -(t / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [costaSquareCapSectorPoint_right, mul_add, hterm]
      ring

theorem costaSquareCapSectorPoint_left (t : ℝ) :
    costaSquareCapSectorPoint 2 t = -(1 / 2 : ℂ) - (t / 2 : ℂ) * Complex.I := by
  have hangle : costaSquareCapSectorAngle (2 : Fin 4) t =
      costaSquareCapSectorAngle (0 : Fin 4) t + Real.pi := by
    simp [costaSquareCapSectorAngle]
    ring
  calc
    costaSquareCapSectorPoint 2 t =
        costaSquareCapSectorRadius t •
          -costaPolarUnitDirection (costaSquareCapSectorAngle (0 : Fin 4) t) := by
          simp only [costaSquareCapSectorPoint, hangle,
            costaPolarUnitDirection_add_pi]
    _ = -costaSquareCapSectorPoint (0 : Fin 4) t := by
          simp [costaSquareCapSectorPoint, smul_neg]
    _ = _ := by rw [costaSquareCapSectorPoint_right]; ring

theorem costaSquareCapSectorPoint_bottom (t : ℝ) :
    costaSquareCapSectorPoint 3 t = (t / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I := by
  have hangle : costaSquareCapSectorAngle (3 : Fin 4) t =
      (costaSquareCapSectorAngle (0 : Fin 4) t + Real.pi) + Real.pi / 2 := by
    simp [costaSquareCapSectorAngle]
    ring
  calc
    costaSquareCapSectorPoint 3 t =
        costaSquareCapSectorRadius t •
          (-Complex.I * costaPolarUnitDirection
            (costaSquareCapSectorAngle (0 : Fin 4) t)) := by
          simp only [costaSquareCapSectorPoint, hangle,
            costaPolarUnitDirection_add_pi_div_two,
            costaPolarUnitDirection_add_pi]
          simp [mul_neg, neg_mul]
    _ = -Complex.I * costaSquareCapSectorPoint (0 : Fin 4) t := by
          simp [costaSquareCapSectorPoint, Complex.real_smul,
            mul_assoc, mul_comm]
    _ = _ := by
      have hIterm : Complex.I * ((t / 2 : ℂ) * Complex.I) = -(t / 2 : ℂ) := by
        calc
          Complex.I * ((t / 2 : ℂ) * Complex.I) =
              (Complex.I * (t / 2 : ℂ)) * Complex.I := by rw [mul_assoc]
          _ = ((t / 2 : ℂ) * Complex.I) * Complex.I := by
              rw [mul_comm Complex.I (t / 2 : ℂ)]
          _ = (t / 2 : ℂ) * (Complex.I * Complex.I) := by rw [mul_assoc]
          _ = -(t / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
      have hterm : -Complex.I * ((t / 2 : ℂ) * Complex.I) = t / 2 := by
        calc
          -Complex.I * ((t / 2 : ℂ) * Complex.I) =
              -(Complex.I * ((t / 2 : ℂ) * Complex.I)) := by simp
          _ = -(-(t / 2 : ℂ)) := by rw [hIterm]
          _ = _ := by ring
      rw [costaSquareCapSectorPoint_right, mul_add, hterm]
      ring

theorem costaSquareCapSectorPoint_left_period_shift (t : ℝ) :
    costaSquareCapSectorPoint 2 t + 1 = costaSquareCapSectorPoint 0 (-t) := by
  rw [costaSquareCapSectorPoint_left, costaSquareCapSectorPoint_right]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem costaSquareCapSectorPoint_bottom_period_shift (t : ℝ) :
    costaSquareCapSectorPoint 3 t + Complex.I = costaSquareCapSectorPoint 1 (-t) := by
  rw [costaSquareCapSectorPoint_bottom, costaSquareCapSectorPoint_top]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem costaSquareCapSectorExtendedRadius_deriv_eq_sectorRadius
    (δ t : ℝ) (hδ : 0 < δ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (costaSquareCapSectorExtendedRadius δ) t =
      deriv costaSquareCapSectorRadius t := by
  have hfun : costaSquareCapSectorExtendedRadius δ =ᶠ[nhds t]
      costaSquareCapSectorRadius := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact costaSquareCapSectorExtendedRadius_eq_sectorRadius δ x hδ
      (Set.Ioo_subset_Icc_self hx)
  have hext := costaSquareCapSectorExtendedRadius_hasDerivAt δ t
  have hrad := costaSquareCapSectorRadius_hasDerivAt t
  have hrad' := hrad.congr_of_eventuallyEq hfun
  exact (hext.unique hrad').trans hrad.deriv.symm

theorem costaSquareCapSectorPoint_right_hasDerivAt (t : ℝ) :
    HasDerivAt (costaSquareCapSectorPoint 0) (Complex.I / 2) t := by
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    (hasDerivAt_id t).ofReal_comp
  have hhalf := hid.div_const (2 : ℂ)
  have hsum := (hhalf.mul_const Complex.I).const_add (1 / 2 : ℂ)
  have hfun : (fun x : ℝ => costaSquareCapSectorPoint 0 x) =ᶠ[nhds t]
      (fun x => (1 / 2 : ℂ) + (x / 2 : ℂ) * Complex.I) := by
    filter_upwards [] with x
    exact costaSquareCapSectorPoint_right x
  have h := hsum.congr_of_eventuallyEq hfun
  have hderiv : (1 / 2 : ℂ) * Complex.I = Complex.I / 2 := by ring
  rw [← hderiv]
  exact h

theorem costaSquareCapSectorPoint_top_hasDerivAt (t : ℝ) :
    HasDerivAt (costaSquareCapSectorPoint 1) (-1 / 2 : ℂ) t := by
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    (hasDerivAt_id t).ofReal_comp
  have hhalf := hid.div_const (2 : ℂ)
  have hsum := hhalf.neg.add_const ((1 / 2 : ℂ) * Complex.I)
  have hfun : (fun x : ℝ => costaSquareCapSectorPoint 1 x) =ᶠ[nhds t]
      (fun x => -(x / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) := by
    filter_upwards [] with x
    exact costaSquareCapSectorPoint_top x
  have h := hsum.congr_of_eventuallyEq hfun
  have hderiv : (-(1 / 2 : ℂ)) = (-1 : ℂ) / 2 := by ring
  rw [← hderiv]
  exact h

theorem costaSquareCapSectorPoint_left_hasDerivAt (t : ℝ) :
    HasDerivAt (costaSquareCapSectorPoint 2) (-Complex.I / 2) t := by
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    (hasDerivAt_id t).ofReal_comp
  have hhalf := hid.div_const (2 : ℂ)
  have hsum := ((hhalf.mul_const Complex.I).neg).const_add (-1 / 2 : ℂ)
  have hfun : (fun x : ℝ => costaSquareCapSectorPoint 2 x) =ᶠ[nhds t]
      (fun x => (-1 / 2 : ℂ) + (-(fun y : ℝ => (y : ℂ) / 2 * Complex.I)) x) := by
    filter_upwards [] with x
    rw [costaSquareCapSectorPoint_left]
    simp [sub_eq_add_neg]
    norm_num
  have h : HasDerivAt (fun x : ℝ => costaSquareCapSectorPoint 2 x)
      (-(1 / 2 * Complex.I)) t :=
    hsum.congr_of_eventuallyEq
      (f₁ := fun x : ℝ => costaSquareCapSectorPoint 2 x) hfun
  have hderiv : (-(1 / 2 * Complex.I)) = -Complex.I / 2 := by ring
  rw [← hderiv]
  exact h

theorem costaSquareCapSectorPoint_bottom_hasDerivAt (t : ℝ) :
    HasDerivAt (costaSquareCapSectorPoint 3) (1 / 2 : ℂ) t := by
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    (hasDerivAt_id t).ofReal_comp
  have hhalf := hid.div_const (2 : ℂ)
  have hsum := hhalf.add_const (-((1 / 2 : ℂ) * Complex.I))
  have hfun : (fun x : ℝ => costaSquareCapSectorPoint 3 x) =ᶠ[nhds t]
      (fun x => (x / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I) := by
    filter_upwards [] with x
    exact costaSquareCapSectorPoint_bottom x
  exact hsum.congr_of_eventuallyEq hfun

theorem costaComplex_polarConormalAlgebra (r θrate rrate : ℝ) (d : ℂ) :
    (r * θrate) • d - rrate • (Complex.I * d) =
      -Complex.I * (rrate • d + (r * θrate) • (Complex.I * d)) := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.real_smul] <;> ring

theorem costaSquareCapSectorPoint_polar_hasDerivAt (j : Fin 4) (t : ℝ) :
    HasDerivAt (fun x : ℝ => costaSquareCapSectorPoint j x)
      (costaSquareCapSectorRadius t •
          (deriv (costaSquareCapSectorAngle j) t •
            ((Complex.I : ℂ) • costaPolarUnitDirection
              (costaSquareCapSectorAngle j t))) +
        deriv costaSquareCapSectorRadius t •
          costaPolarUnitDirection (costaSquareCapSectorAngle j t)) t := by
  have hangle := costaSquareCapSectorAngle_hasDerivAt j t
  have hdir := costaPolarUnitDirection_hasDerivAt
    (costaSquareCapSectorAngle j t)
  have hcomp := hdir.scomp t hangle
  have hrad := costaSquareCapSectorRadius_hasDerivAt t
  have hsmul := hrad.smul hcomp
  have hAddComm : Complex.addCommGroup =
      Complex.instNormedAddCommGroup.toAddCommGroup := by
    ext x y
    rfl
  convert hsmul using 1 <;> try first
    | rfl
    | exact hAddComm
    | exact hAddComm.symm
  simp only [Function.comp_def, hangle.deriv, hrad.deriv]

theorem costaPolarConormal_of_chartDerivative
    (r θrate rrate : ℝ) (d tangent : ℂ)
    (hderiv : r • (θrate • ((Complex.I : ℂ) • d)) + rrate • d = tangent) :
    (r * θrate) • d - rrate • ((Complex.I : ℂ) • d) =
      -Complex.I * tangent := by
  have hnormal : r • (θrate • ((Complex.I : ℂ) • d)) + rrate • d =
      rrate • d + (r * θrate) • ((Complex.I : ℂ) • d) := by
    rw [add_comm, smul_smul]
  calc
    (r * θrate) • d - rrate • ((Complex.I : ℂ) • d) =
        -Complex.I * (rrate • d + (r * θrate) • ((Complex.I : ℂ) • d)) :=
      costaComplex_polarConormalAlgebra r θrate rrate d
    _ = -Complex.I * (r • (θrate • ((Complex.I : ℂ) • d)) + rrate • d) := by
      rw [← hnormal]
    _ = -Complex.I * tangent := by rw [hderiv]

theorem costaSquareCapSector_rightConormal (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 0) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 0 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 0 t)) =
      -Complex.I * deriv (costaSquareCapSectorPoint 0) t := by
  have hp := costaSquareCapSectorPoint_polar_hasDerivAt 0 t
  have hs := costaSquareCapSectorPoint_right_hasDerivAt t
  have heq := hp.unique hs
  have h := costaPolarConormal_of_chartDerivative
    (costaSquareCapSectorRadius t) (deriv (costaSquareCapSectorAngle 0) t)
    (deriv costaSquareCapSectorRadius t)
    (costaPolarUnitDirection (costaSquareCapSectorAngle 0 t))
    (Complex.I / 2) heq
  rw [hs.deriv]
  exact h

theorem costaSquareCapSector_topConormal (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 1) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 1 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 1 t)) =
      -Complex.I * deriv (costaSquareCapSectorPoint 1) t := by
  have hp := costaSquareCapSectorPoint_polar_hasDerivAt 1 t
  have hs := costaSquareCapSectorPoint_top_hasDerivAt t
  have heq := hp.unique hs
  have h := costaPolarConormal_of_chartDerivative
    (costaSquareCapSectorRadius t) (deriv (costaSquareCapSectorAngle 1) t)
    (deriv costaSquareCapSectorRadius t)
    (costaPolarUnitDirection (costaSquareCapSectorAngle 1 t))
    (-1 / 2 : ℂ) heq
  rw [hs.deriv]
  exact h

theorem costaSquareCapSector_leftConormal (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 2) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 2 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 2 t)) =
      -Complex.I * deriv (costaSquareCapSectorPoint 2) t := by
  have hp := costaSquareCapSectorPoint_polar_hasDerivAt 2 t
  have hs := costaSquareCapSectorPoint_left_hasDerivAt t
  have heq := hp.unique hs
  have h := costaPolarConormal_of_chartDerivative
    (costaSquareCapSectorRadius t) (deriv (costaSquareCapSectorAngle 2) t)
    (deriv costaSquareCapSectorRadius t)
    (costaPolarUnitDirection (costaSquareCapSectorAngle 2 t))
    (-Complex.I / 2) heq
  rw [hs.deriv]
  exact h

theorem costaSquareCapSector_bottomConormal (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 3) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 3 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 3 t)) =
      -Complex.I * deriv (costaSquareCapSectorPoint 3) t := by
  have hp := costaSquareCapSectorPoint_polar_hasDerivAt 3 t
  have hs := costaSquareCapSectorPoint_bottom_hasDerivAt t
  have heq := hp.unique hs
  have h := costaPolarConormal_of_chartDerivative
    (costaSquareCapSectorRadius t) (deriv (costaSquareCapSectorAngle 3) t)
    (deriv costaSquareCapSectorRadius t)
    (costaPolarUnitDirection (costaSquareCapSectorAngle 3 t))
    (1 / 2 : ℂ) heq
  rw [hs.deriv]
  exact h

theorem costaSquareCapSector_rightConormal_value (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 0) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 0 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 0 t)) = (1 / 2 : ℂ) := by
  rw [costaSquareCapSector_rightConormal,
    costaSquareCapSectorPoint_right_hasDerivAt t |>.deriv]
  rw [← mul_div_assoc]
  norm_num [Complex.I_mul_I]

theorem costaSquareCapSector_topConormal_value (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 1) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 1 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 1 t)) = (Complex.I / 2) := by
  rw [costaSquareCapSector_topConormal,
    costaSquareCapSectorPoint_top_hasDerivAt t |>.deriv]
  norm_num [Complex.I_mul_I, div_eq_mul_inv]

theorem costaSquareCapSector_leftConormal_value (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 2) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 2 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 2 t)) = (-1 / 2 : ℂ) := by
  rw [costaSquareCapSector_leftConormal,
    costaSquareCapSectorPoint_left_hasDerivAt t |>.deriv]
  rw [← mul_div_assoc]
  norm_num [Complex.I_mul_I]

theorem costaSquareCapSector_bottomConormal_value (t : ℝ) :
    (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle 3) t) •
        costaPolarUnitDirection (costaSquareCapSectorAngle 3 t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle 3 t)) = (-Complex.I / 2) := by
  rw [costaSquareCapSector_bottomConormal,
    costaSquareCapSectorPoint_bottom_hasDerivAt t |>.deriv]
  norm_num [Complex.I_mul_I, div_eq_mul_inv]

def costaPhysicalHoleSquareCellValueLift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℂ → ℝ :=
  openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)

def costaPhysicalHoleSquareCellGradientLift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ℂ → (ℂ →L[ℝ] ℝ) :=
  openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u.val.2.1

def costaPhysicalHoleSquareSectorOuterEdgeDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4) (t : ℝ) : ℝ :=
  costaSquareCapSectorExtendedRadius δ t *
      costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
        (t, costaSquareCapSectorExtendedRadius δ t) -
    deriv (costaSquareCapSectorExtendedRadius δ) t *
      costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
        (t, costaSquareCapSectorExtendedRadius δ t)

def costaPhysicalHoleSquareSectorOuterEdgeFlux
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4) : ℝ :=
  ∫ t in (-1 : ℝ)..1,
    costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ j t

theorem costaPhysicalHoleSquareCellValueLift_eq_carrier
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareCellValueLift hHM ε hε α u q.val =
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u
        (costaPhysicalHoleInteriorReading ε q) := by
  change openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      q.val = _
  rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) q]
  rfl

theorem costaPhysicalHoleSquareCellGradientLift_eq_carrier
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareCellGradientLift hHM ε hε α u q.val =
      u.val.2.1 (costaPhysicalHoleInteriorReading ε q) := by
  change openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1 q.val = _
  rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u.val.2.1 q]

theorem costaPhysicalHoleSquareSector_outerEdgeDensity_eq_conormal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ) (j : Fin 4) (t : ℝ)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hz : omega + costaSquareCapSectorPoint j t ∈ costaPhysicalHoleInteriorLift ε) :
    costaSquareCapSectorExtendedRadius δ t *
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
          (t, costaSquareCapSectorExtendedRadius δ t) -
      deriv (costaSquareCapSectorExtendedRadius δ) t *
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
          (t, costaSquareCapSectorExtendedRadius δ t) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α v
          (omega + costaSquareCapSectorPoint j t) *
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
          (omega + costaSquareCapSectorPoint j t)
          ((costaSquareCapSectorRadius t *
              deriv (costaSquareCapSectorAngle j) t) •
              costaPolarUnitDirection (costaSquareCapSectorAngle j t) -
            deriv costaSquareCapSectorRadius t •
              ((Complex.I : ℂ) • costaPolarUnitDirection
                (costaSquareCapSectorAngle j t))) := by
  have houter := costaSquareCapSectorExtendedRadius_eq_sectorRadius δ t hδ
    (Set.Ioo_subset_Icc_self ht)
  have houter' := costaSquareCapSectorExtendedRadius_deriv_eq_sectorRadius δ t hδ ht
  let q : costaPhysicalHoleInteriorLift ε :=
    ⟨omega + costaSquareCapSectorPoint j t, hz⟩
  have hcoord : q.val = omega + costaSquareCapSectorRadius t •
      costaPolarUnitDirection (costaSquareCapSectorAngle j t) := by
    rfl
  have hfields := costaPhysicalHolePolarGreenFluxFields_eq_carrier
    hHM ε hε α u v q (costaSquareCapSectorRadius t)
      (costaSquareCapSectorAngle j t) hcoord
  have hvalue := costaPhysicalHoleSquareCellValueLift_eq_carrier
    hHM ε hε α v q
  have hgradient := costaPhysicalHoleSquareCellGradientLift_eq_carrier
    hHM ε hε α u q
  have hradial : costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
      (t, costaSquareCapSectorExtendedRadius δ t) =
      deriv (costaSquareCapSectorAngle j) t *
        (costaPhysicalHoleSquareCellValueLift hHM ε hε α v q.val *
          costaPhysicalHoleSquareCellGradientLift hHM ε hε α u q.val
            (costaPolarUnitDirection (costaSquareCapSectorAngle j t))) := by
    rw [costaPhysicalHoleSquareSectorRadialFluxField, houter, hfields.1,
      ← hvalue, ← hgradient]
  have hang : costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v j
      (t, costaSquareCapSectorExtendedRadius δ t) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α v q.val *
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u q.val
          ((Complex.I : ℂ) • costaPolarUnitDirection
            (costaSquareCapSectorAngle j t)) := by
    rw [costaPhysicalHoleSquareSectorAngularFluxField, houter, hfields.2,
      ← hvalue, ← hgradient]
  rw [hradial, hang, houter, houter']
  dsimp [q]
  change
    costaSquareCapSectorRadius t *
        (deriv (costaSquareCapSectorAngle j) t *
          (costaPhysicalHoleSquareCellValueLift hHM ε hε α v
            (omega + costaSquareCapSectorPoint j t) *
            costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
              (omega + costaSquareCapSectorPoint j t)
              (costaPolarUnitDirection (costaSquareCapSectorAngle j t)))) -
      deriv costaSquareCapSectorRadius t *
        (costaPhysicalHoleSquareCellValueLift hHM ε hε α v
          (omega + costaSquareCapSectorPoint j t) *
          costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
            (omega + costaSquareCapSectorPoint j t)
            ((Complex.I : ℂ) • costaPolarUnitDirection
              (costaSquareCapSectorAngle j t))) =
    costaPhysicalHoleSquareCellValueLift hHM ε hε α v
      (omega + costaSquareCapSectorPoint j t) *
      costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint j t)
        ((costaSquareCapSectorRadius t *
            deriv (costaSquareCapSectorAngle j) t) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) -
          deriv costaSquareCapSectorRadius t •
            ((Complex.I : ℂ) • costaPolarUnitDirection
              (costaSquareCapSectorAngle j t)))
  let g := costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
    (omega + costaSquareCapSectorPoint j t)
  let c := costaPhysicalHoleSquareCellValueLift hHM ε hε α v
    (omega + costaSquareCapSectorPoint j t)
  change
    costaSquareCapSectorRadius t *
        (deriv (costaSquareCapSectorAngle j) t *
          (c * g (costaPolarUnitDirection (costaSquareCapSectorAngle j t)))) -
      deriv costaSquareCapSectorRadius t *
        (c * g ((Complex.I : ℂ) •
          costaPolarUnitDirection (costaSquareCapSectorAngle j t))) =
      c * g ((costaSquareCapSectorRadius t *
          deriv (costaSquareCapSectorAngle j) t) •
          costaPolarUnitDirection (costaSquareCapSectorAngle j t) -
        deriv costaSquareCapSectorRadius t •
          ((Complex.I : ℂ) • costaPolarUnitDirection
            (costaSquareCapSectorAngle j t)))
  have hA : g ((costaSquareCapSectorRadius t *
      deriv (costaSquareCapSectorAngle j) t) •
      costaPolarUnitDirection (costaSquareCapSectorAngle j t)) =
      (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle j) t) *
        g (costaPolarUnitDirection (costaSquareCapSectorAngle j t)) := by
    simpa only [smul_eq_mul] using
      (ContinuousLinearMap.map_smul g
        (costaSquareCapSectorRadius t * deriv (costaSquareCapSectorAngle j) t)
        (costaPolarUnitDirection (costaSquareCapSectorAngle j t)))
  have hB : g (deriv costaSquareCapSectorRadius t •
      ((Complex.I : ℂ) • costaPolarUnitDirection
        (costaSquareCapSectorAngle j t))) =
      deriv costaSquareCapSectorRadius t *
        g ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle j t)) := by
    simpa only [smul_eq_mul] using
      (ContinuousLinearMap.map_smul g (deriv costaSquareCapSectorRadius t)
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle j t)))
  have hlin : g ((costaSquareCapSectorRadius t *
      deriv (costaSquareCapSectorAngle j) t) •
      costaPolarUnitDirection (costaSquareCapSectorAngle j t) -
      deriv costaSquareCapSectorRadius t •
        ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle j t))) =
      (costaSquareCapSectorRadius t *
        deriv (costaSquareCapSectorAngle j) t) *
        g (costaPolarUnitDirection (costaSquareCapSectorAngle j t)) -
      deriv costaSquareCapSectorRadius t *
        g ((Complex.I : ℂ) • costaPolarUnitDirection
          (costaSquareCapSectorAngle j t)) := by
    rw [ContinuousLinearMap.map_sub, hA, hB]
  calc
    costaSquareCapSectorRadius t *
        (deriv (costaSquareCapSectorAngle j) t *
          (c * g (costaPolarUnitDirection (costaSquareCapSectorAngle j t)))) -
      deriv costaSquareCapSectorRadius t *
        (c * g ((Complex.I : ℂ) •
          costaPolarUnitDirection (costaSquareCapSectorAngle j t))) =
      c * ((costaSquareCapSectorRadius t *
          deriv (costaSquareCapSectorAngle j) t) *
          g (costaPolarUnitDirection (costaSquareCapSectorAngle j t)) -
        deriv costaSquareCapSectorRadius t *
          g ((Complex.I : ℂ) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t))) := by ring
    _ = c * g ((costaSquareCapSectorRadius t *
          deriv (costaSquareCapSectorAngle j) t) •
          costaPolarUnitDirection (costaSquareCapSectorAngle j t) -
        deriv costaSquareCapSectorRadius t •
          ((Complex.I : ℂ) • costaPolarUnitDirection
            (costaSquareCapSectorAngle j t))) := by rw [← hlin]

theorem costaPhysicalHoleSquareSector_rightEdgeDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hz : omega + costaSquareCapSectorPoint 0 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaSquareCapSectorExtendedRadius δ t *
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 0
          (t, costaSquareCapSectorExtendedRadius δ t) -
      deriv (costaSquareCapSectorExtendedRadius δ) t *
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v 0
          (t, costaSquareCapSectorExtendedRadius δ t) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α v
          (omega + costaSquareCapSectorPoint 0 t) *
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
          (omega + costaSquareCapSectorPoint 0 t) (1 / 2 : ℂ) := by
  have h := costaPhysicalHoleSquareSector_outerEdgeDensity_eq_conormal
    hHM ε hε α u v δ hδ 0 t ht hz
  rw [costaSquareCapSector_rightConormal_value] at h
  exact h

theorem costaPhysicalHoleSquareSector_topEdgeDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hz : omega + costaSquareCapSectorPoint 1 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaSquareCapSectorExtendedRadius δ t *
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 1
          (t, costaSquareCapSectorExtendedRadius δ t) -
      deriv (costaSquareCapSectorExtendedRadius δ) t *
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v 1
          (t, costaSquareCapSectorExtendedRadius δ t) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α v
          (omega + costaSquareCapSectorPoint 1 t) *
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
          (omega + costaSquareCapSectorPoint 1 t) (Complex.I / 2) := by
  have h := costaPhysicalHoleSquareSector_outerEdgeDensity_eq_conormal
    hHM ε hε α u v δ hδ 1 t ht hz
  rw [costaSquareCapSector_topConormal_value] at h
  exact h

theorem costaPhysicalHoleSquareSector_leftEdgeDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hz : omega + costaSquareCapSectorPoint 2 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaSquareCapSectorExtendedRadius δ t *
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 2
          (t, costaSquareCapSectorExtendedRadius δ t) -
      deriv (costaSquareCapSectorExtendedRadius δ) t *
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v 2
          (t, costaSquareCapSectorExtendedRadius δ t) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α v
          (omega + costaSquareCapSectorPoint 2 t) *
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
          (omega + costaSquareCapSectorPoint 2 t) (-1 / 2 : ℂ) := by
  have h := costaPhysicalHoleSquareSector_outerEdgeDensity_eq_conormal
    hHM ε hε α u v δ hδ 2 t ht hz
  rw [costaSquareCapSector_leftConormal_value] at h
  exact h

theorem costaPhysicalHoleSquareSector_bottomEdgeDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hz : omega + costaSquareCapSectorPoint 3 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaSquareCapSectorExtendedRadius δ t *
        costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 3
          (t, costaSquareCapSectorExtendedRadius δ t) -
      deriv (costaSquareCapSectorExtendedRadius δ) t *
        costaPhysicalHoleSquareSectorAngularFluxField hHM ε hε α u v 3
          (t, costaSquareCapSectorExtendedRadius δ t) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α v
          (omega + costaSquareCapSectorPoint 3 t) *
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
          (omega + costaSquareCapSectorPoint 3 t) (-Complex.I / 2) := by
  have h := costaPhysicalHoleSquareSector_outerEdgeDensity_eq_conormal
    hHM ε hε α u v δ hδ 3 t ht hz
  rw [costaSquareCapSector_bottomConormal_value] at h
  exact h

theorem costaPhysicalHoleSquareCellValueLift_period
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : ℂ) (hz : z ∈ costaPhysicalHoleInteriorLift ε) (l : squareLattice) :
    costaPhysicalHoleSquareCellValueLift hHM ε hε α u (z + l) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α u z := by
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  have hz' : z + l ∈ S := by
    change costaTorusProjection (z + (l : ℂ)) ∈
      interior (costaPhysicalHoleDomain ε)
    rw [costaTorusProjection_add_period]
    exact hz
  change openLiftReading S π f (z + l) = openLiftReading S π f z
  rw [openLiftReading_mem S π f ⟨z + l, hz'⟩,
    openLiftReading_mem S π f ⟨z, hz⟩]
  simp [S, π, costaPhysicalHoleInteriorReading, costaTorusProjection_add_period]

theorem costaPhysicalHoleSquareCellGradientLift_period
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (z : ℂ) (hz : z ∈ costaPhysicalHoleInteriorLift ε) (l : squareLattice) :
    costaPhysicalHoleSquareCellGradientLift hHM ε hε α u (z + l) =
      costaPhysicalHoleSquareCellGradientLift hHM ε hε α u z := by
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let f := u.val.2.1
  have hz' : z + l ∈ S := by
    change costaTorusProjection (z + (l : ℂ)) ∈
      interior (costaPhysicalHoleDomain ε)
    rw [costaTorusProjection_add_period]
    exact hz
  change openLiftReading S π f (z + l) = openLiftReading S π f z
  rw [openLiftReading_mem S π f ⟨z + l, hz'⟩,
    openLiftReading_mem S π f ⟨z, hz⟩]
  simp [S, π, costaPhysicalHoleInteriorReading, costaTorusProjection_add_period]

theorem costaPhysicalHoleSquareCellValueLift_leftRight_trace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t : ℝ)
    (hz : omega + costaSquareCapSectorPoint 2 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 0 (-t)) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 2 t) := by
  have hp : (omega + costaSquareCapSectorPoint 2 t) + 1 =
      omega + costaSquareCapSectorPoint 0 (-t) := by
    calc
      (omega + costaSquareCapSectorPoint 2 t) + 1 =
          omega + (costaSquareCapSectorPoint 2 t + 1) := by rw [add_assoc]
      _ = omega + costaSquareCapSectorPoint 0 (-t) := by
        rw [costaSquareCapSectorPoint_left_period_shift]
  calc
    costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 0 (-t)) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        ((omega + costaSquareCapSectorPoint 2 t) + 1) := by rw [hp]
    _ = costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 2 t) :=
      costaPhysicalHoleSquareCellValueLift_period hHM ε hε α u
        (omega + costaSquareCapSectorPoint 2 t) hz
        ⟨1, squarePeriods.ω₁_mem_lattice⟩

theorem costaPhysicalHoleSquareCellGradientLift_leftRight_trace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t : ℝ)
    (hz : omega + costaSquareCapSectorPoint 2 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 0 (-t)) =
      costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 2 t) := by
  have hp : (omega + costaSquareCapSectorPoint 2 t) + 1 =
      omega + costaSquareCapSectorPoint 0 (-t) := by
    calc
      (omega + costaSquareCapSectorPoint 2 t) + 1 =
          omega + (costaSquareCapSectorPoint 2 t + 1) := by rw [add_assoc]
      _ = omega + costaSquareCapSectorPoint 0 (-t) := by
        rw [costaSquareCapSectorPoint_left_period_shift]
  calc
    costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 0 (-t)) =
      costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        ((omega + costaSquareCapSectorPoint 2 t) + 1) := by rw [hp]
    _ = costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 2 t) :=
      costaPhysicalHoleSquareCellGradientLift_period hHM ε hε α u
        (omega + costaSquareCapSectorPoint 2 t) hz
        ⟨1, squarePeriods.ω₁_mem_lattice⟩

theorem costaPhysicalHoleSquareCellValueLift_bottomTop_trace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t : ℝ)
    (hz : omega + costaSquareCapSectorPoint 3 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 1 (-t)) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 3 t) := by
  have hp : (omega + costaSquareCapSectorPoint 3 t) + Complex.I =
      omega + costaSquareCapSectorPoint 1 (-t) := by
    calc
      (omega + costaSquareCapSectorPoint 3 t) + Complex.I =
          omega + (costaSquareCapSectorPoint 3 t + Complex.I) := by rw [add_assoc]
      _ = omega + costaSquareCapSectorPoint 1 (-t) := by
        rw [costaSquareCapSectorPoint_bottom_period_shift]
  calc
    costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 1 (-t)) =
      costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        ((omega + costaSquareCapSectorPoint 3 t) + Complex.I) := by rw [hp]
    _ = costaPhysicalHoleSquareCellValueLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 3 t) :=
      costaPhysicalHoleSquareCellValueLift_period hHM ε hε α u
        (omega + costaSquareCapSectorPoint 3 t) hz
        ⟨Complex.I, squarePeriods.ω₂_mem_lattice⟩

theorem costaPhysicalHoleSquareCellGradientLift_bottomTop_trace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (t : ℝ)
    (hz : omega + costaSquareCapSectorPoint 3 t ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 1 (-t)) =
      costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 3 t) := by
  have hp : (omega + costaSquareCapSectorPoint 3 t) + Complex.I =
      omega + costaSquareCapSectorPoint 1 (-t) := by
    calc
      (omega + costaSquareCapSectorPoint 3 t) + Complex.I =
          omega + (costaSquareCapSectorPoint 3 t + Complex.I) := by rw [add_assoc]
      _ = omega + costaSquareCapSectorPoint 1 (-t) := by
        rw [costaSquareCapSectorPoint_bottom_period_shift]
  calc
    costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 1 (-t)) =
      costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        ((omega + costaSquareCapSectorPoint 3 t) + Complex.I) := by rw [hp]
    _ = costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 3 t) :=
      costaPhysicalHoleSquareCellGradientLift_period hHM ε hε α u
        (omega + costaSquareCapSectorPoint 3 t) hz
        ⟨Complex.I, squarePeriods.ω₂_mem_lattice⟩

theorem costaPhysicalHole_squareCapSector_outerPoint_mem
    (ε : ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hDomain : ∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε)
    (j : Fin 4) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    omega + costaSquareCapSectorPoint j t ∈ costaPhysicalHoleInteriorLift ε := by
  have h := hDomain j t ⟨1, by norm_num⟩
  have hrad := costaSquareCapSectorExtendedRadius_eq_sectorRadius δ t hδ ht
  have hscale : (1 / 3 : ℝ) + 1 *
      (costaSquareCapSectorExtendedRadius δ t - 1 / 3) =
      costaSquareCapSectorExtendedRadius δ t := by ring
  rw [hscale, hrad] at h
  simpa [costaSquareCapSectorPoint] using h

theorem costaPhysicalHoleSquareCell_rightLeftOuterEdges_cancel
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ)
    (hDomain : ∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 0 +
      costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 2 = 0 := by
  let f : ℝ → ℝ :=
    costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ 0
  let g : ℝ → ℝ :=
    costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ 2
  have hpoint : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g t = -f (-t) := by
    intro t ht
    have htneg : -t ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> rcases ht with ⟨hl, hu⟩ <;> dsimp at * <;> linarith
    have hzleft := costaPhysicalHole_squareCapSector_outerPoint_mem
      ε δ hδ hDomain 2 t (Set.Ioo_subset_Icc_self ht)
    have hzright := costaPhysicalHole_squareCapSector_outerPoint_mem
      ε δ hδ hDomain 0 (-t) (Set.Ioo_subset_Icc_self htneg)
    have hleft := costaPhysicalHoleSquareSector_leftEdgeDensity
      hHM ε hε α u v δ hδ t ht hzleft
    have hright := costaPhysicalHoleSquareSector_rightEdgeDensity
      hHM ε hε α u v δ hδ (-t) htneg hzright
    have hv := costaPhysicalHoleSquareCellValueLift_leftRight_trace
      hHM ε hε α v t hzleft
    have hg := costaPhysicalHoleSquareCellGradientLift_leftRight_trace
      hHM ε hε α u t hzleft
    have hneg : costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 2 t) (-1 / 2 : ℂ) =
        -costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
          (omega + costaSquareCapSectorPoint 2 t) (1 / 2 : ℂ) := by
      calc
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
            (omega + costaSquareCapSectorPoint 2 t) (-1 / 2 : ℂ) =
          costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
            (omega + costaSquareCapSectorPoint 2 t) (-(1 / 2 : ℂ)) := by
              congr 1
              ring
        _ = -costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
            (omega + costaSquareCapSectorPoint 2 t) (1 / 2 : ℂ) := by
              rw [map_neg]
    change g t = -f (-t)
    simp only [f, g, costaPhysicalHoleSquareSectorOuterEdgeDensity]
    rw [hleft, hright, hv, hg, hneg]
    ring
  have hIoo : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1),
      g t = -f (-t) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    exact hpoint t ht
  have hset : Set.Ioo (-1 : ℝ) 1 =ᵐ[MeasureTheory.volume] Set.Ioc (-1 : ℝ) 1 :=
    MeasureTheory.Ioo_ae_eq_Ioc
  have hIoc : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1),
      g t = -f (-t) :=
    MeasureTheory.ae_restrict_of_ae_eq_of_ae_restrict hset hIoo
  have hglobal : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc (-1 : ℝ) 1 →
      g t = -f (-t) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).1 hIoc
  have hglobal' : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Ioc (1 : ℝ) (-1) → g t = -f (-t) := by
    filter_upwards [] with t ht
    rcases ht with ⟨hlt, hle⟩
    linarith
  change (∫ t in (-1 : ℝ)..1, f t) + (∫ t in (-1 : ℝ)..1, g t) = 0
  have hInt : (∫ t in (-1 : ℝ)..1, g t) =
      ∫ t in (-1 : ℝ)..1, -f (-t) :=
    intervalIntegral.integral_congr_ae' hglobal hglobal'
  rw [hInt, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg]
  norm_num

theorem costaPhysicalHoleSquareCell_topBottomOuterEdges_cancel
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ)
    (hDomain : ∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 1 +
      costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 3 = 0 := by
  let f : ℝ → ℝ :=
    costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ 1
  let g : ℝ → ℝ :=
    costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ 3
  have hpoint : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g t = -f (-t) := by
    intro t ht
    have htneg : -t ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> rcases ht with ⟨hl, hu⟩ <;> dsimp at * <;> linarith
    have hzbottom := costaPhysicalHole_squareCapSector_outerPoint_mem
      ε δ hδ hDomain 3 t (Set.Ioo_subset_Icc_self ht)
    have hztop := costaPhysicalHole_squareCapSector_outerPoint_mem
      ε δ hδ hDomain 1 (-t) (Set.Ioo_subset_Icc_self htneg)
    have hbottom := costaPhysicalHoleSquareSector_bottomEdgeDensity
      hHM ε hε α u v δ hδ t ht hzbottom
    have htop := costaPhysicalHoleSquareSector_topEdgeDensity
      hHM ε hε α u v δ hδ (-t) htneg hztop
    have hv := costaPhysicalHoleSquareCellValueLift_bottomTop_trace
      hHM ε hε α v t hzbottom
    have hg := costaPhysicalHoleSquareCellGradientLift_bottomTop_trace
      hHM ε hε α u t hzbottom
    have hneg : costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
        (omega + costaSquareCapSectorPoint 3 t) (-Complex.I / 2) =
        -costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
          (omega + costaSquareCapSectorPoint 3 t) (Complex.I / 2) := by
      calc
        costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
            (omega + costaSquareCapSectorPoint 3 t) (-Complex.I / 2) =
          costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
            (omega + costaSquareCapSectorPoint 3 t) (-(Complex.I / 2)) := by
              congr 1
              ring
        _ = -costaPhysicalHoleSquareCellGradientLift hHM ε hε α u
            (omega + costaSquareCapSectorPoint 3 t) (Complex.I / 2) := by
              rw [map_neg]
    change g t = -f (-t)
    simp only [f, g, costaPhysicalHoleSquareSectorOuterEdgeDensity]
    rw [hbottom, htop, hv, hg, hneg]
    ring
  have hIoo : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1),
      g t = -f (-t) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    exact hpoint t ht
  have hset : Set.Ioo (-1 : ℝ) 1 =ᵐ[MeasureTheory.volume] Set.Ioc (-1 : ℝ) 1 :=
    MeasureTheory.Ioo_ae_eq_Ioc
  have hIoc : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1),
      g t = -f (-t) :=
    MeasureTheory.ae_restrict_of_ae_eq_of_ae_restrict hset hIoo
  have hglobal : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc (-1 : ℝ) 1 →
      g t = -f (-t) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).1 hIoc
  have hglobal' : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Ioc (1 : ℝ) (-1) → g t = -f (-t) := by
    filter_upwards [] with t ht
    rcases ht with ⟨hlt, hle⟩
    linarith
  change (∫ t in (-1 : ℝ)..1, f t) + (∫ t in (-1 : ℝ)..1, g t) = 0
  have hInt : (∫ t in (-1 : ℝ)..1, g t) =
      ∫ t in (-1 : ℝ)..1, -f (-t) :=
    intervalIntegral.integral_congr_ae' hglobal hglobal'
  rw [hInt, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg]
  norm_num

/-- The actual polar radial Green field is periodic in its angular variable.
This follows from periodicity of the Costa polar direction in both the lifted
source value and the real-linear gradient pairing. -/
theorem costaPhysicalHolePolarRadialFluxField_period
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (θ r : ℝ) :
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
        (θ + 2 * Real.pi, r) =
      costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) := by
  simp [costaPhysicalHolePolarRadialFluxField, costaPolarUnitDirection_period]

theorem costaPhysicalHoleSquareCell_innerCircleFlux_sector
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4)
    (hDomain : ∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    (∫ t in (-1 : ℝ)..1,
      (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
        hHM ε hε α u v j (t, 1 / 3)) =
      ∫ θ in costaSquareCapSectorAngle j (-1)..
        costaSquareCapSectorAngle j 1,
          (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField
            hHM ε hε α u v (θ, 1 / 3) ∧
    IntervalIntegrable
      (fun θ => (1 / 3 : ℝ) *
        costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, 1 / 3))
      MeasureTheory.volume
      (costaSquareCapSectorAngle j (-1))
      (costaSquareCapSectorAngle j 1) := by
  let P : ℝ × ℝ → ℝ := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let g : ℝ → ℝ := fun θ => (1 / 3 : ℝ) * P (θ, 1 / 3)
  let f : ℝ → ℝ := costaSquareCapSectorAngle j
  let zero : unitInterval := ⟨0, by norm_num⟩
  have hfcont : Continuous f := by
    simpa [f] using (costaSquareCapSectorAngle_contDiff j).continuous
  have hfstrict : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro x
    rw [show deriv f x = 1 / (1 + x ^ 2) by
      simpa [f] using costaSquareCapSectorAngle_deriv_eq j x]
    positivity
  have himage : f '' Set.Icc (-1 : ℝ) 1 = Set.Icc (f (-1)) (f 1) :=
    hfcont.image_Icc_of_strictMono hfstrict
  have hgcont : ContinuousOn g (f '' Set.Icc (-1 : ℝ) 1) := by
    intro θ hθ
    rcases hθ with ⟨t, ht, rfl⟩
    have hz' := hDomain j t zero
    have hz : omega + (1 / 3 : ℝ) • costaPolarUnitDirection (f t) ∈
        costaPhysicalHoleInteriorLift ε := by
      simpa [zero, f] using hz'
    have hPAt := costaPhysicalHolePolarRadialFluxField_contDiffAt
      hHM ε hε α u v (f t) (1 / 3) hz
    have hcurve : ContinuousAt (fun x : ℝ => (x, (1 / 3 : ℝ))) (f t) :=
      continuousAt_id.prodMk continuousAt_const
    have hPcurve : ContinuousAt (fun x : ℝ => P (x, 1 / 3)) (f t) :=
      ContinuousAt.comp (f := fun x : ℝ => (x, (1 / 3 : ℝ)))
        (g := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
        hPAt.continuousAt hcurve
    have hcontAt : ContinuousAt
        (fun x : ℝ => (1 / 3 : ℝ) * P (x, 1 / 3)) (f t) :=
      continuousAt_const.mul hPcurve
    change ContinuousWithinAt g (f '' Set.Icc (-1 : ℝ) 1) (f t)
    exact hcontAt.continuousWithinAt
  have hderivcont : ContinuousOn (deriv f) (Set.uIcc (-1 : ℝ) 1) := by
    have hglobal : Continuous (deriv f) := by
      simpa [f] using (costaSquareCapSectorAngle_deriv_contDiff j).continuous
    exact hglobal.continuousOn
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt f (deriv f t) t := by
    intro t ht
    have h := costaSquareCapSectorAngle_hasDerivAt j t
    have hderivValue : deriv f t = 1 / (1 + t ^ 2) := by
      simpa [f] using costaSquareCapSectorAngle_deriv_eq j t
    rw [hderivValue]
    simpa [f] using h
  have hgcont' : ContinuousOn g (f '' Set.uIcc (-1 : ℝ) 1) := by
    simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hgcont
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := f) (f' := deriv f) (g := g)
    (a := (-1 : ℝ)) (b := 1) (h := hderiv) (h' := hderivcont) (hg := hgcont')
  have hrewrite :
      (∫ t in (-1 : ℝ)..1,
        (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
          hHM ε hε α u v j (t, 1 / 3)) =
        ∫ t in (-1 : ℝ)..1, g (f t) * deriv f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [g, P, f, costaPhysicalHoleSquareSectorRadialFluxField]
    ring
  have hlt : f (-1) < f 1 := hfstrict (by norm_num : (-1 : ℝ) < 1)
  have hgIcc : ContinuousOn g (Set.Icc (f (-1)) (f 1)) := by
    rw [← himage]
    exact hgcont
  constructor
  · rw [hrewrite]
    exact hsub
  · exact hgIcc.intervalIntegrable_of_Icc hlt.le

/-- Integrating the four true inner-circle sector fluxes gives exactly the
full angular integral on the circle of radius `1/3`. Each chart uses the
actual sector-domain witness to justify continuity before changing variables;
the four resulting intervals concatenate across their shared rays, and the
last-to-first interval is identified by the actual `2*pi` periodicity. -/
theorem costaPhysicalHoleSquareCell_innerCircleFlux_eq_fullCircle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ)
    (hDomain : ∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    (∫ t in (-1 : ℝ)..1,
      (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
        hHM ε hε α u v 0 (t, 1 / 3)) +
    (∫ t in (-1 : ℝ)..1,
      (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
        hHM ε hε α u v 1 (t, 1 / 3)) +
    (∫ t in (-1 : ℝ)..1,
      (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
        hHM ε hε α u v 2 (t, 1 / 3)) +
    (∫ t in (-1 : ℝ)..1,
      (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
        hHM ε hε α u v 3 (t, 1 / 3)) =
      (2 * Real.pi) * (∫ t : unitInterval,
        (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (2 * Real.pi * t.1, 1 / 3)) := by
  let g : ℝ → ℝ := fun θ => (1 / 3 : ℝ) *
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, 1 / 3)
  let I0 := ∫ t in (-1 : ℝ)..1,
    (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 0
      (t, 1 / 3)
  let I1 := ∫ t in (-1 : ℝ)..1,
    (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 1
      (t, 1 / 3)
  let I2 := ∫ t in (-1 : ℝ)..1,
    (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 2
      (t, 1 / 3)
  let I3 := ∫ t in (-1 : ℝ)..1,
    (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v 3
      (t, 1 / 3)
  have hsector (j : Fin 4) :=
    costaPhysicalHoleSquareCell_innerCircleFlux_sector hHM ε hε α u v δ j hDomain
  have hsectorEq (j : Fin 4) :
      (∫ t in (-1 : ℝ)..1,
        (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
          hHM ε hε α u v j (t, 1 / 3)) =
        ∫ θ in costaSquareCapSectorAngle j (-1)..
          costaSquareCapSectorAngle j 1, g θ := by
    simpa [g] using (hsector j).1
  have hsectorInt (j : Fin 4) : IntervalIntegrable g MeasureTheory.volume
      (costaSquareCapSectorAngle j (-1))
      (costaSquareCapSectorAngle j 1) := by
    simpa [g] using (hsector j).2
  have hadj01 : costaSquareCapSectorAngle (0 : Fin 4) 1 =
      costaSquareCapSectorAngle (1 : Fin 4) (-1) := by
    simpa using costaSquareCapSector_adjacentAngle (0 : Fin 3)
  have hadj12 : costaSquareCapSectorAngle (1 : Fin 4) 1 =
      costaSquareCapSectorAngle (2 : Fin 4) (-1) := by
    simpa using costaSquareCapSector_adjacentAngle (1 : Fin 3)
  have hadj23 : costaSquareCapSectorAngle (2 : Fin 4) 1 =
      costaSquareCapSectorAngle (3 : Fin 4) (-1) := by
    simpa using costaSquareCapSector_adjacentAngle (2 : Fin 3)
  have hI1trans : IntervalIntegrable g MeasureTheory.volume
      (costaSquareCapSectorAngle 0 1) (costaSquareCapSectorAngle 1 1) := by
    rw [hadj01]
    exact hsectorInt 1
  have hI01 : IntervalIntegrable g MeasureTheory.volume
      (costaSquareCapSectorAngle 0 (-1)) (costaSquareCapSectorAngle 1 1) :=
    (hsectorInt 0).trans hI1trans
  have h01 : I0 + I1 =
      ∫ θ in costaSquareCapSectorAngle 0 (-1)..
        costaSquareCapSectorAngle 1 1, g θ := by
    dsimp [I0, I1]
    rw [hsectorEq 0]
    have hEq1 :
        (∫ θ in costaSquareCapSectorAngle 1 (-1)..
          costaSquareCapSectorAngle 1 1, g θ) =
        ∫ θ in costaSquareCapSectorAngle 0 1..
          costaSquareCapSectorAngle 1 1, g θ := by
      rw [← hadj01]
    rw [hsectorEq 1, hEq1]
    exact intervalIntegral.integral_add_adjacent_intervals (hsectorInt 0) hI1trans
  have hI2trans : IntervalIntegrable g MeasureTheory.volume
      (costaSquareCapSectorAngle 1 1) (costaSquareCapSectorAngle 2 1) := by
    rw [hadj12]
    exact hsectorInt 2
  have hI012 : IntervalIntegrable g MeasureTheory.volume
      (costaSquareCapSectorAngle 0 (-1)) (costaSquareCapSectorAngle 2 1) :=
    hI01.trans hI2trans
  have h012 : I0 + I1 + I2 =
      ∫ θ in costaSquareCapSectorAngle 0 (-1)..
        costaSquareCapSectorAngle 2 1, g θ := by
    rw [h01]
    have hEq2 :
        (∫ θ in costaSquareCapSectorAngle 2 (-1)..
          costaSquareCapSectorAngle 2 1, g θ) =
        ∫ θ in costaSquareCapSectorAngle 1 1..
          costaSquareCapSectorAngle 2 1, g θ := by
      rw [← hadj12]
    dsimp [I2]
    rw [hsectorEq 2, hEq2]
    exact intervalIntegral.integral_add_adjacent_intervals hI01 hI2trans
  have hI3trans : IntervalIntegrable g MeasureTheory.volume
      (costaSquareCapSectorAngle 2 1) (costaSquareCapSectorAngle 3 1) := by
    rw [hadj23]
    exact hsectorInt 3
  have h0123 : I0 + I1 + I2 + I3 =
      ∫ θ in costaSquareCapSectorAngle 0 (-1)..
        costaSquareCapSectorAngle 3 1, g θ := by
    rw [h012]
    have hEq3 :
        (∫ θ in costaSquareCapSectorAngle 3 (-1)..
          costaSquareCapSectorAngle 3 1, g θ) =
        ∫ θ in costaSquareCapSectorAngle 2 1..
          costaSquareCapSectorAngle 3 1, g θ := by
      rw [← hadj23]
    dsimp [I3]
    rw [hsectorEq 3, hEq3]
    exact intervalIntegral.integral_add_adjacent_intervals hI012 hI3trans
  have hwrap := costaSquareCapSector_wrapAngle
  have hperiod : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp [g]
    rw [costaPhysicalHolePolarRadialFluxField_period]
  have hshift :
      (∫ θ in costaSquareCapSectorAngle 0 (-1)..
          costaSquareCapSectorAngle 0 (-1) + 2 * Real.pi, g θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
    simpa using hperiod.intervalIntegral_add_eq
      (costaSquareCapSectorAngle 0 (-1)) 0
  have hcircle : I0 + I1 + I2 + I3 =
      ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
    calc
      I0 + I1 + I2 + I3 =
          ∫ θ in costaSquareCapSectorAngle 0 (-1)..
            costaSquareCapSectorAngle 3 1, g θ := h0123
      _ = ∫ θ in costaSquareCapSectorAngle 0 (-1)..
            costaSquareCapSectorAngle 0 (-1) + 2 * Real.pi, g θ := by
          rw [hwrap]
      _ = ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := hshift
  have hunit := costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
    (0 : ℝ) (2 * Real.pi) g
  change I0 + I1 + I2 + I3 = _
  rw [hcircle]
  dsimp [g] at hunit ⊢
  simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hunit.symm

theorem costaPhysicalHoleSquareCell_radialPullback_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (j : Fin 4) (radial : ℝ → ℝ) (hradial : Continuous radial)
    (hDomain : ∀ t, omega + radial t •
      costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    Continuous (fun t => costaPhysicalHolePolarRadialFluxField
      hHM ε hε α u v (costaSquareCapSectorAngle j t, radial t)) := by
  let P : ℝ × ℝ → ℝ := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let curve : ℝ → ℝ × ℝ := fun t => (costaSquareCapSectorAngle j t, radial t)
  have hangle : Continuous (costaSquareCapSectorAngle j) :=
    (costaSquareCapSectorAngle_contDiff j).continuous
  have hcurve : Continuous curve := by
    exact hangle.prodMk hradial
  apply continuous_iff_continuousAt.mpr
  intro t
  have hPAt := costaPhysicalHolePolarRadialFluxField_contDiffAt
    hHM ε hε α u v (costaSquareCapSectorAngle j t) (radial t) (hDomain t)
  change ContinuousAt (fun s => P (curve s)) t
  exact ContinuousAt.comp (f := curve)
    (g := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
    hPAt.continuousAt hcurve.continuousAt

theorem costaPhysicalHoleSquareCell_angularPullback_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (j : Fin 4) (radial : ℝ → ℝ) (hradial : Continuous radial)
    (hDomain : ∀ t, omega + radial t •
      costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    Continuous (fun t => costaPhysicalHolePolarAngularFluxField
      hHM ε hε α u v (costaSquareCapSectorAngle j t, radial t)) := by
  let B : ℝ × ℝ → ℝ := costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  let curve : ℝ → ℝ × ℝ := fun t => (costaSquareCapSectorAngle j t, radial t)
  have hangle : Continuous (costaSquareCapSectorAngle j) :=
    (costaSquareCapSectorAngle_contDiff j).continuous
  have hcurve : Continuous curve := by
    exact hangle.prodMk hradial
  apply continuous_iff_continuousAt.mpr
  intro t
  have hBAt := costaPhysicalHolePolarAngularFluxField_contDiffAt
    hHM ε hε α u v (costaSquareCapSectorAngle j t) (radial t) (hDomain t)
  change ContinuousAt (fun s => B (curve s)) t
  exact ContinuousAt.comp (f := curve)
    (g := costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
    hBAt.continuousAt hcurve.continuousAt

theorem costaPhysicalHoleSquareCell_outerEdgeDensity_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (j : Fin 4)
    (hDomain : ∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    Continuous (costaPhysicalHoleSquareSectorOuterEdgeDensity
      hHM ε hε α u v δ j) := by
  let theta := costaSquareCapSectorAngle j
  let radial := costaSquareCapSectorExtendedRadius δ
  have htheta : Continuous theta :=
    (costaSquareCapSectorAngle_contDiff j).continuous
  have hthetaDeriv : Continuous (deriv theta) := by
    simpa [theta] using (costaSquareCapSectorAngle_deriv_contDiff j).continuous
  have hradial : Continuous radial :=
    (costaSquareCapSectorExtendedRadius_contDiff δ).continuous
  have hradialDeriv : Continuous (deriv radial) :=
    costaSquareCapSectorExtendedRadius_deriv_continuous δ
  let one : unitInterval := ⟨1, by norm_num⟩
  have houterDomain (t : ℝ) : omega + radial t •
      costaPolarUnitDirection (theta t) ∈ costaPhysicalHoleInteriorLift ε := by
    have hz := hDomain j t one
    have hscale : (1 / 3 : ℝ) + 1 * (radial t - 1 / 3) = radial t := by ring
    simpa [one, theta, radial, hscale] using hz
  have hP : Continuous (fun t => costaPhysicalHolePolarRadialFluxField
      hHM ε hε α u v (theta t, radial t)) :=
    costaPhysicalHoleSquareCell_radialPullback_continuous
      hHM ε hε α u v j radial hradial houterDomain
  have hB : Continuous (fun t => costaPhysicalHolePolarAngularFluxField
      hHM ε hε α u v (theta t, radial t)) :=
    costaPhysicalHoleSquareCell_angularPullback_continuous
      hHM ε hε α u v j radial hradial houterDomain
  change Continuous (fun t => radial t *
    (deriv theta t * costaPhysicalHolePolarRadialFluxField
      hHM ε hε α u v (theta t, radial t)) -
    deriv radial t * costaPhysicalHolePolarAngularFluxField
      hHM ε hε α u v (theta t, radial t))
  exact hradial.mul (hthetaDeriv.mul hP) |>.sub (hradialDeriv.mul hB)

/-- The sum of the four square-cap sector boundary fluxes is the negative of
the genuine full-circle flux. The opposite Cartesian edges cancel by lattice
periodicity, while the four inner arcs combine to the full angular integral. -/
theorem costaPhysicalHoleSquareCell_outerFlux_eq_neg_fullCircle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (δ : ℝ) (hδ : 0 < δ)
    (hDomain : ∀ (j : Fin 4) (t : ℝ) (s : unitInterval),
      omega +
          (1 / 3 + s.1 *
            (costaSquareCapSectorExtendedRadius δ t - 1 / 3)) •
            costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
        costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δ 0 +
    costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δ 1 +
    costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δ 2 +
    costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δ 3 =
      -((2 * Real.pi) * (∫ t : unitInterval,
        (1 / 3 : ℝ) * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
          (2 * Real.pi * t.1, 1 / 3))) := by
  have hinner := costaPhysicalHoleSquareCell_innerCircleFlux_eq_fullCircle
    hHM ε hε α u v δ hDomain
  have hleft := costaPhysicalHoleSquareCell_rightLeftOuterEdges_cancel
    hHM ε hε α u v δ hδ hDomain
  have htop := costaPhysicalHoleSquareCell_topBottomOuterEdges_cancel
    hHM ε hε α u v δ hδ hDomain
  have hedge :
      costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 0 +
        costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 1 +
        costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 2 +
        costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ 3 = 0 := by
    linarith
  have hsplit (j : Fin 4) :
      costaPhysicalHoleSquareSectorOuterFlux hHM ε hε α u v δ j =
        costaPhysicalHoleSquareSectorOuterEdgeFlux hHM ε hε α u v δ j -
          (∫ t in (-1 : ℝ)..1,
            (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
              hHM ε hε α u v j (t, 1 / 3)) := by
    have houterCont := costaPhysicalHoleSquareCell_outerEdgeDensity_continuous
      hHM ε hε α u v δ j hDomain
    have houterInt : IntervalIntegrable
        (costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ j)
        MeasureTheory.volume (-1 : ℝ) 1 :=
      houterCont.intervalIntegrable (-1 : ℝ) 1
    have hinnerInt : IntervalIntegrable
        (fun t => (1 / 3 : ℝ) *
          costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
            (t, 1 / 3)) MeasureTheory.volume (-1 : ℝ) 1 := by
      let zero : unitInterval := ⟨0, by norm_num⟩
      have hinnerDomain (t : ℝ) : omega + (1 / 3 : ℝ) •
          costaPolarUnitDirection (costaSquareCapSectorAngle j t) ∈
            costaPhysicalHoleInteriorLift ε := by
        have hz := hDomain j t zero
        simpa [zero] using hz
      have hP := costaPhysicalHoleSquareCell_radialPullback_continuous
        hHM ε hε α u v j (fun _ => (1 / 3 : ℝ)) continuous_const hinnerDomain
      have hangleDeriv : Continuous (deriv (costaSquareCapSectorAngle j)) :=
        (costaSquareCapSectorAngle_deriv_contDiff j).continuous
      have hcont : Continuous (fun t => (1 / 3 : ℝ) *
          costaPhysicalHoleSquareSectorRadialFluxField hHM ε hε α u v j
            (t, 1 / 3)) := by
        change Continuous (fun t => (1 / 3 : ℝ) *
          (deriv (costaSquareCapSectorAngle j) t *
            costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
              (costaSquareCapSectorAngle j t, 1 / 3)))
        exact continuous_const.mul (hangleDeriv.mul hP)
      exact hcont.intervalIntegrable (-1 : ℝ) 1
    change (∫ t in (-1 : ℝ)..1,
        costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ j t -
          ((1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
              hHM ε hε α u v j (t, 1 / 3) -
            0 * costaPhysicalHoleSquareSectorAngularFluxField
              hHM ε hε α u v j (t, 1 / 3))) =
      (∫ t in (-1 : ℝ)..1,
        costaPhysicalHoleSquareSectorOuterEdgeDensity hHM ε hε α u v δ j t) -
        ∫ t in (-1 : ℝ)..1,
          (1 / 3 : ℝ) * costaPhysicalHoleSquareSectorRadialFluxField
            hHM ε hε α u v j (t, 1 / 3)
    simp only [zero_mul, sub_zero]
    rw [intervalIntegral.integral_sub houterInt hinnerInt]
  rw [hsplit 0, hsplit 1, hsplit 2, hsplit 3]
  linarith [hedge, hinner]


end SteklovLean.Costa
