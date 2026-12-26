module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.PSeries
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.TorusEndEscape

@[expose] public section

/-! Exact square coordinates of the actual Costa parameter quotient.
This is an additive/topological identification, not a replacement of metrics. -/
noncomputable section
namespace SteklovLean.Costa
open Complex
open scoped Topology

def costaPlaneUnitTorusCoordinates : ℂ →+ UnitAddTorus (Fin 2) where
  toFun z := ![(z.re : UnitAddCircle), (z.im : UnitAddCircle)]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' z w := by
    ext i
    fin_cases i <;> simp [Complex.add_re, Complex.add_im]

lemma costaPlaneUnitTorusCoordinates_eq_zero_iff (z : ℂ) :
    costaPlaneUnitTorusCoordinates z = 0 ↔ z ∈ squareLattice := by
  constructor
  · intro hz
    have hr := congrFun hz 0
    have hi := congrFun hz 1
    change (z.re : UnitAddCircle) = 0 at hr
    change (z.im : UnitAddCircle) = 0 at hi
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hr
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
    apply PeriodPair.mem_lattice.mpr
    refine ⟨m, n, ?_⟩
    apply Complex.ext
    · simpa [squarePeriods, zsmul_eq_mul] using hm
    · simpa [squarePeriods, zsmul_eq_mul] using hn
  · intro hz
    obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp hz
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [squarePeriods, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add] at hr hi
    ext i
    fin_cases i
    · change (z.re : UnitAddCircle) = 0
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simpa [zsmul_eq_mul] using hr⟩
    · change (z.im : UnitAddCircle) = 0
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simpa [zsmul_eq_mul] using hi⟩

def costaSquareTorusCoordinates : CostaParameterTorus →+ UnitAddTorus (Fin 2) where
  toFun := Quotient.lift costaPlaneUnitTorusCoordinates (by
    intro z w h
    have hm : z - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h)
    have hz := (costaPlaneUnitTorusCoordinates_eq_zero_iff (z - w)).mpr hm
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz)
  map_zero' := costaPlaneUnitTorusCoordinates.map_zero
  map_add' q r := by
    induction q using Quotient.inductionOn with
    | _ z =>
      induction r using Quotient.inductionOn with
      | _ w => exact costaPlaneUnitTorusCoordinates.map_add z w

lemma costaSquareTorusCoordinates_lift (z : ℂ) :
    costaSquareTorusCoordinates (costaTorusProjection z) = costaPlaneUnitTorusCoordinates z := rfl

lemma costaSquareTorusCoordinates_injective : Function.Injective costaSquareTorusCoordinates := by
  intro q r
  induction q using Quotient.inductionOn with
  | _ z =>
    induction r using Quotient.inductionOn with
    | _ w =>
      intro h
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      apply (costaPlaneUnitTorusCoordinates_eq_zero_iff (z - w)).mp
      change costaPlaneUnitTorusCoordinates z = costaPlaneUnitTorusCoordinates w at h
      rw [map_sub, h, sub_self]

lemma costaSquareTorusCoordinates_surjective : Function.Surjective costaSquareTorusCoordinates := by
  intro q
  refine ⟨costaTorusProjection (Complex.mk (Quotient.out (q 0)) (Quotient.out (q 1))), ?_⟩
  ext i
  fin_cases i
  · change ((Quotient.out (q 0) : ℝ) : UnitAddCircle) = q 0
    exact Quotient.out_eq _
  · change ((Quotient.out (q 1) : ℝ) : UnitAddCircle) = q 1
    exact Quotient.out_eq _

lemma continuous_costaPlaneUnitTorusCoordinates : Continuous costaPlaneUnitTorusCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact QuotientAddGroup.continuous_mk.comp Complex.continuous_re
  · exact QuotientAddGroup.continuous_mk.comp Complex.continuous_im

lemma continuous_costaSquareTorusCoordinates : Continuous costaSquareTorusCoordinates := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  exact continuous_costaPlaneUnitTorusCoordinates

def costaSquareTorusCoordinateEquiv : CostaParameterTorus ≃+ UnitAddTorus (Fin 2) :=
  AddEquiv.ofBijective costaSquareTorusCoordinates
    ⟨costaSquareTorusCoordinates_injective, costaSquareTorusCoordinates_surjective⟩

def costaSquareTorusCoordinateHomeomorph : CostaParameterTorus ≃ₜ UnitAddTorus (Fin 2) :=
  (show Continuous costaSquareTorusCoordinateEquiv from continuous_costaSquareTorusCoordinates).homeoOfEquivCompactToT2

end SteklovLean.Costa
