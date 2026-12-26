module

public import SteklovLean.Costa.BoundaryDifferenceQuarterBoundary
public import SteklovLean.Costa.BoundaryDifferenceQuarterRescale
public import SteklovLean.Costa.FlowHeightFlatHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal

/-- A quarter dilation and a scalar factor of norm at most one preserve the
coefficient Hölder constant on the standard half-square. -/
theorem costaGTQuarter_coefficient_holder
    (α H : ℝ≥0) (a : ℝ) (ha : ‖a‖ ≤ 1) (f : CostaGTPlane → ℝ)
    (hf : HolderOnWith H α f costaGTOuterHalfSquare) :
    HolderOnWith H α (fun z => a*f (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare := by
  have hd (x y : CostaGTPlane) :
      dist (costaGTSpatialDilation (1/4) x) (costaGTSpatialDilation (1/4) y) ≤ dist x y := by
    change dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hmap : MapsTo (costaGTSpatialDilation (1/4)) costaGTOuterHalfSquare costaGTOuterHalfSquare :=
    costaGTQuarterDilation_outer_to_quarter |>.mono_right
      (costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
        (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1))
  have ht := costaHolderOnWith_of_dist_bound costaGTOuterHalfSquare α (H:ℝ)
    (fun z => a*f (costaGTSpatialDilation (1/4) z)) (by
      intro x hx y hy
      have hp := Real.rpow_le_rpow dist_nonneg (hd x y) α.coe_nonneg
      have hh := hf.dist_le (hmap hx) (hmap hy)
      have hm : dist (a*f (costaGTSpatialDilation (1/4) x)) (a*f (costaGTSpatialDilation (1/4) y)) ≤
          dist (f (costaGTSpatialDilation (1/4) x)) (f (costaGTSpatialDilation (1/4) y)) := by
        simpa only [smul_eq_mul] using
          (show dist (a • f (costaGTSpatialDilation (1/4) x)) (a • f (costaGTSpatialDilation (1/4) y)) ≤ _ by
            rw [dist_smul₀]
            nlinarith [dist_nonneg (x := f (costaGTSpatialDilation (1/4) x)) (y := f (costaGTSpatialDilation (1/4) y))])
      exact hm.trans (hh.trans (mul_le_mul_of_nonneg_left hp H.coe_nonneg)))
  simpa using ht

/-- The six transformed coefficients keep the original uniform Hölder
constant, because lower-order factors are 1/4 and 1/16. -/
theorem costaGTQuarter_scaled_coefficients_holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) :
    HolderOnWith K.coefficientHolder K.alpha (costaGTScaledA11 (1/4) P.a11) costaGTOuterHalfSquare ∧
    HolderOnWith K.coefficientHolder K.alpha (costaGTScaledA12 (1/4) P.a12) costaGTOuterHalfSquare ∧
    HolderOnWith K.coefficientHolder K.alpha (costaGTScaledA22 (1/4) P.a22) costaGTOuterHalfSquare ∧
    HolderOnWith K.coefficientHolder K.alpha (costaGTScaledB1 (1/4) P.b1) costaGTOuterHalfSquare ∧
    HolderOnWith K.coefficientHolder K.alpha (costaGTScaledB2 (1/4) P.b2) costaGTOuterHalfSquare ∧
    HolderOnWith K.coefficientHolder K.alpha (costaGTScaledC (1/4) P.c) costaGTOuterHalfSquare := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change HolderOnWith K.coefficientHolder K.alpha (fun z => P.a11 (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare
    simpa using costaGTQuarter_coefficient_holder K.alpha K.coefficientHolder 1 (by norm_num) P.a11 P.a11_holder
  · change HolderOnWith K.coefficientHolder K.alpha (fun z => P.a12 (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare
    simpa using costaGTQuarter_coefficient_holder K.alpha K.coefficientHolder 1 (by norm_num) P.a12 P.a12_holder
  · change HolderOnWith K.coefficientHolder K.alpha (fun z => P.a22 (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare
    simpa using costaGTQuarter_coefficient_holder K.alpha K.coefficientHolder 1 (by norm_num) P.a22 P.a22_holder
  · change HolderOnWith K.coefficientHolder K.alpha (fun z => (1/4:ℝ) * P.b1 (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare
    simpa using costaGTQuarter_coefficient_holder K.alpha K.coefficientHolder (1/4:ℝ) (by norm_num) P.b1 P.b1_holder
  · change HolderOnWith K.coefficientHolder K.alpha (fun z => (1/4:ℝ) * P.b2 (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare
    simpa using costaGTQuarter_coefficient_holder K.alpha K.coefficientHolder (1/4:ℝ) (by norm_num) P.b2 P.b2_holder
  · change HolderOnWith K.coefficientHolder K.alpha (fun z => ((1/4:ℝ)^2) * P.c (costaGTSpatialDilation (1/4) z)) costaGTOuterHalfSquare
    exact costaGTQuarter_coefficient_holder K.alpha K.coefficientHolder ((1/4:ℝ)^2) (by norm_num) P.c P.c_holder

/-- Quarter dilation preserves the original coefficient suprema and
principal ellipticity constants on the standard square. -/
theorem costaGTQuarter_scaled_coefficients_bounds_ellipticity
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) :
    (∀ z ∈ costaGTOuterHalfSquare,
      ‖costaGTScaledA11 (1/4) P.a11 z‖ ≤ (K.coefficientBound:ℝ) ∧
      ‖costaGTScaledA12 (1/4) P.a12 z‖ ≤ (K.coefficientBound:ℝ) ∧
      ‖costaGTScaledA22 (1/4) P.a22 z‖ ≤ (K.coefficientBound:ℝ) ∧
      ‖costaGTScaledB1 (1/4) P.b1 z‖ ≤ (K.coefficientBound:ℝ) ∧
      ‖costaGTScaledB2 (1/4) P.b2 z‖ ≤ (K.coefficientBound:ℝ) ∧
      ‖costaGTScaledC (1/4) P.c z‖ ≤ (K.coefficientBound:ℝ)) ∧
    ∀ z ∈ costaGTOuterHalfSquare, ∀ ξ : CostaGTPlane,
      K.ellipticityLower * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤
        costaGTScaledA11 (1/4) P.a11 z * ξ.1 ^ 2 +
        2 * costaGTScaledA12 (1/4) P.a12 z * ξ.1 * ξ.2 +
        costaGTScaledA22 (1/4) P.a22 z * ξ.2 ^ 2 ∧
      costaGTScaledA11 (1/4) P.a11 z * ξ.1 ^ 2 +
        2 * costaGTScaledA12 (1/4) P.a12 z * ξ.1 * ξ.2 +
        costaGTScaledA22 (1/4) P.a22 z * ξ.2 ^ 2 ≤
        K.ellipticityUpper * (ξ.1 ^ 2 + ξ.2 ^ 2) := by
  have hmap : MapsTo (costaGTSpatialDilation (1/4)) costaGTOuterHalfSquare costaGTOuterHalfSquare :=
    costaGTQuarterDilation_outer_to_quarter |>.mono_right
      (costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
        (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1))
  have hb (f : CostaGTPlane → ℝ) (a : ℝ) (ha : ‖a‖ ≤ 1)
      (hf : ∀ z ∈ costaGTOuterHalfSquare, ‖f z‖ ≤ (K.coefficientBound:ℝ))
      (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      ‖a*f (costaGTSpatialDilation (1/4) z)‖ ≤ (K.coefficientBound:ℝ) := by
    rw [norm_mul]
    calc
      ‖a‖ * ‖f (costaGTSpatialDilation (1/4) z)‖ ≤ 1 * ‖f (costaGTSpatialDilation (1/4) z)‖ :=
        mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ ≤ (K.coefficientBound:ℝ) := by simpa using hf _ (hmap hz)
  constructor
  · intro z hz
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simpa [costaGTScaledA11] using hb P.a11 1 (by norm_num) P.a11_bound z hz
    · simpa [costaGTScaledA12] using hb P.a12 1 (by norm_num) P.a12_bound z hz
    · simpa [costaGTScaledA22] using hb P.a22 1 (by norm_num) P.a22_bound z hz
    · exact hb P.b1 (1/4) (by norm_num) P.b1_bound z hz
    · exact hb P.b2 (1/4) (by norm_num) P.b2_bound z hz
    · exact hb P.c ((1/4)^2) (by norm_num) P.c_bound z hz
  · intro z hz ξ
    exact P.elliptic _ (hmap hz) ξ

/-- The quarter-normalized oblique coefficient has at most four times the
original Hölder constant on the full boundary interval. -/
theorem costaGTQuarter_robin_holder
    (α H : ℝ≥0) (β : ℝ → ℝ) (hβ : HolderOnWith H α β costaGTBoundaryInterval) :
    HolderOnWith (4*H) α (fun x => (4:ℝ)*β ((1/4:ℝ)*x)) costaGTBoundaryInterval := by
  have hmap : MapsTo (fun x : ℝ => (1/4:ℝ)*x) costaGTBoundaryInterval costaGTBoundaryInterval := by
    intro x hx
    have hx' := costaGTQuarterDilation_boundary_to_quarter hx
    exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  have hd (x y : ℝ) : dist ((1/4:ℝ)*x) ((1/4:ℝ)*y) ≤ dist x y := by
    simp only [Real.dist_eq,← mul_sub,abs_mul]
    norm_num
    nlinarith [abs_nonneg (x-y)]
  have ht := costaHolderOnWith_of_dist_bound costaGTBoundaryInterval α (4*(H:ℝ))
    (fun x => (4:ℝ)*β ((1/4:ℝ)*x)) (by
      intro x hx y hy
      have hp := Real.rpow_le_rpow dist_nonneg (hd x y) α.coe_nonneg
      have hh := hβ.dist_le (hmap hx) (hmap hy)
      have hm : dist ((4:ℝ)*β ((1/4:ℝ)*x)) ((4:ℝ)*β ((1/4:ℝ)*y)) =
          4 * dist (β ((1/4:ℝ)*x)) (β ((1/4:ℝ)*y)) := by
        simp only [Real.dist_eq,← mul_sub,abs_mul]
        norm_num
      rw [hm]
      nlinarith [mul_le_mul_of_nonneg_left hp H.coe_nonneg])
  have he : (4*(H:ℝ)).toNNReal = 4*H := by
    apply NNReal.eq
    simp
  simpa only [he] using ht

/-- Both normalized oblique components preserve positivity of the normal
component, with explicit fourfold norm and Hölder bounds. -/
theorem costaGTQuarter_scaled_robin_controls
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) :
    HolderOnWith (4*K.boundaryVectorHolder) K.alpha (costaGTScaledBeta1 (1/4) P.beta1) costaGTBoundaryInterval ∧
    HolderOnWith (4*K.boundaryVectorHolder) K.alpha (costaGTScaledBeta2 (1/4) P.beta2) costaGTBoundaryInterval ∧
    (∀ x ∈ costaGTBoundaryInterval,
      ‖costaGTScaledBeta1 (1/4) P.beta1 x‖ ≤ (4*K.boundaryVectorBound:ℝ≥0) ∧
      ‖costaGTScaledBeta2 (1/4) P.beta2 x‖ ≤ (4*K.boundaryVectorBound:ℝ≥0) ∧
      4*K.obliqueLower ≤ costaGTScaledBeta2 (1/4) P.beta2 x) := by
  have he1 : costaGTScaledBeta1 (1/4) P.beta1 = fun x => (4:ℝ)*P.beta1 ((1/4:ℝ)*x) := by
    funext x
    simp only [costaGTScaledBeta1]
    ring
  have he2 : costaGTScaledBeta2 (1/4) P.beta2 = fun x => (4:ℝ)*P.beta2 ((1/4:ℝ)*x) := by
    funext x
    simp only [costaGTScaledBeta2]
    ring
  rw [he1,he2]
  refine ⟨costaGTQuarter_robin_holder K.alpha K.boundaryVectorHolder P.beta1 P.beta1_holder,
    costaGTQuarter_robin_holder K.alpha K.boundaryVectorHolder P.beta2 P.beta2_holder,?_⟩
  intro x hx
  have hx' := costaGTQuarterDilation_boundary_to_quarter hx
  have hm : (1/4:ℝ)*x ∈ costaGTBoundaryInterval := ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  have hb1 := P.beta1_bound _ hm
  have hb2 := P.beta2_bound _ hm
  have hob := P.oblique _ hm
  simp only [norm_mul,Real.norm_ofNat,NNReal.coe_mul,NNReal.coe_ofNat]
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

/-- Common coefficient controls for every quarter-normalized quotient of the
same original problem. The ellipticity constants and exponent are unchanged;
the inverse-scaled Robin vector has fourfold constants. -/
def costaGTQuarterControls (K : CostaGTFlatObliqueControls) : CostaGTFlatObliqueControls :=
  { K with
    obliqueLower := 4*K.obliqueLower
    obliqueLower_pos := mul_pos (by norm_num) K.obliqueLower_pos
    boundaryVectorBound := 4*K.boundaryVectorBound
    boundaryVectorHolder := 4*K.boundaryVectorHolder }


end SteklovLean.Costa
