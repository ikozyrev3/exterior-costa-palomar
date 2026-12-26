module

public import SteklovLean.Costa.SaddleRescaledBoundaryUniformFlatteningChart

@[expose] public section

/-! Data of the flat oblique boundary value problem on a half-square on the `y ≤ 0` side: controls, classical
solutions with one-sided traces, dilations, and the form of the estimate. The estimate itself is stated in
`ExternalObliqueSchauderFirstOrder`. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped NNReal

abbrev CostaGTPlane := ℝ × ℝ


/-- Quantitative version of the graph-conormal decomposition. If the graph
slope is at most one, at least half of the outward conormal derivative is
retained by the vertical derivative. -/
theorem costaGT_vertical_derivative_le_of_outward_graphConormal
    (F : CostaGTPlane → ℝ) (g : ℝ → ℝ) (z : CostaGTPlane) (A : ℝ)
    (hslope : |deriv g z.1| ≤ 1)
    (htangent : fderiv ℝ F z (1, deriv g z.1) = 0)
    (houtward : fderiv ℝ F z (-deriv g z.1, 1) ≤ -A)
    (hA : 0 ≤ A) :
    fderiv ℝ F z (0, 1) ≤ -(A / 2) := by
  let s := deriv g z.1
  have hden : 0 < 1 + s ^ 2 := by positivity
  have hdenUpper : 1 + s ^ 2 ≤ 2 := by
    have hs2 : s ^ 2 ≤ 1 := by
      have habs := abs_le.mp hslope
      nlinarith
    linarith
  have hfactor : (1 / 2 : ℝ) ≤ 1 / (1 + s ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
    nlinarith
  have hdecomp : ((0, 1) : CostaGTPlane) =
      (1 / (1 + s ^ 2)) • (-s, 1) + (s / (1 + s ^ 2)) • (1, s) := by
    ext <;> simp [smul_eq_mul] <;> field_simp [ne_of_gt hden] <;> ring
  have heval := congrArg (fderiv ℝ F z) hdecomp
  have hvertical : fderiv ℝ F z (0, 1) =
      (1 / (1 + s ^ 2)) * fderiv ℝ F z (-s, 1) := by
    calc
      fderiv ℝ F z (0, 1) =
          (1 / (1 + s ^ 2)) * fderiv ℝ F z (-s, 1) +
            (s / (1 + s ^ 2)) * fderiv ℝ F z (1, s) := by
        simpa only [map_add, map_smul, smul_eq_mul] using heval
      _ = (1 / (1 + s ^ 2)) * fderiv ℝ F z (-s, 1) := by
        have htangent' : fderiv ℝ F z (1, s) = 0 := by
          simpa [s] using htangent
        rw [htangent']
        ring
  have houtward' : fderiv ℝ F z (-s, 1) ≤ -A := by simpa [s] using houtward
  have houtwardNonpos : fderiv ℝ F z (-s, 1) ≤ 0 :=
    houtward'.trans (by linarith [hA])
  calc
    fderiv ℝ F z (0, 1) =
        (1 / (1 + s ^ 2)) * fderiv ℝ F z (-s, 1) := hvertical
    _ ≤ (1 / 2) * fderiv ℝ F z (-s, 1) :=
      mul_le_mul_of_nonpos_right hfactor houtwardNonpos
    _ ≤ (1 / 2) * -A := mul_le_mul_of_nonneg_left houtward' (by norm_num)
    _ = -(A / 2) := by ring

/-- The fixed local half-square used for the flat oblique estimate. -/
def costaGTOuterHalfSquare : Set CostaGTPlane :=
  Set.Icc (-(1 / 32 : ℝ)) (1 / 32) ×ˢ Set.Icc (-(1 / 32 : ℝ)) (0 : ℝ)

/-- A smaller half-square, separated from the lateral and top edges. -/
def costaGTInnerHalfSquare : Set CostaGTPlane :=
  Set.Icc (-(1 / 64 : ℝ)) (1 / 64) ×ˢ Set.Icc (-(1 / 64 : ℝ)) (0 : ℝ)

/-- The flat boundary segment of the outer half-square. -/
def costaGTBoundaryInterval : Set ℝ := Set.Icc (-(1 / 32 : ℝ)) (1 / 32)

/-- The open interior where ambient derivatives of a local solution are
intrinsic. Derivative data on the closed half-square are represented by
continuous traces and matched to these interior derivatives. -/
def costaGTOuterHalfSquareInterior : Set CostaGTPlane :=
  interior costaGTOuterHalfSquare

/-- The open interior of the flat boundary segment, used for its tangential
derivative; the derivative itself is carried continuously to the endpoints. -/
def costaGTBoundaryIntervalInterior : Set ℝ :=
  interior costaGTBoundaryInterval

/-- The variable-coefficient scalar elliptic operator in non-divergence form.
The mixed coefficient multiplies the sum of the two mixed Fréchet
derivatives. -/
def costaGTFlatOperator
    (a11 a12 a22 b1 b2 c : CostaGTPlane → ℝ)
    (u : CostaGTPlane → ℝ) (z : CostaGTPlane) : ℝ :=
  a11 z * iteratedFDeriv ℝ 2 u z ![(1, 0), (1, 0)] +
    a12 z * (iteratedFDeriv ℝ 2 u z ![(1, 0), (0, 1)] +
      iteratedFDeriv ℝ 2 u z ![(0, 1), (1, 0)]) +
    a22 z * iteratedFDeriv ℝ 2 u z ![(0, 1), (0, 1)] +
    b1 z * fderiv ℝ u z (1, 0) + b2 z * fderiv ℝ u z (0, 1) + c z * u z

/-- The same non-divergence expression evaluated on a value and its one-sided
jet. Keeping the jet arguments explicit makes coordinate scaling an algebraic
identity, separate from the proof that an actual chart reading has this
jet. -/
def costaGTFlatOperatorJet
    (a11 a12 a22 b1 b2 c : CostaGTPlane → ℝ)
    (value : ℝ) (gradient : CostaGTPlane →L[ℝ] ℝ)
    (hessian : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (z : CostaGTPlane) : ℝ :=
  a11 z * hessian ![(1, 0), (1, 0)] +
    a12 z * (hessian ![(1, 0), (0, 1)] + hessian ![(0, 1), (1, 0)]) +
    a22 z * hessian ![(0, 1), (0, 1)] +
    b1 z * gradient (1, 0) + b2 z * gradient (0, 1) + c z * value

theorem costaGTFlatOperator_eq_jet
    (a11 a12 a22 b1 b2 c : CostaGTPlane → ℝ)
    (u : CostaGTPlane → ℝ) (z : CostaGTPlane) :
    costaGTFlatOperator a11 a12 a22 b1 b2 c u z =
      costaGTFlatOperatorJet a11 a12 a22 b1 b2 c (u z)
        (fderiv ℝ u z) (iteratedFDeriv ℝ 2 u z) z := rfl

/-- Isotropic dilation of the graph coordinates. -/
def costaGTSpatialDilation (r : ℝ) : CostaGTPlane → CostaGTPlane :=
  fun z => r • z

/-- Coefficients of the equation after the change of variables `z ↦ r • z`.
Principal coefficients are composed with the dilation, drift coefficients
gain one factor of `r`, the potential gains two, and the right-hand side of
the equation gains two. -/
def costaGTScaledA11 (r : ℝ) (a11 : CostaGTPlane → ℝ) : CostaGTPlane → ℝ :=
  fun z => a11 (costaGTSpatialDilation r z)

def costaGTScaledA12 (r : ℝ) (a12 : CostaGTPlane → ℝ) : CostaGTPlane → ℝ :=
  fun z => a12 (costaGTSpatialDilation r z)

def costaGTScaledA22 (r : ℝ) (a22 : CostaGTPlane → ℝ) : CostaGTPlane → ℝ :=
  fun z => a22 (costaGTSpatialDilation r z)

def costaGTScaledB1 (r : ℝ) (b1 : CostaGTPlane → ℝ) : CostaGTPlane → ℝ :=
  fun z => r * b1 (costaGTSpatialDilation r z)

def costaGTScaledB2 (r : ℝ) (b2 : CostaGTPlane → ℝ) : CostaGTPlane → ℝ :=
  fun z => r * b2 (costaGTSpatialDilation r z)

def costaGTScaledC (r : ℝ) (c : CostaGTPlane → ℝ) : CostaGTPlane → ℝ :=
  fun z => r ^ 2 * c (costaGTSpatialDilation r z)

def costaGTScaledSource (r : ℝ) (source : CostaGTPlane → ℝ) : CostaGTPlane → ℝ :=
  fun z => r ^ 2 * source (costaGTSpatialDilation r z)

theorem costaGTFlatOperatorJet_dilation
    (r : ℝ) (a11 a12 a22 b1 b2 c : CostaGTPlane → ℝ)
    (value : ℝ) (gradient : CostaGTPlane →L[ℝ] ℝ)
    (hessian : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (z : CostaGTPlane) :
    costaGTFlatOperatorJet
      (costaGTScaledA11 r a11) (costaGTScaledA12 r a12)
      (costaGTScaledA22 r a22) (costaGTScaledB1 r b1)
      (costaGTScaledB2 r b2) (costaGTScaledC r c)
      value (r • gradient) (r ^ 2 • hessian) z =
        r ^ 2 * costaGTFlatOperatorJet a11 a12 a22 b1 b2 c
          value gradient hessian (costaGTSpatialDilation r z) := by
  simp [costaGTFlatOperatorJet, costaGTScaledA11, costaGTScaledA12,
    costaGTScaledA22, costaGTScaledB1, costaGTScaledB2, costaGTScaledC,
    costaGTSpatialDilation, smul_eq_mul]
  ring

theorem costaGTFlatOperatorJet_dilation_of_equation
    (r : ℝ) (a11 a12 a22 b1 b2 c source : CostaGTPlane → ℝ)
    (value : ℝ) (gradient : CostaGTPlane →L[ℝ] ℝ)
    (hessian : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (z : CostaGTPlane)
    (hequation : costaGTFlatOperatorJet a11 a12 a22 b1 b2 c
      value gradient hessian (costaGTSpatialDilation r z) =
        source (costaGTSpatialDilation r z)) :
    costaGTFlatOperatorJet
      (costaGTScaledA11 r a11) (costaGTScaledA12 r a12)
      (costaGTScaledA22 r a22) (costaGTScaledB1 r b1)
      (costaGTScaledB2 r b2) (costaGTScaledC r c)
      value (r • gradient) (r ^ 2 • hessian) z =
        costaGTScaledSource r source z := by
  rw [costaGTFlatOperatorJet_dilation, hequation]
  rfl

/-- The graph height in normalized coordinates under the same isotropic
dilation. -/
def costaGTScaledGraph (r : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => r⁻¹ * g (r * x)


theorem costaGTScaledGraph_deriv
    (r x : ℝ) (hr : r ≠ 0) (g : ℝ → ℝ)
    (hg : DifferentiableAt ℝ g (r * x)) :
    deriv (costaGTScaledGraph r g) x = deriv g (r * x) := by
  have hscale : HasDerivAt (fun t : ℝ => r * t) r x := by
    simpa using (hasDerivAt_id x).const_mul r
  have hcomp := hg.hasDerivAt.comp x hscale
  have hscaled := hcomp.const_mul r⁻¹
  have hderiv : r⁻¹ * (deriv g (r * x) * r) = deriv g (r * x) := by
    field_simp [hr]
  have hscaledDeriv : deriv (costaGTScaledGraph r g) x =
      r⁻¹ * (deriv g (r * x) * r) := by
    change deriv (fun y : ℝ => r⁻¹ * g (r * y)) x = _
    exact hscaled.deriv
  calc
    deriv (costaGTScaledGraph r g) x =
        r⁻¹ * (deriv g (r * x) * r) := hscaledDeriv
    _ = deriv g (r * x) := hderiv


def costaGTScaledBeta1 (r : ℝ) (beta1 : ℝ → ℝ) : ℝ → ℝ :=
  fun x => beta1 (r * x) / r

def costaGTScaledBeta2 (r : ℝ) (beta2 : ℝ → ℝ) : ℝ → ℝ :=
  fun x => beta2 (r * x) / r

def costaGTScaledBoundaryData (r : ℝ) (data : ℝ → ℝ) : ℝ → ℝ :=
  fun x => data (r * x)

/-- The flattened conormal vector scales inversely to the derivative of the
solution, leaving the Robin trace unchanged. -/
theorem costaGTFlattenedRobinJet_dilation
    (r x : ℝ) (hr : r ≠ 0) (beta1 beta2 : ℝ → ℝ)
    (value : ℝ) (data : ℝ → ℝ)
    (gradient : CostaGTPlane →L[ℝ] ℝ) :
    costaGTScaledBeta1 r beta1 x * ((r • gradient) (1, 0)) +
      costaGTScaledBeta2 r beta2 x * ((r • gradient) (0, 1)) + value =
        costaGTScaledBoundaryData r data x ↔
    beta1 (r * x) * gradient (1, 0) +
      beta2 (r * x) * gradient (0, 1) + value = data (r * x) := by
  constructor <;> intro h
  · have h' := h
    simp only [costaGTScaledBeta1, costaGTScaledBeta2,
      costaGTScaledBoundaryData, smul_apply, smul_eq_mul] at h'
    field_simp [hr] at h'
    exact h'
  · have h' := h
    simp only [costaGTScaledBeta1, costaGTScaledBeta2,
      costaGTScaledBoundaryData, smul_apply, smul_eq_mul]
    field_simp [hr]
    exact h'

/-- The two components of the actual Robin conormal after the Costa graph
shear, expressed in the flat boundary coordinate. -/
def costaGTActualFlattenedRobinBeta1 (g q : ℝ → ℝ) (x : ℝ) : ℝ :=
  q x * (-deriv g x)

def costaGTActualFlattenedRobinBeta2 (g q : ℝ → ℝ) (x : ℝ) : ℝ :=
  q x * (1 + (deriv g x) ^ 2)


/-- The flat Robin expression formed from a boundary gradient trace is exactly
the pullback of that covector by the graph shear, evaluated on the physical
graph conormal. This is an algebraic trace identity and does not assume that
the solution extends differentiably across the boundary. -/
theorem costaGTActualFlattenedRobinTraceExpression_eq_pullback
    (g q : ℝ → ℝ) (gradient : CostaGTPlane →L[ℝ] ℝ)
    (value x : ℝ) (hg : DifferentiableAt ℝ g x) :
    costaGTActualFlattenedRobinBeta1 g q x * gradient (1, 0) +
        costaGTActualFlattenedRobinBeta2 g q x * gradient (0, 1) + value =
      (gradient.comp
        (fderiv ℝ (costaBoundaryProjectionFlattening g) (x, g x)))
        (q x • (-deriv g x, 1)) + value := by
  let T := costaBoundaryProjectionFlattening g
  let z : CostaGTPlane := (x, g x)
  have hgz : DifferentiableAt ℝ g z.1 := by simpa [z] using hg
  have hbeta : fderiv ℝ T z (q x • (-deriv g x, 1)) =
      (costaGTActualFlattenedRobinBeta1 g q x,
        costaGTActualFlattenedRobinBeta2 g q x) := by
    rw [costaBoundaryProjectionFlattening_graphConormal_image g z hgz (q x)]
    simp [costaGTActualFlattenedRobinBeta1,
      costaGTActualFlattenedRobinBeta2, z, Prod.smul_mk, smul_eq_mul]
  have hdecomp :
      (costaGTActualFlattenedRobinBeta1 g q x,
        costaGTActualFlattenedRobinBeta2 g q x) =
        costaGTActualFlattenedRobinBeta1 g q x • (1, 0) +
          costaGTActualFlattenedRobinBeta2 g q x • (0, 1) := by
    ext <;> simp [Prod.smul_mk]
  calc
    _ = gradient
        (costaGTActualFlattenedRobinBeta1 g q x • (1, 0) +
          costaGTActualFlattenedRobinBeta2 g q x • (0, 1)) + value := by
      simp only [map_add, map_smul, smul_eq_mul]
    _ = gradient (fderiv ℝ T z (q x • (-deriv g x, 1))) + value := by
      rw [← hdecomp, ← hbeta]
    _ = (gradient.comp (fderiv ℝ T z))
        (q x • (-deriv g x, 1)) + value := by rfl


/-- In flat coordinates, the generic non-divergence operator with the exact
Costa shear coefficients is the actual pulled-back Laplacian, evaluated at
the inverse shear, plus the explicitly supplied zeroth-order potential. -/
theorem costaGTFlatOperator_eq_actualShearOperator
    (g : ℝ → ℝ) (V : CostaGTPlane → ℝ)
    (v : CostaGTPlane → ℝ) (z : CostaGTPlane) :
    costaGTFlatOperator
        (fun _ => 1) (costaFlattenedLaplacianA12 g)
        (costaFlattenedLaplacianA22 g)
        (fun _ => 0) (costaFlattenedLaplacianB2 g) V v z =
      costaFlattenedLaplacianOperator g v
        (costaBoundaryProjectionUnflattening g z) + V z * v z := by
  have hxx : (![(1, 0), (1, 0)] : Fin 2 → CostaGTPlane) =
      (fun _ : Fin 2 => (1, 0)) := by
    funext i
    fin_cases i <;> rfl
  have hyy : (![(0, 1), (0, 1)] : Fin 2 → CostaGTPlane) =
      (fun _ : Fin 2 => (0, 1)) := by
    funext i
    fin_cases i <;> rfl
  simp [costaGTFlatOperator, costaFlattenedLaplacianOperator,
    costaFlattenedLaplacianA12, costaFlattenedLaplacianA22,
    costaFlattenedLaplacianB2, costaBoundaryProjectionFlattening,
    costaBoundaryProjectionUnflattening, hxx, hyy]

/-- Uniform numerical controls for a class of local oblique problems.  The
Schauder constant below is uniform over all problems with these same controls. -/
structure CostaGTFlatObliqueControls where
  alpha : ℝ≥0
  alpha_pos : 0 < alpha
  alpha_lt_one : (alpha : ℝ) < 1
  ellipticityLower : ℝ
  ellipticityLower_pos : 0 < ellipticityLower
  ellipticityUpper : ℝ
  ellipticityUpper_pos : 0 < ellipticityUpper
  coefficientBound : ℝ≥0
  coefficientHolder : ℝ≥0
  obliqueLower : ℝ
  obliqueLower_pos : 0 < obliqueLower
  boundaryVectorBound : ℝ≥0
  boundaryVectorHolder : ℝ≥0

/-- A local classical solution with all source and boundary norms, geometric
conditions, and coefficient bounds made explicit. The solution and its
gradient and Hessian are continuous on the closed half-square; the gradient
and Hessian are matched to actual derivatives on the open interior. The
boundary data's tangential derivative is represented the same way. Thus the
boundary operator and the estimate use one-sided traces, without requiring an
extension of the Costa solution across the boundary. The coefficient tuple
is the actual principal, drift, and zeroth-order tuple to which the
estimate is applied. -/
structure CostaGTFlatObliqueC2Problem (K : CostaGTFlatObliqueControls) where
  a11 : CostaGTPlane → ℝ
  a12 : CostaGTPlane → ℝ
  a22 : CostaGTPlane → ℝ
  b1 : CostaGTPlane → ℝ
  b2 : CostaGTPlane → ℝ
  c : CostaGTPlane → ℝ
  beta1 : ℝ → ℝ
  beta2 : ℝ → ℝ
  solution : CostaGTPlane → ℝ
  solutionGradient : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ
  solutionHessian : CostaGTPlane →
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ
  source : CostaGTPlane → ℝ
  boundaryData : ℝ → ℝ
  boundaryDerivative : ℝ → ℝ
  solutionSup : ℝ≥0
  sourceSup : ℝ≥0
  sourceHolder : ℝ≥0
  boundarySup : ℝ≥0
  boundaryDerivativeSup : ℝ≥0
  boundaryDerivativeHolder : ℝ≥0
  solution_regular_interior :
    ContDiffOn ℝ 2 solution costaGTOuterHalfSquareInterior
  solution_continuous : ContinuousOn solution costaGTOuterHalfSquare
  solution_gradient_continuous : ContinuousOn solutionGradient costaGTOuterHalfSquare
  solution_hessian_continuous : ContinuousOn solutionHessian costaGTOuterHalfSquare
  solution_gradient_eq_fderiv : ∀ z ∈ costaGTOuterHalfSquareInterior,
    solutionGradient z = fderiv ℝ solution z
  solution_hessian_eq_iteratedFDeriv : ∀ z ∈ costaGTOuterHalfSquareInterior,
    solutionHessian z = iteratedFDeriv ℝ 2 solution z
  a11_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖a11 z‖ ≤ (K.coefficientBound : ℝ)
  a12_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖a12 z‖ ≤ (K.coefficientBound : ℝ)
  a22_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖a22 z‖ ≤ (K.coefficientBound : ℝ)
  b1_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖b1 z‖ ≤ (K.coefficientBound : ℝ)
  b2_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖b2 z‖ ≤ (K.coefficientBound : ℝ)
  c_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖c z‖ ≤ (K.coefficientBound : ℝ)
  a11_holder : HolderOnWith K.coefficientHolder K.alpha a11 costaGTOuterHalfSquare
  a12_holder : HolderOnWith K.coefficientHolder K.alpha a12 costaGTOuterHalfSquare
  a22_holder : HolderOnWith K.coefficientHolder K.alpha a22 costaGTOuterHalfSquare
  b1_holder : HolderOnWith K.coefficientHolder K.alpha b1 costaGTOuterHalfSquare
  b2_holder : HolderOnWith K.coefficientHolder K.alpha b2 costaGTOuterHalfSquare
  c_holder : HolderOnWith K.coefficientHolder K.alpha c costaGTOuterHalfSquare
  elliptic : ∀ z ∈ costaGTOuterHalfSquare, ∀ ξ : CostaGTPlane,
    K.ellipticityLower * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤
      a11 z * ξ.1 ^ 2 + 2 * a12 z * ξ.1 * ξ.2 + a22 z * ξ.2 ^ 2 ∧
    a11 z * ξ.1 ^ 2 + 2 * a12 z * ξ.1 * ξ.2 + a22 z * ξ.2 ^ 2 ≤
      K.ellipticityUpper * (ξ.1 ^ 2 + ξ.2 ^ 2)
  beta1_bound : ∀ x ∈ costaGTBoundaryInterval,
    ‖beta1 x‖ ≤ (K.boundaryVectorBound : ℝ)
  beta2_bound : ∀ x ∈ costaGTBoundaryInterval,
    ‖beta2 x‖ ≤ (K.boundaryVectorBound : ℝ)
  beta1_holder : HolderOnWith K.boundaryVectorHolder K.alpha beta1 costaGTBoundaryInterval
  beta2_holder : HolderOnWith K.boundaryVectorHolder K.alpha beta2 costaGTBoundaryInterval
  oblique : ∀ x ∈ costaGTBoundaryInterval, K.obliqueLower ≤ beta2 x
  solution_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖solution z‖ ≤ (solutionSup : ℝ)
  source_bound : ∀ z ∈ costaGTOuterHalfSquare,
    ‖source z‖ ≤ (sourceSup : ℝ)
  source_holder : HolderOnWith sourceHolder K.alpha source costaGTOuterHalfSquare
  boundary_regular_interior :
    ContDiffOn ℝ 1 boundaryData costaGTBoundaryIntervalInterior
  boundary_continuous : ContinuousOn boundaryData costaGTBoundaryInterval
  boundary_derivative_continuous :
    ContinuousOn boundaryDerivative costaGTBoundaryInterval
  boundary_derivative_eq_deriv : ∀ x ∈ costaGTBoundaryIntervalInterior,
    boundaryDerivative x = deriv boundaryData x
  boundary_bound : ∀ x ∈ costaGTBoundaryInterval,
    ‖boundaryData x‖ ≤ (boundarySup : ℝ)
  boundary_derivative_bound : ∀ x ∈ costaGTBoundaryInterval,
    ‖boundaryDerivative x‖ ≤ (boundaryDerivativeSup : ℝ)
  boundary_derivative_holder :
    HolderOnWith boundaryDerivativeHolder K.alpha
      boundaryDerivative costaGTBoundaryInterval
  equation : ∀ z ∈ costaGTOuterHalfSquareInterior,
    costaGTFlatOperator a11 a12 a22 b1 b2 c solution z = source z
  robin_boundary : ∀ x ∈ costaGTBoundaryInterval,
    beta1 x * solutionGradient (x, 0) (1, 0) +
      beta2 x * solutionGradient (x, 0) (0, 1) + solution (x, 0) = boundaryData x

/-- A local classical solution in the class `C²,α` up to the boundary: the
second derivatives are moreover Hölder on the closed half-square, with some
constant `A`. The constant is not part of the data and no estimate depends on
it. This is the regularity which the classical a priori estimate presupposes. -/
structure CostaGTFlatObliqueProblem (K : CostaGTFlatObliqueControls) extends
    CostaGTFlatObliqueC2Problem K where
  solution_hessian_holder : ∃ A : ℝ≥0,
    HolderOnWith A K.alpha solutionHessian costaGTOuterHalfSquare

instance (K : CostaGTFlatObliqueControls) :
    CoeOut (CostaGTFlatObliqueProblem K) (CostaGTFlatObliqueC2Problem K) :=
  ⟨CostaGTFlatObliqueProblem.toCostaGTFlatObliqueC2Problem⟩

/-- The exact C²,α estimate on the smaller square.  It controls the function,
its first and second derivatives, and the Hölder seminorm of its full Hessian. -/
def costaGTFlatObliqueConclusion
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueC2Problem K)
    (C : ℝ≥0) : Prop :=
  let R := P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder
  (∀ z ∈ costaGTInnerHalfSquare,
    ‖P.solution z‖ ≤ ((C * R : ℝ≥0) : ℝ) ∧
      ‖P.solutionGradient z‖ ≤ ((C * R : ℝ≥0) : ℝ) ∧
      ‖P.solutionHessian z‖ ≤ ((C * R : ℝ≥0) : ℝ)) ∧
    HolderOnWith (C * R) K.alpha
      P.solutionHessian costaGTInnerHalfSquare


end SteklovLean.Costa
