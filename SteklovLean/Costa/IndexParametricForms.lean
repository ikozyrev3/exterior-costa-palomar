module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.IndexGraphAreaHessian

@[expose] public section

/-! First and second forms of a parametrized family of surface patches. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- Normal variation of a local parametrization. -/
def indexNormalPatch (X N : ℂ → E) (u : ℂ → ℝ) (t : ℝ) (z : ℂ) : E :=
  X z + (t * u z) • N z

theorem indexNormalPatch_fderiv (X N : ℂ → E) (u : ℂ → ℝ) (t : ℝ) (z : ℂ)
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z)
    (hu : DifferentiableAt ℝ u z) (v : ℂ) :
    fderiv ℝ (indexNormalPatch X N u t) z v =
      fderiv ℝ X z v + (t * u z) • fderiv ℝ N z v +
        (t * fderiv ℝ u z v) • N z := by
  have h := hX.hasFDerivAt.add ((hu.hasFDerivAt.const_mul t).smul hN.hasFDerivAt)
  have he : indexNormalPatch X N u t = X + (fun y ↦ t * u y) • N := rfl
  rw [he, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  abel

/-- If the derivatives of the unit normal are given by the trace-free
shape operator, the varied tangent vectors have the Gram polynomial
used in the area Hessian. -/
theorem indexNormalPatch_gram (X N : ℂ → E) (u : ℂ → ℝ) (z v w : ℂ)
    (e : OrthonormalBasis (Fin 3) ℝ E) (a b : ℝ)
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z)
    (hu : DifferentiableAt ℝ u z)
    (hx0 : fderiv ℝ X z v = e 0) (hx1 : fderiv ℝ X z w = e 1)
    (hn : N z = e 2)
    (hn0 : fderiv ℝ N z v = -(a • e 0) - b • e 1)
    (hn1 : fderiv ℝ N z w = -(b • e 0) + a • e 1) (t : ℝ) :
    let V := fderiv ℝ (indexNormalPatch X N u t) z v
    let W := fderiv ℝ (indexNormalPatch X N u t) z w
    inner ℝ V V * inner ℝ W W - (inner ℝ V W)^2 =
      minimalNormalGram a b (u z) (fderiv ℝ u z v) (fderiv ℝ u z w) t := by
  dsimp only
  have h0 : fderiv ℝ (indexNormalPatch X N u t) z v =
      normalVariationTangent₁ e a b (u z) (fderiv ℝ u z v) t := by
    rw [indexNormalPatch_fderiv _ _ _ _ _ hX hN hu, hx0, hn0, hn]
    unfold normalVariationTangent₁
    module
  have h1 : fderiv ℝ (indexNormalPatch X N u t) z w =
      normalVariationTangent₂ e a b (u z) (fderiv ℝ u z w) t := by
    rw [indexNormalPatch_fderiv _ _ _ _ _ hX hN hu, hx1, hn1, hn]
    unfold normalVariationTangent₂
    module
  rw [h0, h1, normalVariationGram_eq]

/-- The local area Hessian is expressed in the derivatives of the
actual parametrization and its normal field. -/
theorem indexNormalPatch_area_hessian (X N : ℂ → E) (u : ℂ → ℝ) (z v w : ℂ)
    (e : OrthonormalBasis (Fin 3) ℝ E) (a b : ℝ)
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z)
    (hu : DifferentiableAt ℝ u z)
    (hx0 : fderiv ℝ X z v = e 0) (hx1 : fderiv ℝ X z w = e 1)
    (hn : N z = e 2)
    (hn0 : fderiv ℝ N z v = -(a • e 0) - b • e 1)
    (hn1 : fderiv ℝ N z w = -(b • e 0) + a • e 1) :
    deriv (deriv (fun t : ℝ ↦
      let V := fderiv ℝ (indexNormalPatch X N u t) z v
      let W := fderiv ℝ (indexNormalPatch X N u t) z w
      Real.sqrt (inner ℝ V V * inner ℝ W W - (inner ℝ V W)^2))) 0 =
      (fderiv ℝ u z v)^2 + (fderiv ℝ u z w)^2 - 2*(a^2+b^2)*(u z)^2 := by
  simp_rw [indexNormalPatch_gram X N u z v w e a b hX hN hu hx0 hx1 hn hn0 hn1]
  exact minimalNormalGram_area_hessian _ _ _ _ _

/-- Coordinates in an ambient orthonormal frame determine the normal
derivative from its pairings with the frame. -/
theorem indexNormalDerivative_frame (e : OrthonormalBasis (Fin 3) ℝ E)
    (n : E) (a b : ℝ)
    (h0 : inner ℝ (e 0) n = -a) (h1 : inner ℝ (e 1) n = -b)
    (h2 : inner ℝ (e 2) n = 0) : n = -(a • e 0) - b • e 1 := by
  calc
    n = ∑ i : Fin 3, inner ℝ (e i) n • e i := (e.sum_repr' n).symm
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.isValue]
      change inner ℝ (e 0) n • e 0 +
        (inner ℝ (e 1) n • e 1 + (inner ℝ (e 2) n • e 2 + 0)) = _
      rw [h0, h1, h2]
      module

/-- The second tangent direction of the same identity. -/
theorem indexNormalDerivative_frame₂ (e : OrthonormalBasis (Fin 3) ℝ E)
    (n : E) (a b : ℝ)
    (h0 : inner ℝ (e 0) n = -b) (h1 : inner ℝ (e 1) n = a)
    (h2 : inner ℝ (e 2) n = 0) : n = -(b • e 0) + a • e 1 := by
  calc
    n = ∑ i : Fin 3, inner ℝ (e i) n • e i := (e.sum_repr' n).symm
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.isValue]
      change inner ℝ (e 0) n • e 0 +
        (inner ℝ (e 1) n • e 1 + (inner ℝ (e 2) n • e 2 + 0)) = _
      rw [h0, h1, h2]
      module

/-- An orthonormal triple spanning a three-dimensional space. -/
def indexAmbientBasis (v : Fin 3 → E) [FiniteDimensional ℝ E]
    (hv : Orthonormal ℝ v) (hd : Module.finrank ℝ E = 3) : OrthonormalBasis (Fin 3) ℝ E :=
  OrthonormalBasis.mk hv
    (le_of_eq (hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hd])).symm)

theorem indexAmbientBasis_apply (v : Fin 3 → E) [FiniteDimensional ℝ E]
    (hv : Orthonormal ℝ v) (hd : Module.finrank ℝ E = 3) (i : Fin 3) :
    indexAmbientBasis v hv hd i = v i := by
  unfold indexAmbientBasis
  simp only [OrthonormalBasis.coe_mk]

/-- A normal variation can be calculated from three orthonormal vectors
without choosing a global frame. -/
theorem indexNormalPatch_area_hessian_of_frame
    (X N : ℂ → E) (u : ℂ → ℝ) (z v w : ℂ) [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 3) (a b : ℝ)
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z)
    (hu : DifferentiableAt ℝ u z)
    (hv : Orthonormal ℝ ![fderiv ℝ X z v, fderiv ℝ X z w, N z])
    (hn0 : fderiv ℝ N z v = -(a • fderiv ℝ X z v) - b • fderiv ℝ X z w)
    (hn1 : fderiv ℝ N z w = -(b • fderiv ℝ X z v) + a • fderiv ℝ X z w) :
    deriv (deriv (fun t : ℝ ↦
      let V := fderiv ℝ (indexNormalPatch X N u t) z v
      let W := fderiv ℝ (indexNormalPatch X N u t) z w
      Real.sqrt (inner ℝ V V * inner ℝ W W - (inner ℝ V W)^2))) 0 =
      (fderiv ℝ u z v)^2 + (fderiv ℝ u z w)^2 - 2*(a^2+b^2)*(u z)^2 := by
  let e := indexAmbientBasis _ hv hd
  have he (i : Fin 3) : e i = ![fderiv ℝ X z v, fderiv ℝ X z w, N z] i :=
    indexAmbientBasis_apply _ hv hd i
  apply indexNormalPatch_area_hessian X N u z v w e a b hX hN hu
  · simp [he]
  · simp [he]
  · simp [he]
  · simpa [he] using hn0
  · simpa [he] using hn1

/-- The shape and unit-normal identities determine the normal derivative
in a spatial orthonormal frame. -/
theorem indexNormalPatch_area_hessian_of_weingarten
    (X N : ℂ → E) (u : ℂ → ℝ) (z v w : ℂ) [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 3) (a b : ℝ)
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z)
    (hu : DifferentiableAt ℝ u z)
    (hv : Orthonormal ℝ ![fderiv ℝ X z v, fderiv ℝ X z w, N z])
    (hNv : fderiv ℝ N z v ∈
      Submodule.span ℝ {fderiv ℝ X z v, fderiv ℝ X z w})
    (hNw : fderiv ℝ N z w ∈
      Submodule.span ℝ {fderiv ℝ X z v, fderiv ℝ X z w})
    (h00 : inner ℝ (fderiv ℝ X z v) (fderiv ℝ N z v) = -a)
    (h01 : inner ℝ (fderiv ℝ X z w) (fderiv ℝ N z v) = -b)
    (h10 : inner ℝ (fderiv ℝ X z v) (fderiv ℝ N z w) = -b)
    (h11 : inner ℝ (fderiv ℝ X z w) (fderiv ℝ N z w) = a) :
    deriv (deriv (fun t : ℝ ↦
      let V := fderiv ℝ (indexNormalPatch X N u t) z v
      let W := fderiv ℝ (indexNormalPatch X N u t) z w
      Real.sqrt (inner ℝ V V * inner ℝ W W - (inner ℝ V W)^2))) 0 =
      (fderiv ℝ u z v)^2 + (fderiv ℝ u z w)^2 - 2*(a^2+b^2)*(u z)^2 := by
  let e := indexAmbientBasis _ hv hd
  have he (i : Fin 3) : e i = ![fderiv ℝ X z v, fderiv ℝ X z w, N z] i :=
    indexAmbientBasis_apply _ hv hd i
  have hperp (n : E) (hn : n ∈ Submodule.span ℝ
      {fderiv ℝ X z v, fderiv ℝ X z w}) : inner ℝ (N z) n = 0 := by
    have h0 : inner ℝ (N z) (fderiv ℝ X z v) = 0 := by
      simpa using (hv.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0))
    have h1 : inner ℝ (N z) (fderiv ℝ X z w) = 0 := by
      simpa using (hv.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1))
    have hs : Submodule.span ℝ {fderiv ℝ X z v, fderiv ℝ X z w} ≤
        (Submodule.span ℝ {N z})ᗮ := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h0
      · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h1
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hn)
  apply indexNormalPatch_area_hessian_of_frame X N u z v w hd a b hX hN hu hv
  · have hh := indexNormalDerivative_frame e (fderiv ℝ N z v) a b
      (by simpa [he] using h00) (by simpa [he] using h01)
      (by simpa [he] using hperp _ hNv)
    simpa [he] using hh
  · have hh := indexNormalDerivative_frame₂ e (fderiv ℝ N z w) a b
      (by simpa [he] using h10) (by simpa [he] using h11)
      (by simpa [he] using hperp _ hNw)
    simpa [he] using hh

/-- The span of the first two vectors of an orthonormal triple is the
orthogonal complement of its last vector. -/
theorem indexFrame_mem_tangent (v : Fin 3 → E) (hv : Orthonormal ℝ v)
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3)
    (n : E) (hn : inner ℝ (v 2) n = 0) :
    n ∈ Submodule.span ℝ {v 0, v 1} := by
  let e := indexAmbientBasis v hv hd
  have he (i : Fin 3) : e i = v i := indexAmbientBasis_apply v hv hd i
  rw [← e.sum_repr' n]
  simp only [Fin.sum_univ_succ, Fin.isValue]
  change inner ℝ (e 0) n • e 0 +
    (inner ℝ (e 1) n • e 1 + (inner ℝ (e 2) n • e 2 + 0)) ∈ _
  simp only [he, hn, zero_smul, add_zero]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Area Hessian from the four Weingarten pairings and normal
orthogonality of the differentiated normal. -/
theorem indexNormalPatch_area_hessian_of_pairings
    (X N : ℂ → E) (u : ℂ → ℝ) (z v w : ℂ) [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 3) (a b : ℝ)
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z)
    (hu : DifferentiableAt ℝ u z)
    (hv : Orthonormal ℝ ![fderiv ℝ X z v, fderiv ℝ X z w, N z])
    (hnv : inner ℝ (N z) (fderiv ℝ N z v) = 0)
    (hnw : inner ℝ (N z) (fderiv ℝ N z w) = 0)
    (h00 : inner ℝ (fderiv ℝ X z v) (fderiv ℝ N z v) = -a)
    (h01 : inner ℝ (fderiv ℝ X z w) (fderiv ℝ N z v) = -b)
    (h10 : inner ℝ (fderiv ℝ X z v) (fderiv ℝ N z w) = -b)
    (h11 : inner ℝ (fderiv ℝ X z w) (fderiv ℝ N z w) = a) :
    deriv (deriv (fun t : ℝ ↦
      let V := fderiv ℝ (indexNormalPatch X N u t) z v
      let W := fderiv ℝ (indexNormalPatch X N u t) z w
      Real.sqrt (inner ℝ V V * inner ℝ W W - (inner ℝ V W)^2))) 0 =
      (fderiv ℝ u z v)^2 + (fderiv ℝ u z w)^2 - 2*(a^2+b^2)*(u z)^2 := by
  have hv' (n : E) (hn : inner ℝ (N z) n = 0) :
      n ∈ Submodule.span ℝ {fderiv ℝ X z v, fderiv ℝ X z w} := by
    have hh : inner ℝ (![fderiv ℝ X z v, fderiv ℝ X z w, N z] 2) n = 0 := hn
    simpa using indexFrame_mem_tangent _ hv hd n hh
  exact indexNormalPatch_area_hessian_of_weingarten X N u z v w hd a b hX hN hu hv
    (hv' _ hnv) (hv' _ hnw) h00 h01 h10 h11

end SteklovLean.Costa
