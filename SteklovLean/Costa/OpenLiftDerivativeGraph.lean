module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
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
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Closed derivative graphs for compact carriers read only on an open lift.
No extension across the boundary of the lift is required. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set
open scoped Topology NNReal

section Generic
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def openLiftReading (S : Set E) (π : S → X) : C(X, F) →ₗ[ℝ] (E → F) := by
  classical
  exact {
    toFun := fun f z => if hz : z ∈ S then f (π ⟨z, hz⟩) else 0
    map_add' := by
      intro f g
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    map_smul' := by
      intro a f
      funext z
      by_cases hz : z ∈ S <;> simp [hz] }

omit [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace F] in
lemma openLiftReading_mem (S : Set E) (π : S → X) (f : C(X, F)) (z : S) :
    openLiftReading S π f z = f (π z) := by
  classical
  simp only [openLiftReading, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left z.property]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace F] in
lemma openLiftReading_tendstoUniformly {ι : Type*} {l : Filter ι}
    {u : ι → C(X, F)} {v : C(X, F)} (hu : Tendsto u l (𝓝 v))
    (S : Set E) (π : S → X) :
    TendstoUniformly (fun i => openLiftReading S π (u i)) (openLiftReading S π v) l := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hu) ε hε] with i hi z
  by_cases hz : z ∈ S
  · simp only [openLiftReading, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hz]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := v) (g := u i) (π ⟨z, hz⟩))
      (by simpa only [dist_comm] using hi)
  · simpa only [openLiftReading, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hz, dist_self] using hε

omit [CompleteSpace F] in
lemma openLift_hasFDerivAt_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    (S : Set E) (hS : IsOpen S) (π : S → X)
    {u : ι → C(X, F)} {v : C(X, F)}
    {D : ι → C(X, E →L[ℝ] F)} {A : C(X, E →L[ℝ] F)}
    (hu : Tendsto u l (𝓝 v)) (hD : Tendsto D l (𝓝 A))
    (h : ∀ i (z : S), HasFDerivAt (openLiftReading S π (u i)) (D i (π z)) z.val)
    (z : S) : HasFDerivAt (openLiftReading S π v) (A (π z)) z.val := by
  classical
  have hd := (openLiftReading_tendstoUniformly hD S π).tendstoUniformlyOn (s := S)
  have hf : ∀ i x, x ∈ S → HasFDerivAt (openLiftReading S π (u i))
      (openLiftReading S π (D i) x) x := by
    intro i x hx
    simpa only [openLiftReading, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hx] using h i ⟨x, hx⟩
  have hv : ∀ x, x ∈ S → Tendsto (fun i => openLiftReading S π (u i) x) l
      (𝓝 (openLiftReading S π v x)) := by
    intro x hx
    simp only [openLiftReading, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hx]
    exact ((ContinuousMap.evalCLM (R := ℝ) (π ⟨x, hx⟩)).continuous.tendsto v).comp hu
  have he := hasFDerivAt_of_tendstoUniformlyOn hS hd hf hv z.property
  simpa only [openLiftReading_mem] using he

def openLiftDerivativeGraph (S : Set E) (π : S → X) :
    Submodule ℝ (C(X, F) × C(X, E →L[ℝ] F)) where
  carrier := {p | ∀ z : S, HasFDerivAt (openLiftReading S π p.1) (p.2 (π z)) z.val}
  zero_mem' := by
    intro z
    change HasFDerivAt (openLiftReading S π 0) 0 z.val
    rw [map_zero]
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : F) z.val
  add_mem' := by
    intro p q hp hq z
    simpa only [Prod.fst_add, Prod.snd_add, map_add, ContinuousMap.add_apply] using (hp z).add (hq z)
  smul_mem' := by
    intro a p hp z
    simpa only [Prod.smul_fst, Prod.smul_snd, map_smul, ContinuousMap.smul_apply] using (hp z).const_smul a

omit [CompleteSpace F] in
lemma openLiftDerivativeGraph_isClosed (S : Set E) (hS : IsOpen S) (π : S → X) :
    IsClosed (openLiftDerivativeGraph (F := F) S π :
      Set (C(X, F) × C(X, E →L[ℝ] F))) := by
  let : PseudoMetricSpace (C(X, F) × C(X, E →L[ℝ] F)) := inferInstance
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp hq
  exact openLift_hasFDerivAt_of_tendsto S hS π
    ((continuous_fst.tendsto q).comp hq) ((continuous_snd.tendsto q).comp hq) hp


omit [CompactSpace X] [CompleteSpace F] in
/-- Density prevents independent derivative data on unread boundary points. -/
lemma openLiftDerivativeGraph_derivative_unique (S : Set E) (π : S → X)
    (hπ : DenseRange π) {f : C(X, F)} {D A : C(X, E →L[ℝ] F)}
    (hD : (f, D) ∈ openLiftDerivativeGraph S π)
    (hA : (f, A) ∈ openLiftDerivativeGraph S π) : D = A := by
  apply ContinuousMap.coe_injective
  apply hπ.equalizer D.continuous A.continuous
  funext z
  exact (hD z).unique (hA z)

end Generic
end SteklovLean.Costa
