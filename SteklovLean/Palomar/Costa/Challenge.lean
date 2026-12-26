module
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# The Costa surface with a free-boundary hole

I. Kozyrev, "The Costa Surface with a Free-Boundary Hole: an Embedded Exterior Free-Boundary Minimal Surface with Three Ends",
Theorem A (`thm:A`), stated with Mathlib only.

The Costa surface is placed so that its saddle point is the origin and its normal there is vertical. For every small `ε > 0` a small
deformation of the part outside the ball of radius `ε`, scaled by `1/ε`, is a connected, orientable, properly embedded minimal surface
outside the open unit ball. It meets the unit sphere orthogonally along one boundary circle and has genus one, two catenoidal ends and one planar
end, the symmetries of the Costa surface, and a compactly supported variation with negative second derivative of area. As `ε → 0` the
deformations converge smoothly to the Costa surface away from the origin.

`CostaBackground` describes the Costa surface and the flow used for the deformation, `CostaTheoremA` is the statement, and
`theorem_A` is the target.
-/
@[expose] public section
open scoped ContDiff ContMDiff Manifold RealInnerProductSpace Topology
noncomputable section
namespace CostaChallenge
open Filter Manifold

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev SurfaceModel : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2) :=
  modelWithCornersEuclideanHalfSpace 2

/-! ### Exterior free-boundary minimal surfaces -/

/-- A smooth immersion of the smooth surface `M`, possibly with boundary, into Euclidean three-space. -/
structure SurfaceImmersion (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] where
  toFun : M → Space
  isImmersion : IsImmersion SurfaceModel 𝓘(ℝ, Space) ∞ toFun

/-- The standard basis of the coordinate plane. -/
def minimalityCoordinateBasis (i : Fin 2) : Plane :=
  EuclideanSpace.single i 1

/-- The immersion in the coordinates of the chart `c`. -/
def SurfaceImmersion.maximalChartParametrization {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M)
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) : Plane → Space :=
  X.toFun ∘ (c.extend SurfaceModel).symm

/-- The normal part of `|f₂|² f₁₁ - ⟪f₁, f₂⟫ (f₁₂ + f₂₁) + |f₁|² f₂₂`, where the indices denote the coordinate derivatives of `f` at `q`.
It is the mean curvature vector multiplied by the determinant of the first fundamental form. The derivatives are taken within the
image of the chart, so they are the one-sided derivatives at a boundary point. -/
noncomputable def parametricMeanCurvatureTraceNumerator
    (f : Plane → Space) (chartTarget : Set Plane) (q : Plane) : Space :=
  let D := fderivWithin ℝ f chartTarget q
  let D2 := fderivWithin ℝ (fun y ↦ fderivWithin ℝ f chartTarget y)
    chartTarget q
  let v₀ := D (minimalityCoordinateBasis 0)
  let v₁ := D (minimalityCoordinateBasis 1)
  let g₀₀ := inner ℝ v₀ v₀
  let g₀₁ := inner ℝ v₀ v₁
  let g₁₁ := inner ℝ v₁ v₁
  let h₀₀ := D2 (minimalityCoordinateBasis 0) (minimalityCoordinateBasis 0)
  let h₀₁ := D2 (minimalityCoordinateBasis 0) (minimalityCoordinateBasis 1)
  let h₁₀ := D2 (minimalityCoordinateBasis 1) (minimalityCoordinateBasis 0)
  let h₁₁ := D2 (minimalityCoordinateBasis 1) (minimalityCoordinateBasis 1)
  let tangent : Submodule ℝ Space := LinearMap.range D.toLinearMap
  let traceNumerator := g₁₁ • h₀₀ - g₀₁ • h₀₁ - g₀₁ • h₁₀ + g₀₀ • h₁₁
  (tangentᗮ).orthogonalProjectionOnto traceNumerator

/-- The mean curvature vanishes at every point, including the boundary points, and in every smooth chart. -/
def IsMinimalImmersion {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) : Prop :=
  ∀ (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2)),
    c ∈ IsManifold.maximalAtlas SurfaceModel ∞ M →
    ∀ p, p ∈ c.source →
      parametricMeanCurvatureTraceNumerator
        (X.maximalChartParametrization c) (c.extend SurfaceModel).target
        ((c.extend SurfaceModel) p) = 0

/-- The free boundary condition at the boundary point `p`. The tangent vector `outwardConormal` has a unit image which is
orthogonal to the unit sphere, and a curve in `M` starts at `p` with the opposite velocity and does not enter the ball.
These data force the image of `outwardConormal` to be `-X p`, the condition `η = -X` of the article. -/
structure ExteriorFreeBoundaryPointData {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) (p : M) where
  boundary_point : SurfaceModel.IsBoundaryPoint p
  position_unit : ‖X.toFun p‖ = 1
  outwardConormal : TangentSpace SurfaceModel p
  conormal_unit :
    ‖mvfderiv SurfaceModel X.toFun p outwardConormal‖ = 1
  freeBoundary_orthogonal : ∀ w : Space,
    (inner ℝ (X.toFun p) w : ℝ) = 0 →
      (inner ℝ (mvfderiv SurfaceModel X.toFun p outwardConormal) w : ℝ) = 0
  inwardCurve : ℝ → M
  inwardCurve_zero : inwardCurve 0 = p
  inwardCurve_ambient_hasDerivWithinAt :
    HasDerivWithinAt (X.toFun ∘ inwardCurve)
      (-(mvfderiv SurfaceModel X.toFun p outwardConormal))
      (Set.Ici 0) 0
  exterior_domain :
    IsLocalMinOn (fun t ↦ ‖X.toFun (inwardCurve t)‖ ^ 2) (Set.Ici 0) 0

/-- The closed exterior `|x| ≥ 1` of the open unit ball. -/
def Exterior : Set Space := {x | 1 ≤ ‖x‖}

/-- The unit sphere. -/
def UnitSphere : Set Space := {x | ‖x‖ = 1}

/-- The closed exterior as a space, the target of the proper map. -/
abbrev ExteriorPoint := {x : Space // x ∈ Exterior}

/-- The immersion as a map into the closed exterior. -/
def exteriorMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (hX : ∀ p, X.toFun p ∈ Exterior) : M → ExteriorPoint :=
  fun p => ⟨X.toFun p, hX p⟩

/-- The immersion maps into the closed exterior, is proper as a map into it, and meets the unit sphere exactly at the boundary
points of `M`. -/
structure ExteriorImmersionData {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) where
  maps_to_exterior : ∀ p, X.toFun p ∈ Exterior
  proper : IsProperMap (exteriorMap X maps_to_exterior)
  unit_sphere_preimage : ∀ p,
    ‖X.toFun p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p

/-- An exterior free-boundary minimal surface (`def:exterior`): a proper minimal immersion into the exterior of the ball which meets the
unit sphere exactly along the boundary, orthogonally, and has a boundary point in every component. The boundary is compact because the
immersion is proper. -/
def IsExteriorFBMS {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) : Prop :=
  ∃ _G : ExteriorImmersionData X, IsMinimalImmersion X ∧
    (∀ p, SurfaceModel.IsBoundaryPoint p → Nonempty (ExteriorFreeBoundaryPointData X p)) ∧
    ∀ p : M, ∃ q : M, ConnectedComponents.mk q = ConnectedComponents.mk p ∧
      SurfaceModel.IsBoundaryPoint q

/-- The surface is moreover embedded. An injective proper immersion is a closed embedding. -/
def IsProperlyEmbeddedExteriorFBMS {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) : Prop :=
  IsExteriorFBMS X ∧ Function.Injective X.toFun

/-- The immersion has a continuous field `N` of unit normals, so the surface is orientable. -/
def HasContinuousUnitNormal {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) : Prop :=
  ∃ N : M → Space, Continuous N ∧ (∀ p, ‖N p‖ = 1) ∧
    ∀ p v, inner ℝ (N p) (mvfderiv SurfaceModel X.toFun p v) = 0

/-! ### The ends -/

/-- The point of the graph of `f` over `x`. -/
def graphPoint (f : Plane → ℝ) (x : Plane) : Space :=
  WithLp.toLp 2 ![x 0, x 1, f x]

/-- The open exterior of a disk in the horizontal coordinate plane. -/
abbrev PositiveExteriorBase (R : ℝ) := {x : Plane // R < ‖x‖}

/-- A regular end of multiplicity one. After the isometry `frame` of the space the open set `endSet` of `M` is the graph of the
smooth function `f` over the exterior of a disk, covered once by the homeomorphism `chart`, and
`f = growth * log r + verticalConstant + O(1/r)`. That `endSet` is an end of `M` is stated in `CostaThreeEndConfiguration`. -/
structure ArticleRegularGraphEnd {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) where
  R : ℝ
  hR : 0 < R
  f : Plane → ℝ
  smooth : ContDiffOn ℝ ∞ f {x : Plane | R < ‖x‖}
  growth : ℝ
  verticalConstant : ℝ
  remainderConstant : ℝ
  remainderConstant_nonneg : 0 ≤ remainderConstant
  value_asymptotic : ∀ x : Plane, R ≤ ‖x‖ →
    |f x - (growth * Real.log ‖x‖ + verticalConstant)| ≤ remainderConstant / ‖x‖
  endSet : Set M
  endSet_open : IsOpen endSet
  chart : PositiveExteriorBase R ≃ₜ endSet
  frame : Space ≃ᵃⁱ[ℝ] Space
  immersion_chart : ∀ x, frame (X.toFun (chart x : M)) = graphPoint f x.1

/-- An end is catenoidal if its logarithmic growth is not zero. -/
def IsCatenoidalArticleEnd {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Prop :=
  E.growth ≠ 0

/-- `f = growth * log r + verticalConstant + ⟪c, x⟫ / r² + O(1/r²)` for some vector `c`. -/
def ArticleRegularGraphEnd.HasPlanarDipoleExpansion {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Prop :=
  ∃ S : ℝ, ∃ c : Plane, ∃ C : ℝ, E.R ≤ S ∧ 0 ≤ C ∧
    ∀ x : Plane, S ≤ ‖x‖ →
    |E.f x - (E.growth * Real.log ‖x‖ + E.verticalConstant +
      inner ℝ c x / ‖x‖ ^ 2)| ≤ C / ‖x‖ ^ 2

/-- A regular end in the sense of Mazet and Mendes: the gradient of `f` is bounded and `f` has the expansion above. -/
def ArticleRegularGraphEnd.IsMazetMendesRegular {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Prop :=
  (∃ S K : ℝ, E.R ≤ S ∧ 0 ≤ K ∧ ∀ x : Plane, S ≤ ‖x‖ →
    ‖fderiv ℝ E.f x‖ ≤ K) ∧ E.HasPlanarDipoleExpansion

/-- The gradient of `f` tends to zero, so in the coordinates of `frame` the limiting tangent plane is horizontal. -/
def ArticleRegularGraphEnd.HasHorizontalGradientLimit {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, ∀ x : Plane, S ≤ ‖x‖ → ‖fderiv ℝ E.f x‖ < ε

/-- A normal of the limiting tangent plane: the vertical vector, carried back by the linear part of `frame`. -/
def ArticleRegularGraphEnd.limitingNormal {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M}
    (E : ArticleRegularGraphEnd X) : Space :=
  E.frame.linearIsometryEquiv.symm (WithLp.toLp 2 ![0, 0, 1])

/-- All ends have limiting tangent planes, and these planes are parallel. -/
def HasParallelLimitingPlanes {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M}
    {ℓ : ℕ} (E : Fin ℓ → ArticleRegularGraphEnd X) : Prop :=
  (∀ i, (E i).HasHorizontalGradientLimit) ∧
    ∃ n : Space, n ≠ 0 ∧ ∀ i, ∃ c : ℝ, c ≠ 0 ∧
      (E i).limitingNormal = c • n

/-- The surface has exactly three ends: they are disjoint and their union is the complement of a compact set. All of them are
regular and parallel, two are catenoidal, and the third one is planar, with zero logarithmic growth. -/
structure CostaThreeEndConfiguration {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) where
  ends : Fin 3 → ArticleRegularGraphEnd X
  pairwiseDisjoint : ∀ ⦃i j : Fin 3⦄, i ≠ j →
    Disjoint (ends i).endSet (ends j).endSet
  exhaustive : ∃ core : Set M, IsCompact core ∧
    ∀ p, p ∉ core ↔ ∃ i, p ∈ (ends i).endSet
  regular : ∀ i, (ends i).IsMazetMendesRegular
  catenoidalIndices : Finset (Fin 3)
  catenoidalCount : catenoidalIndices.card = 2
  catenoidal_iff : ∀ i,
    i ∈ catenoidalIndices ↔ IsCatenoidalArticleEnd (ends i)
  planarIndex : Fin 3
  uniquePlanar : ∀ i, i ∉ catenoidalIndices ↔ i = planarIndex
  planarGrowth : (ends planarIndex).growth = 0
  parallel : HasParallelLimitingPlanes ends

/-! ### The compactification and its genus

`K` is a compact surface with one boundary circle and three marked points (punctures) off the boundary. A disk is glued to the
boundary circle, and the genus is read on the resulting closed surface. The definitions allow `b` circles and `ℓ` punctures. -/

/-- The first singular homology group with rational coefficients. -/
abbrev FirstHomology (M : Type) [TopologicalSpace M] :=
  (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of M))

/-- The first rational homology has dimension `2γ`. For a closed connected orientable surface this says that the genus is `γ`. -/
def HasHomologicalGenus (M : Type) [TopologicalSpace M] (γ : ℕ) : Prop :=
  Nonempty (FirstHomology M ≃ₗ[ℚ] (Fin (2 * γ) → ℚ))

/-- The standard unit circle as a subspace of the Euclidean plane. -/
abbrev UnitCircle := Metric.sphere (0 : Plane) 1

/-- The closed unit disk as a subspace of the Euclidean plane. -/
abbrev ClosedUnitDisk := Metric.closedBall (0 : Plane) 1

/-- The inclusion of the unit circle in the closed unit disk. -/
def circleToDisk (z : UnitCircle) : ClosedUnitDisk :=
  ⟨z.1, Metric.sphere_subset_closedBall z.2⟩

/-- `b` disjoint embedded circles and `ℓ` distinct points off these circles in a compact connected Hausdorff space. -/
structure MarkedCompactificationData (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M] (ℓ b : ℕ) where
  boundary : Set M
  boundaryParam : Fin b → UnitCircle → M
  boundaryParam_continuous : ∀ i, Continuous (boundaryParam i)
  boundaryParam_injective : ∀ i, Function.Injective (boundaryParam i)
  boundaryParam_disjoint : ∀ ⦃i j : Fin b⦄, i ≠ j →
    Disjoint (Set.range (boundaryParam i)) (Set.range (boundaryParam j))
  boundary_eq : boundary = ⋃ i : Fin b, Set.range (boundaryParam i)
  puncture : Fin ℓ → M
  puncture_injective : Function.Injective puncture
  puncture_not_boundary : ∀ i, puncture i ∉ boundary

namespace MarkedCompactificationData
variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] {ℓ b : ℕ}

/-- The disjoint union of the space and of `b` closed disks. -/
abbrev CappingCarrier (M : Type) [TopologicalSpace M] (b : ℕ) :=
  M ⊕ (Fin b × ClosedUnitDisk)

/-- A point of the `i`-th circle is identified with the point of the boundary of the `i`-th disk with the same parameter. -/
def cappingStep (D : MarkedCompactificationData M ℓ b) :
    CappingCarrier M b → CappingCarrier M b → Prop
  | Sum.inl x, Sum.inr (i, z) =>
      ∃ w : UnitCircle, x = D.boundaryParam i w ∧ z = circleToDisk w
  | _, _ => False

/-- The equivalence relation of the gluing: the one generated by `cappingStep`. -/
def cappingSetoid (D : MarkedCompactificationData M ℓ b) :
    Setoid (CappingCarrier M b) where
  r := Relation.EqvGen (cappingStep D)
  iseqv := ⟨fun x => Relation.EqvGen.refl x,
    fun {x y} h => Relation.EqvGen.symm x y h,
    fun {x y z} hxy hyz => Relation.EqvGen.trans x y z hxy hyz⟩

/-- The space with a disk glued to each circle. -/
abbrev CappedSpace (D : MarkedCompactificationData M ℓ b) :=
  Quotient (cappingSetoid D)

/-- The genus of the space with the disks is `γ`. -/
def HasCappedHomologicalGenus (D : MarkedCompactificationData M ℓ b)
    (γ : ℕ) : Prop :=
  HasHomologicalGenus (CappedSpace D) γ

/-- The space without its punctures. -/
abbrev PuncturedCarrier (D : MarkedCompactificationData M ℓ b) :=
  {p : M // ∀ i, p ≠ D.puncture i}

end MarkedCompactificationData

/-- `N` is homeomorphic to `K` without the three punctures, the boundary points of `N` correspond to the single circle, each end
converges to its own puncture, and the genus is one. -/
structure CostaCompactificationBridge
    {N K : Type}
    [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N]
    [IsManifold SurfaceModel ∞ N]
    [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K] [T2Space K]
    {X : SurfaceImmersion N} (E : CostaThreeEndConfiguration X) where
  compactification : MarkedCompactificationData K 3 1
  sourceHomeomorph : N ≃ₜ compactification.PuncturedCarrier
  boundary_exact : ∀ p : N,
    SurfaceModel.IsBoundaryPoint p ↔
      (sourceHomeomorph p).val ∈ compactification.boundary
  endToPuncture : Fin 3 ≃ Fin 3
  end_tendsto_puncture : ∀ i : Fin 3,
    Tendsto
      (fun x : PositiveExteriorBase (E.ends i).R =>
        (sourceHomeomorph ((E.ends i).chart x)).val)
      (Filter.comap
        (fun x : PositiveExteriorBase (E.ends i).R => ‖(x : Plane)‖) atTop)
      (nhds (compactification.puncture (endToPuncture i)))
  genus_one : compactification.HasCappedHomologicalGenus 1

/-! ### The Costa surface -/

/-- The periods `1` and `i` of the square lattice. -/
abbrev CostaPlanePeriods : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent

/-- The square torus `ℂ / ℤ[i]`. -/
abbrev CostaSquareTorus := ℂ ⧸ CostaPlanePeriods.lattice.toAddSubgroup

/-- The covering of the torus by the plane. -/
def costaSquareProjection (z : ℂ) : CostaSquareTorus := z

/-- The saddle point `(1 + i)/2` (`lem:saddle`). -/
def costaSaddle : CostaSquareTorus := costaSquareProjection ((1 + Complex.I) / 2)

/-- The torus without the three points `0`, `1/2`, `i/2`, which correspond to the ends. -/
def costaRegular : Set CostaSquareTorus :=
  {p | p ≠ costaSquareProjection 0 ∧ p ≠ costaSquareProjection (1/2) ∧
    p ≠ costaSquareProjection (Complex.I/2)}

/-- The value `e₁ = ℘(1/2)`. -/
def costaE1 : ℂ := CostaPlanePeriods.weierstrassP (1/2)

/-- The constant `a = 2 √(2π) e₁`. The Gauss map is `g = a / ℘'`. -/
def costaA : ℂ := (2 * Real.sqrt (2 * Real.pi) : ℝ) * costaE1

/-- The Weierstrass forms `((1 - g²)/2, i (1 + g²)/2, g) ℘ dz` of the Costa surface, without `dz`. -/
def costaPhi (z : ℂ) : Fin 3 → ℂ :=
  let p := CostaPlanePeriods.weierstrassP z
  let d := CostaPlanePeriods.derivWeierstrassP z
  ![(p - costaA^2 * p / d^2)/2,
    Complex.I * (p + costaA^2 * p / d^2)/2, costaA * p/d]

/-- The vertical unit vector `e₃`. -/
def costaE3 : Space := WithLp.toLp 2 ![0, 0, 1]

/-- The reflection `σ₁(x₁, x₂, x₃) = (-x₁, x₂, x₃)`. -/
def costaSigmaOne (x : Space) : Space := WithLp.toLp 2 ![-x 0, x 1, x 2]

/-- The reflection `σ₂(x₁, x₂, x₃) = (x₁, -x₂, x₃)`. -/
def costaSigmaTwo (x : Space) : Space := WithLp.toLp 2 ![x 0, -x 1, x 2]

/-- The rotation `τ(x₁, x₂, x₃) = (x₂, x₁, -x₃)`. -/
def costaTau (x : Space) : Space := WithLp.toLp 2 ![x 1, x 0, -x 2]

/-- The Costa surface with its saddle point at the origin, and the flow of Section 3 of the article.

`position` is the parametrization with the Weierstrass forms `costaPhi`. Its derivative is prescribed where `℘' ≠ 0`; the only other
regular point is the saddle, where smoothness is required. `normal` is the Gauss map, equal to `e₃` at the saddle. `field` is the vector
field `η (e₃ - x₃ x / |x|²) + (1 - η - η_∞) ñ + η_∞ ς e₃` with the cutoffs `η = innerCutoff` and `η_∞ = outerCutoff`, the smooth
extension `ñ = normalExtension` of the normal and `ς = endSign`. On the part `|x| ≥ outerRadius` of the surface `ς` is the sign of the
third coordinate of the normal: `+1` on the catenoidal ends and `-1` on the planar end. Near the origin the field is tangent to the
spheres centered there. `flow` is its flow, and `theta` is the normal component of the field on the surface. -/
structure CostaBackground where
  position : CostaSquareTorus → Space
  normal : CostaSquareTorus → Space
  field : Space → Space
  flow : ℝ → Space → Space
  theta : CostaSquareTorus → ℝ
  radius : ℝ
  outerRadius : ℝ
  radius_pos : 0 < radius
  radius_gap : 3 * radius < outerRadius
  innerCutoff : ℝ → ℝ
  outerCutoff : ℝ → ℝ
  normalExtension : Space → Space
  endSign : Space → ℝ
  innerCutoff_smooth : ContDiff ℝ ∞ innerCutoff
  outerCutoff_smooth : ContDiff ℝ ∞ outerCutoff
  innerCutoff_one : ∀ r, 0 ≤ r → r ≤ 2 * radius → innerCutoff r = 1
  innerCutoff_zero : ∀ r, 3 * radius ≤ r → innerCutoff r = 0
  outerCutoff_zero : ∀ r, 0 ≤ r → r ≤ outerRadius → outerCutoff r = 0
  outerCutoff_one : ∀ r, 2 * outerRadius ≤ r → outerCutoff r = 1
  innerCutoff_range : ∀ r, innerCutoff r ∈ Set.Icc 0 1
  outerCutoff_range : ∀ r, outerCutoff r ∈ Set.Icc 0 1
  position_zero : position costaSaddle = 0
  normal_saddle : normal costaSaddle = costaE3
  normal_unit : ∀ p ∈ costaRegular, ‖normal p‖ = 1
  normal_formula : ∀ z : ℂ, costaSquareProjection z ∈ costaRegular →
    normal (costaSquareProjection z) =
      WithLp.toLp 2 ![
        2 * costaA.re * (CostaPlanePeriods.derivWeierstrassP z).re /
          (costaA.re^2 + (CostaPlanePeriods.derivWeierstrassP z).normSq),
        -2 * costaA.re * (CostaPlanePeriods.derivWeierstrassP z).im /
          (costaA.re^2 + (CostaPlanePeriods.derivWeierstrassP z).normSq),
        (costaA.re^2 - (CostaPlanePeriods.derivWeierstrassP z).normSq) /
          (costaA.re^2 + (CostaPlanePeriods.derivWeierstrassP z).normSq)]
  normalExtension_eq : ∀ p ∈ costaRegular, normalExtension (position p) = normal p
  normalExtension_smooth : ContDiff ℝ ∞ normalExtension
  position_smooth : ContDiffOn ℝ ∞ (position ∘ costaSquareProjection)
    (costaSquareProjection ⁻¹' costaRegular)
  position_derivative : ∀ z : ℂ, costaSquareProjection z ∈ costaRegular →
    CostaPlanePeriods.derivWeierstrassP z ≠ 0 → ∀ v : ℂ,
    HasDerivAt (fun t : ℝ ↦ position (costaSquareProjection (z + (t : ℂ)*v)))
      (WithLp.toLp 2 (fun j : Fin 3 ↦ (costaPhi z j * v).re)) 0
  theta_eq : ∀ p ∈ costaRegular, theta p = inner ℝ (field (position p)) (normal p)
  theta_bound : ∀ p ∈ costaRegular, (1/2 : ℝ) ≤ theta p
  endSign_eq : ∀ p ∈ costaRegular, outerRadius ≤ ‖position p‖ →
    endSign (position p) = Real.sign (normal p 2)
  field_smooth : ContDiffOn ℝ ∞ field {x | x ≠ 0}
  field_formula : ∀ x : Space, x ≠ 0 →
    field x = innerCutoff ‖x‖ • (costaE3 - (x 2 / ‖x‖^2) • x) +
      (1 - innerCutoff ‖x‖ - outerCutoff ‖x‖) • normalExtension x +
      (outerCutoff ‖x‖ * endSign x) • costaE3
  field_inner : ∀ x : Space, x ≠ 0 → ‖x‖ ≤ 2 * radius →
    field x = costaE3 - (x 2 / ‖x‖^2) • x
  flow_zero : ∀ x : Space, x ≠ 0 → flow 0 x = x
  flow_ode : ∀ x : Space, x ≠ 0 → ∀ t : ℝ,
    HasDerivAt (fun s ↦ flow s x) (field (flow t x)) t
  flow_nonzero : ∀ x : Space, x ≠ 0 → ∀ t : ℝ, flow t x ≠ 0

/-! ### Theorem A -/

/-- The surface deformed by the function `u`: the point `p` moves along the flow for the time `u p / θ p`. -/
def CostaBackground.deform (D : CostaBackground) (u : CostaSquareTorus → ℝ)
    (p : CostaSquareTorus) : Space := D.flow (u p / D.theta p) (D.position p)

/-- As `ε → 0` the deformed parametrizations converge to `position` with all derivatives, uniformly on compact subsets of the torus
without the ends and the saddle. The derivatives are taken in the coordinate `z` of the covering plane. -/
def CostaBackground.SmoothLimit (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K →
    K ⊆ {z | costaSquareProjection z ∈ costaRegular ∧ costaSquareProjection z ≠ costaSaddle} →
    ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ z ∈ K, ContDiffAt ℝ ∞ (D.deform (u ε) ∘ costaSquareProjection) z) ∧
      ∀ z ∈ K, ‖iteratedFDeriv ℝ n (D.deform (u ε) ∘ costaSquareProjection) z -
        iteratedFDeriv ℝ n (D.position ∘ costaSquareProjection) z‖ < δ

/-- The compact set `L` used in `SmoothLimit` can be chosen for a compact set `K` of the space without the origin: for small `ε` every
point of the Costa surface and every point of the deformed surface in `K` has a parameter in `L`. Together with `SmoothLimit` this is
the smooth convergence of the surfaces on compact subsets of `ℝ³ \ {0}`. -/
def CostaBackground.AmbientLimit (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ) : Prop :=
  ∀ K : Set Space, IsCompact K → 0 ∉ K → ∃ L : Set ℂ, IsCompact L ∧
    L ⊆ {z | costaSquareProjection z ∈ costaRegular ∧ costaSquareProjection z ≠ costaSaddle} ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ costaRegular, ε ≤ ‖D.position p‖ →
      D.position p ∈ K ∨ D.deform (u ε) p ∈ K → p ∈ costaSquareProjection '' L

/-- The set is invariant under `σ₁`, `σ₂` and `τ`, which generate the symmetry group of the Costa surface. -/
def IsCostaSymmetric (s : Set Space) : Prop :=
  costaSigmaOne '' s = s ∧ costaSigmaTwo '' s = s ∧ costaTau '' s = s

/-- The surface is unstable: a smooth family `F t` of homeomorphisms of the space, starting at the identity, preserves the unit sphere
and fixes the surface outside a compact set `K`, and the second derivative at `t = 0` of the area of the image of `K` is negative.
The area is the two-dimensional Hausdorff measure with the Euclidean normalization. -/
def HasNegativeAreaVariation {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold SurfaceModel ∞ N]
    (X : SurfaceImmersion N) : Prop :=
  ∃ K : Set N, IsCompact K ∧ ∃ F : ℝ → Space ≃ₜ Space,
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ F p.1 p.2) ∧ F 0 = Homeomorph.refl Space ∧
    (∀ t, (F t) '' UnitSphere = UnitSphere) ∧
    (∀ t p, p ∉ K → F t (X.toFun p) = X.toFun p) ∧
    deriv (deriv (fun t : ℝ =>
      ((MeasureTheory.Measure.euclideanHausdorffMeasure 2)
        ((F t) '' (X.toFun '' K))).toReal)) 0 < 0

/-- The conclusion of Theorem A for the background `D`. There are `ε₀ > 0`, `C` and functions `u ε` with `|u ε| ≤ C ε min(|x|, 1)` such
that for `0 < ε < ε₀` the deformation by `u ε` of the part `|x| ≥ ε` of the Costa surface, scaled by `1/ε`, is a connected orientable
properly embedded exterior free-boundary minimal surface `X` with the symmetries of the Costa surface, two catenoidal ends and one
planar end, one boundary circle and genus one, and `X` is unstable. The deformations converge smoothly to the Costa surface on compact subsets
of `ℝ³ \ {0}` as `ε → 0`. -/
def CostaTheoremAFor (D : CostaBackground) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∃ u : ℝ → CostaSquareTorus → ℝ,
    D.SmoothLimit u ∧ D.AmbientLimit u ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      (∀ p ∈ costaRegular, ε ≤ ‖D.position p‖ →
        |u ε p| ≤ C * ε * min ‖D.position p‖ 1) ∧
      ∃ N : Type, ∃ _ : TopologicalSpace N,
        ∃ _ : ChartedSpace (EuclideanHalfSpace 2) N,
        ∃ _ : IsManifold SurfaceModel ∞ N,
        ∃ _ : ConnectedSpace N, ∃ _ : T2Space N, ∃ _ : SecondCountableTopology N,
        ∃ X : SurfaceImmersion N,
        IsProperlyEmbeddedExteriorFBMS X ∧ HasContinuousUnitNormal X ∧
        IsCostaSymmetric (Set.range X.toFun) ∧
        (∃ E : CostaThreeEndConfiguration X,
          ∃ K : Type, ∃ _ : TopologicalSpace K, ∃ _ : CompactSpace K,
          ∃ _ : ConnectedSpace K, ∃ _ : T2Space K, Nonempty (CostaCompactificationBridge (K := K) E)) ∧
        HasNegativeAreaVariation X ∧
        Set.range (fun p : N ↦ ε • X.toFun p) =
          D.deform (u ε) '' {p | p ∈ costaRegular ∧ ε ≤ ‖D.position p‖}

/-- **Theorem A of the article**: the Costa surface and the flow exist, and the conclusion holds for them. -/
def CostaTheoremA : Prop := ∃ D : CostaBackground, CostaTheoremAFor D

/-- The target. The proof is in the Solution. -/
theorem theorem_A : CostaTheoremA := by
  sorry

end CostaChallenge
