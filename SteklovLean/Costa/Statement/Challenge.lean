module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import SteklovLean.Palomar.Costa.Definitions

@[expose] public section

/-! # Standalone Costa statement; pinned-source SHA-256: `d44a1c195b8429a9b6145c6502814c9819e7249ecf1e958eda0bc90533324e42`. -/
open scoped ContDiff ContMDiff Manifold RealInnerProductSpace Topology
noncomputable section
namespace CostaChallenge
open Filter Manifold
theorem SurfaceImmersion.contMDiff_two {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) :
  ContMDiff SurfaceModel 𝓘(ℝ, Space) 2 X.toFun :=
  X.isImmersion.contMDiff.of_le (by norm_num)
/-! A smooth global unit normal is the concrete coorientation datum used in
the cited exterior stability theory. We state it on the actual tangent map;
we do not silently identify it with a topological orientability class. -/
/-! The following local calculation is the metric density of a scalar graph
in its standard coordinates. It does not identify this density with a
Hausdorff-area integral for a general embedded surface. -/
theorem minimalityGramDeterminant_pos_of_injective
    (D : Plane →L[ℝ] Space) (hD : Function.Injective D) :
    0 < inner ℝ (D (minimalityCoordinateBasis 0))
          (D (minimalityCoordinateBasis 0)) *
        inner ℝ (D (minimalityCoordinateBasis 1))
          (D (minimalityCoordinateBasis 1)) -
        (inner ℝ (D (minimalityCoordinateBasis 0))
          (D (minimalityCoordinateBasis 1))) ^ 2 := by
  let e₀ := minimalityCoordinateBasis 0
  let e₁ := minimalityCoordinateBasis 1
  let v₀ := D e₀
  let v₁ := D e₁
  have he₀ : e₀ ≠ 0 := by simp [e₀, minimalityCoordinateBasis]
  have he₁ : e₁ ≠ 0 := by simp [e₁, minimalityCoordinateBasis]
  have hv₀ : v₀ ≠ 0 := by
    intro hv
    exact he₀ (hD (by simpa [v₀] using hv))
  have hv₁ : v₁ ≠ 0 := by
    intro hv
    exact he₁ (hD (by simpa [v₁] using hv))
  have hnotParallel : ‖v₁‖ • v₀ ≠ ‖v₀‖ • v₁ := by
    intro h
    have hbase : ‖v₁‖ • e₀ = ‖v₀‖ • e₁ :=
      hD (by simpa [v₀, v₁] using h)
    have hcoord := congrArg (fun x : Plane => x.ofLp 0) hbase
    have : ‖v₁‖ = 0 := by
      simpa [e₀, e₁, minimalityCoordinateBasis] using hcoord
    exact hv₁ (norm_eq_zero.mp this)
  have hnotAntiparallel : ‖-v₁‖ • v₀ ≠ ‖v₀‖ • -v₁ := by
    intro h
    have hbase : ‖-v₁‖ • e₀ = ‖v₀‖ • -e₁ :=
      hD (by simpa [v₀, v₁] using h)
    have hcoord := congrArg (fun x : Plane => x.ofLp 0) hbase
    have : ‖-v₁‖ = 0 := by
      simpa [e₀, e₁, minimalityCoordinateBasis] using hcoord
    exact hv₁ (norm_eq_zero.mp (by simpa using this))
  have hupper : inner ℝ v₀ v₁ < ‖v₀‖ * ‖v₁‖ :=
    (inner_lt_norm_mul_iff_real).2 hnotParallel
  have hlower : -inner ℝ v₀ v₁ < ‖v₀‖ * ‖v₁‖ := by
    have hneg := (inner_lt_norm_mul_iff_real (x := v₀) (y := -v₁)).2
      hnotAntiparallel
    simpa using hneg
  have habs : |inner ℝ v₀ v₁| < ‖v₀‖ * ‖v₁‖ :=
    abs_lt.mpr ⟨by linarith, hupper⟩
  have hsq : (inner ℝ v₀ v₁) ^ 2 < (‖v₀‖ * ‖v₁‖) ^ 2 := by
    have hsqabs : |inner ℝ v₀ v₁| ^ 2 < (‖v₀‖ * ‖v₁‖) ^ 2 :=
      (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 habs
    simpa only [sq_abs] using hsqabs
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [hsq]
theorem SurfaceImmersion.exists_maximalChart_injective_coordinateDerivative
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2),
      c ∈ IsManifold.maximalAtlas SurfaceModel ∞ M ∧
      p ∈ c.source ∧
      Function.Injective
        (fderivWithin ℝ (X.toFun ∘ (c.extend SurfaceModel).symm)
          (c.extend SurfaceModel).target ((c.extend SurfaceModel) p)) := by
  let h := X.isImmersion.isImmersionAt p
  let c := h.domChart
  let e := c.extend SurfaceModel
  let b := h.codChart
  let v := b.extend (𝓘(ℝ, Space))
  let S := e.target
  let q := e p
  let f : Plane → Space := X.toFun ∘ e.symm
  let ι : Plane →L[ℝ] Plane × h.complement :=
    ContinuousLinearMap.inl ℝ Plane h.complement
  let L : Plane →L[ℝ] Space := h.equiv.toContinuousLinearMap.comp ι
  have hc : c ∈ IsManifold.maximalAtlas SurfaceModel ∞ M := by
    exact h.domChart_mem_maximalAtlas
  have hp : p ∈ c.source := h.mem_domChart_source
  have hpE : p ∈ e.source := by
    simpa [e, OpenPartialHomeomorph.extend_source] using hp
  have hq : q ∈ S := by
    exact e.map_source hpE
  have hUniqueOn : UniqueDiffOn ℝ S := by
    dsimp [S, e]
    simpa [Set.inter_comm] using SurfaceModel.uniqueDiffOn_preimage c.open_target
  have hUnique : UniqueDiffWithinAt ℝ S q := hUniqueOn.uniqueDiffWithinAt hq
  have hMaps : Set.MapsTo f S b.source := by
    intro z hz
    have hz' : e.symm z ∈ c.source := by
      simpa [e, OpenPartialHomeomorph.extend_source] using e.symm.map_source hz
    exact h.source_subset_preimage_source hz'
  have hCodomainPoint : f q ∈ b.source := hMaps hq
  have hcOne : c ∈ IsManifold.maximalAtlas SurfaceModel 1 M := by
    exact (IsManifold.maximalAtlas_subset_of_le (m := 1) (n := ∞)
      (by norm_num)) hc
  have heMD : MDifferentiableOn (𝓘(ℝ, Plane)) SurfaceModel e.symm S :=
    mdifferentiableOn_extend_symm hcOne
  have hXMD : MDifferentiable SurfaceModel (𝓘(ℝ, Space)) X.toFun :=
    X.isImmersion.contMDiff.mdifferentiable (by norm_num)
  have hfMD : MDifferentiableWithinAt (𝓘(ℝ, Plane)) (𝓘(ℝ, Space)) f S q := by
    change MDifferentiableWithinAt (𝓘(ℝ, Plane)) (𝓘(ℝ, Space))
      (X.toFun ∘ e.symm) S q
    exact MDifferentiableAt.comp_mdifferentiableWithinAt q
      (hXMD (e.symm q)) (heMD q hq)
  have hf : DifferentiableWithinAt ℝ f S q :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp hfMD
  have hvMD : MDifferentiableOn (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) v b.source :=
    (b.contMDiffOn_extend h.codChart_mem_maximalAtlas).mdifferentiableOn (by norm_num)
  have hv : DifferentiableWithinAt ℝ v b.source (f q) :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp (hvMD (f q) hCodomainPoint)
  have hLinearInjective : Function.Injective L := by
    apply h.equiv.injective.comp
    intro x y hxy
    simpa [ι] using congrArg Prod.fst hxy
  have hCharts : Set.EqOn (v ∘ f) L S := by
    intro z hz
    have hw := h.writtenInCharts hz
    simpa [v, f, L, ι, c, b, e, Function.comp_apply] using hw
  have hDerivative : fderivWithin ℝ (v ∘ f) S q = L := by
    rw [fderivWithin_congr' hCharts hq]
    exact L.hasFDerivAt.hasFDerivWithinAt.fderivWithin hUnique
  let A : Space →L[ℝ] Space := fderivWithin ℝ v b.source (f q)
  let D : Plane →L[ℝ] Space := fderivWithin ℝ f S q
  have hChain : L = A.comp D := by
    exact hDerivative.symm.trans (fderivWithin_comp q hv hf hMaps hUnique)
  have hD : Function.Injective D := by
    intro x y hxy
    apply hLinearInjective
    calc
      L x = A (D x) := by rw [hChain]; rfl
      _ = A (D y) := by rw [hxy]
      _ = L y := by rw [hChain]; rfl
  refine ⟨c, hc, hp, ?_⟩
  simpa [f, D, S, q, e] using hD
namespace ExteriorFreeBoundaryPointData
variable {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M} {p : M}
    (G : ExteriorFreeBoundaryPointData X p)
theorem ambientConormal_mem_radialSpan :
    mvfderiv SurfaceModel X.toFun p G.outwardConormal ∈
      ℝ ∙ X.toFun p := by
  let K : Submodule ℝ Space := ℝ ∙ X.toFun p
  have hu : mvfderiv SurfaceModel X.toFun p G.outwardConormal ∈
      Kᗮᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hwp : (inner ℝ (X.toFun p) w : ℝ) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    exact G.freeBoundary_orthogonal w hwp
  have hproj : K.HasOrthogonalProjection := inferInstance
  rw [K.orthogonal_orthogonal] at hu
  exact hu
end ExteriorFreeBoundaryPointData
/-! Source `def:exterior`: proper minimal exterior immersion, exact spherical boundary, orthogonality, compact boundary, and boundary in every component. -/
namespace ExteriorImmersionData
variable {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M} (G : ExteriorImmersionData X)
theorem exteriorMap_isClosedEmbedding (hxinj : Function.Injective X.toFun) :
    Topology.IsClosedEmbedding (exteriorMap X G.maps_to_exterior) := by
  have hinj : Function.Injective (exteriorMap X G.maps_to_exterior) := by
    intro p q hpq
    apply hxinj
    exact congrArg Subtype.val hpq
  have hclosed : IsClosedMap (exteriorMap X G.maps_to_exterior) :=
    (isProperMap_iff_isClosedMap_of_inj G.proper.continuous hinj).mp G.proper
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    G.proper.continuous hinj hclosed
end ExteriorImmersionData
theorem IsProperlyEmbeddedExteriorFBMS.ambient_isClosedEmbedding
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] {X : SurfaceImmersion M}
    (h : IsProperlyEmbeddedExteriorFBMS X) :
    Topology.IsClosedEmbedding X.toFun := by
  rcases h with ⟨hfbms, hinj⟩
  rcases hfbms with ⟨G, _, _, _⟩
  have hexterior : IsClosed Exterior := by
    change IsClosed {x : Space | 1 ≤ ‖x‖}
    exact isClosed_Ici.preimage continuous_norm
  have hinclusion : Topology.IsClosedEmbedding
      ((↑) : ExteriorPoint → Space) :=
    Topology.IsClosedEmbedding.subtypeVal hexterior
  change Topology.IsClosedEmbedding
    (fun p : M => ((exteriorMap X G.maps_to_exterior p : ExteriorPoint) : Space))
  exact hinclusion.comp (G.exteriorMap_isClosedEmbedding hinj)
/-! The measures below are defined from the actual embedded image, not supplied
as independent Riemannian data. Their identification with the article's
coordinate Riemannian integrals is the surface area formula bridge. -/

/-! The genus is invariant under homeomorphisms. -/
def firstHomologyHomeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) : FirstHomology M ≃ₗ[ℚ] FirstHomology N :=
  (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv
theorem homologicalGenus_homeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (g : ℕ) : HasHomologicalGenus M g ↔ HasHomologicalGenus N g := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(firstHomologyHomeomorph e).symm.trans h⟩
  · rintro ⟨h⟩
    exact ⟨(firstHomologyHomeomorph e).trans h⟩
/-! ### Compactification data and actual disk capping
This is only the topological layer: a compact connected Hausdorff carrier,
embedded disjoint boundary circles and distinct off-boundary punctures. It
does not identify these data with ends of a minimal immersion.
-/
instance unitCircleCompactSpace : CompactSpace UnitCircle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
namespace MarkedCompactificationData
variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] {ℓ b : ℕ}
def cappedInclusion (D : MarkedCompactificationData M ℓ b) (x : M) :
    CappedSpace D :=
  Quotient.mk (cappingSetoid D) (Sum.inl x)
def capDiskInclusion (D : MarkedCompactificationData M ℓ b)
    (i : Fin b) (z : ClosedUnitDisk) : CappedSpace D :=
  Quotient.mk (cappingSetoid D) (Sum.inr (i, z))
theorem boundary_is_glued (D : MarkedCompactificationData M ℓ b)
    (i : Fin b) (z : UnitCircle) :
    cappedInclusion D (D.boundaryParam i z) =
      capDiskInclusion D i (circleToDisk z) := by
  apply Quotient.sound
  change Relation.EqvGen (cappingStep D) _ _
  exact Relation.EqvGen.rel _ _ ⟨z, rfl, rfl⟩
end MarkedCompactificationData
/-! A compactification bridge for the output surface. The source is
homeomorphic to the compact carrier with exactly the three end-punctures
removed; its manifold boundary is exactly the single marked circle. The
specified end charts converge to the corresponding punctures, and genus is
measured after capping that actual boundary circle. -/
/-! ### The Costa existence statement
The background records the square-lattice Weierstrass differential and the
cutoff flow used in the paper. The existence conclusion quantifies over the
actual surface with boundary and its compactification. -/


end CostaChallenge


