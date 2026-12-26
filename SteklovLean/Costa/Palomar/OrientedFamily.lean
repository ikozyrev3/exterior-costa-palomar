module

public import SteklovLean.Costa.ConstructedExteriorFBMS
public import SteklovLean.Costa.ConstructedGeometricFamily
public import SteklovLean.Costa.ExteriorUnitNormal

@[expose] public section

/-!
# The geometric family with a continuous unit normal field

The surfaces of the family live on the regular exterior, on which every immersion has a unit normal field.
-/

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped NNReal Topology ContDiff Manifold
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- The immersion has a continuous field of unit normals, so the surface is orientable. -/
def HasContinuousUnitNormalField {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) : Prop :=
  ∃ N : M → Space, Continuous N ∧ (∀ p, ‖N p‖ = 1) ∧
    ∀ p v, inner ℝ (N p) (mvfderiv SurfaceModel X.toFun p v) = 0

/-- `costaGeometricFamily` with a continuous unit normal field on every surface. -/
def costaOrientedFamily (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ) (C r : ℝ) : Prop :=
  ∀ ε ∈ Ioo 0 r,
    (∀ p ∈ costaRegular, ε ≤ ‖D.position p‖ → |u ε p| ≤ C * ε * min ‖D.position p‖ 1) ∧
    ∃ N : Type, ∃ _ : TopologicalSpace N,
      ∃ _ : ChartedSpace (EuclideanHalfSpace 2) N,
      ∃ _ : IsManifold SurfaceModel ∞ N,
      ∃ _ : ConnectedSpace N, ∃ _ : T2Space N, ∃ _ : SecondCountableTopology N,
      ∃ X : SurfaceImmersion N,
      IsProperlyEmbeddedExteriorFBMS X ∧ HasContinuousUnitNormalField X ∧
      IsCostaSymmetric (Set.range X.toFun) ∧
      (∃ E : CostaThreeEndConfiguration X,
        ∃ K : Type, ∃ _ : TopologicalSpace K, ∃ _ : CompactSpace K,
        ∃ _ : ConnectedSpace K, ∃ _ : T2Space K, Nonempty (CostaCompactificationBridge (K := K) E)) ∧
      Set.range (fun p : N ↦ ε • X.toFun p) =
        D.deform (u ε) '' {p | p ∈ costaRegular ∧ ε ≤ ‖D.position p‖}

/-- The solved family with the whole geometric conclusion and a unit normal field. -/
theorem costaArticle_constructed_orientedFamily
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∃ v : ℝ → CostaSquareTorus → ℝ,
      (∀ s ∈ Ioo 0 r, costaSolvedDisplacement H D α M s (v s)) ∧
      costaOrientedFamily D v (2*M) r := by
  classical
  obtain ⟨δ,M,hδ,hM,K,hK,hfamily⟩ :=
    costaArticle_constructed_exteriorFBMS H α hp hl D ha he N I O
  have hcut : 0 < costaUniformSequenceCutoff H :=
    lt_min (half_pos (costaWeightedHoleBoundaryRadius_pos H)) (half_pos (costaArticleScaleRadius_pos H))
  let r := min δ (costaUniformSequenceCutoff H)
  have hr : 0 < r := lt_min hδ hcut
  let P := fun (s : ℝ) (v : CostaSquareTorus → ℝ) =>
      (∀ p ∈ costaRegular, s ≤ ‖D.position p‖ →
        |v p| ≤ (2*M) * s * min ‖D.position p‖ 1) ∧
      ∃ T : Type, ∃ _ : TopologicalSpace T,
        ∃ _ : ChartedSpace (EuclideanHalfSpace 2) T,
        ∃ _ : IsManifold SurfaceModel ∞ T,
        ∃ _ : ConnectedSpace T, ∃ _ : T2Space T, ∃ _ : SecondCountableTopology T,
        ∃ X : SurfaceImmersion T,
        IsProperlyEmbeddedExteriorFBMS X ∧ HasContinuousUnitNormalField X ∧
        IsCostaSymmetric (Set.range X.toFun) ∧
        (∃ E : CostaThreeEndConfiguration X,
          ∃ L : Type, ∃ _ : TopologicalSpace L, ∃ _ : CompactSpace L,
          ∃ _ : ConnectedSpace L, ∃ _ : T2Space L, Nonempty (CostaCompactificationBridge (K := L) E)) ∧
        Set.range (fun p : T ↦ s • X.toFun p) =
          D.deform v '' {p | p ∈ costaRegular ∧ s ≤ ‖D.position p‖}
  have hsel : ∀ s : ℝ, ∃ v, s ∈ Ioo 0 r → costaSolvedDisplacement H D α M s v ∧ P s v := by
    intro s
    by_cases hs : s ∈ Ioo 0 r
    swap
    · exact ⟨0,fun h => (hs h).elim⟩
    let e : CostaSmallParameter (costaUniformSequenceCutoff H) :=
      ⟨s,hs.1,(lt_min_iff.mp hs.2).2⟩
    obtain ⟨he₁,hdata⟩ := hfamily e (lt_min_iff.mp hs.2).1
    letI := costaExteriorChartedSpace H e.val e.property.1 he₁
    letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 he₁
    obtain ⟨hconn,hcompact,u,hu,heq,hbd,Y,_,hy,hsym,hends,hrange⟩ := hdata
    refine ⟨costaChallengeWeightedValue H e.val e.property.1 K.alpha u.val,fun _ => ⟨?_,?_⟩⟩
    · rw [← hK]
      exact ⟨e,rfl,u,hu,heq,rfl⟩
    have hnormal : HasContinuousUnitNormalField Y := by
      obtain ⟨n,hn⟩ := exterior_exists_unitNormalField H e.val e.property.1 he₁ Y
      exact ⟨n,hn.smooth.continuous,hn.unit,hn.normal⟩
    refine ⟨hbd,costaRegularExteriorSet e.val,inferInstance,inferInstance,inferInstance,
      hconn,inferInstance,inferInstance,Y,hy,hnormal,hsym,?_,hrange⟩
    let G := Classical.choice hends
    obtain ⟨hc,A,F,_,_,hb,hcap,ht⟩ := hcompact
    letI := hc
    obtain ⟨σ,hσ⟩ := ht Y hy G
    exact ⟨G,CostaPhysicalHoleCarrier e.val,inferInstance,inferInstance,hc,inferInstance,
      ⟨⟨A,F,hb,σ,hσ,costaCapped_genus_one A hcap⟩⟩⟩
  choose v hv using hsel
  exact ⟨r,M,hr,hM,v,fun s hs => (hv s hs).1,fun s hs => (hv s hs).2⟩

end SteklovLean.Costa
