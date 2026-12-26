module

public import SteklovLean.Costa.IndexExteriorConnected

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Topology CostaChallenge Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

/-- The planar, lower and upper poles in the actual square quotient. -/
def costaMarkedPole : Fin 3 → CostaParameterTorus :=
  ![0,((1/2:ℂ) : CostaParameterTorus),((Complex.I/2:ℂ) : CostaParameterTorus)]

theorem costaMarkedPole_injective : Function.Injective costaMarkedPole := by
  have h1 : ((1/2:ℂ) : CostaParameterTorus) ≠ 0 :=
    fun h => half_not_mem_squareLattice ((QuotientAddGroup.eq_zero_iff _).mp h)
  have h2 : ((Complex.I/2:ℂ) : CostaParameterTorus) ≠ 0 :=
    fun h => I_half_not_mem_squareLattice ((QuotientAddGroup.eq_zero_iff _).mp h)
  have h12 : ((1/2:ℂ) : CostaParameterTorus) ≠ ((Complex.I/2:ℂ) : CostaParameterTorus) := by
    intro h
    apply omega_not_mem_squareLattice
    have hi := squareLattice.add_mem (QuotientAddGroup.eq_iff_sub_mem.mp h) squarePeriods.ω₂_mem_lattice
    convert! hi using 1
    simp [omega,squarePeriods]
    ring
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h1 hij).elim | exact (h1 hij.symm).elim
    | exact (h2 hij).elim | exact (h2 hij.symm).elim
    | exact (h12 hij).elim | exact (h12 hij.symm).elim

theorem costaRegular_iff_avoid_marked (q : CostaParameterTorus) :
    q ∈ costaRegularTorusDomain ↔ ∀ i, q ≠ costaMarkedPole i := by
  constructor
  · rintro ⟨h0,h1,h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exact fun h => ⟨h 0,h 1,h 2⟩

theorem costaMarkedPole_not_regular (i : Fin 3) : costaMarkedPole i ∉ costaRegularTorusDomain :=
  fun h => (costaRegular_iff_avoid_marked _).mp h i rfl

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
  (hr : s < costaExteriorAtlasRadius H) (hf : s < costaPhysicalHoleFrontierRadius H)

include H hs hf in
/-- The compact physical domain is precisely the closure of the regular source. -/
theorem costaRegularExterior_closure :
    closure (costaRegularExteriorSet s) = costaPhysicalHoleDomain s := by
  refine subset_antisymm (closure_minimal inter_subset_right (costaPhysicalHoleDomain_isClosed s)) ?_
  intro x hx
  by_cases h : x ∈ costaRegularTorusDomain
  · exact subset_closure ⟨h,hx⟩
  have hi : x ∈ interior (costaPhysicalHoleDomain s) := by
    by_contra hn
    have hb : x ∈ frontier (costaPhysicalHoleDomain s) := ⟨subset_closure hx,hn⟩
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs hf] at hb
    exact h hb.1
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨y,⟨hy,hy'⟩,hyreg⟩ := mem_closure_iff_nhds.mp (dense_costaRegularTorusDomain x)
    (U ∩ costaPhysicalHoleDomain s) (inter_mem hU (mem_interior_iff_mem_nhds.mp hi))
  exact ⟨y,hy,hyreg,hy'⟩

include H hs hf in
theorem costaPhysicalHoleCarrier_connected (hc : ConnectedSpace (costaRegularExteriorSet s)) :
    ConnectedSpace (CostaPhysicalHoleCarrier s) := by
  apply isConnected_iff_connectedSpace.mp
  rw [← costaRegularExterior_closure H s hs hf]
  exact (isConnected_iff_connectedSpace.mpr hc).closure

def costaPhysicalPole (hr : s < costaExteriorAtlasRadius H) (i : Fin 3) : CostaPhysicalHoleCarrier s :=
  ⟨costaMarkedPole i,by
    rw [costaPhysicalHoleDomain_eq_physical H s (hr.trans_le (costaExteriorAtlasRadius_le H))]
    exact fun h => costaMarkedPole_not_regular i h.1⟩

/-- Identify the Challenge unit circle with the angular source of the physical boundary. -/
def costaUnitCircleAngle : CostaChallenge.UnitCircle ≃ₜ AddCircle (2 * Real.pi) :=
  (show CostaChallenge.UnitCircle ≃ₜ Circle from
    costaEndPlaneCoordinate.toHomeomorph.subtype (by
      intro x
      change x ∈ Metric.sphere (0:Plane) 1 ↔ costaEndPlaneCoordinate x ∈ Metric.sphere (0:ℂ) 1
      simp)).trans AddCircle.homeomorphCircle'.symm

variable (e : AddCircle (2 * Real.pi) ≃ₜ CostaExteriorBoundaryLevel s)

/-- Physical boundary parametrization in the compact torus with the hole. -/
def costaMarkedBoundary (hr : s < costaExteriorAtlasRadius H)
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaExteriorBoundaryLevel s)
    (z : CostaChallenge.UnitCircle) : CostaPhysicalHoleCarrier s :=
  let q := costaExteriorBoundaryInclusion H s hr (e (costaUnitCircleAngle z))
  ⟨q.val,q.property.2⟩

include H hr in
theorem costaMarkedBoundary_range :
    range (costaMarkedBoundary H s hr e) =
      {q : CostaPhysicalHoleCarrier s | q.val ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q.val = s} := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(e (costaUnitCircleAngle z)).val.property,(e (costaUnitCircleAngle z)).property⟩
  · rintro ⟨hq,hq'⟩
    let p : CostaExteriorBoundaryLevel s := ⟨⟨q.val,hq⟩,hq'⟩
    refine ⟨costaUnitCircleAngle.symm (e.symm p),?_⟩
    apply Subtype.ext
    change (e (costaUnitCircleAngle (costaUnitCircleAngle.symm (e.symm p)))).val.val = q.val
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

/-- The actual three poles and the actual spherical boundary in the
closed physical carrier, in the vocabulary of the standalone statement. -/
def costaMarkedExterior (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H)
    (hf : s < costaPhysicalHoleFrontierRadius H)
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaExteriorBoundaryLevel s)
    [ConnectedSpace (CostaPhysicalHoleCarrier s)] :
    MarkedCompactificationData (CostaPhysicalHoleCarrier s) 3 1 where
  boundary := {q | q.val ∈ frontier (costaPhysicalHoleDomain s)}
  boundaryParam := fun _ => costaMarkedBoundary H s hr e
  boundaryParam_continuous := by
    intro i
    exact (continuous_subtype_val.comp ((continuous_costaExteriorBoundaryInclusion H s hr).comp
      (e.continuous.comp costaUnitCircleAngle.continuous))).subtype_mk _
  boundaryParam_injective := by
    intro i x y h
    have hv := congrArg Subtype.val h
    exact costaUnitCircleAngle.injective (e.injective (Subtype.ext (Subtype.ext hv)))
  boundaryParam_disjoint := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  boundary_eq := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs hf]
    simp only [iUnion_const,costaMarkedBoundary_range,mem_ofPred_eq]
  puncture := costaPhysicalPole H s hr
  puncture_injective := fun _ _ h => costaMarkedPole_injective (congrArg Subtype.val h)
  puncture_not_boundary := by
    intro i h
    change costaMarkedPole i ∈ frontier (costaPhysicalHoleDomain s) at h
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs hf] at h
    exact costaMarkedPole_not_regular i h.1

variable [ConnectedSpace (CostaPhysicalHoleCarrier s)]

/-- Removing the three marked poles recovers the original exterior, point for point. -/
def costaMarkedExteriorSource (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H)
    (hf : s < costaPhysicalHoleFrontierRadius H)
    (e : AddCircle (2 * Real.pi) ≃ₜ CostaExteriorBoundaryLevel s) :
    costaRegularExteriorSet s ≃ₜ (costaMarkedExterior H s hs hr hf e).PuncturedCarrier where
  toFun p := ⟨⟨p.val,p.property.2⟩,fun i h =>
    (costaRegular_iff_avoid_marked _).mp p.property.1 i (congrArg Subtype.val h)⟩
  invFun q := ⟨q.val.val,(costaRegular_iff_avoid_marked _).mpr
    (fun i h => q.property i (Subtype.ext h)),q.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem costaMarkedExteriorSource_dense :
    DenseRange (fun p => (costaMarkedExteriorSource H s hs hr hf e p).val) := by
  intro q
  apply closure_subtype.mpr
  have hq := q.property
  change q.val ∈ costaPhysicalHoleDomain s at hq
  have hmem := (Set.ext_iff.mp (costaRegularExterior_closure H s hs hf) q.val).mpr hq
  apply closure_mono _ hmem
  intro x hx
  exact ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩

theorem costaMarkedExterior_boundary_exact (p : costaRegularExteriorSet s) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    SurfaceModel.IsBoundaryPoint p ↔
      (costaMarkedExteriorSource H s hs hr hf e p).val ∈ (costaMarkedExterior H s hs hr hf e).boundary := by
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  rw [costaRegularExterior_boundary_iff H s hs hr hf]
  change ‖s⁻¹ • costaEuclideanTorusMap (⟨p.val,p.property.1⟩ : costaRegularTorusOpen)‖ = 1 ↔
    p.val ∈ frontier (costaPhysicalHoleDomain s)
  rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs hf,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  constructor
  · intro h
    refine ⟨p.property.1,?_⟩
    have hh := congrArg (fun x : ℝ => s*x) h
    change ‖costaEuclideanTorusMap (⟨p.val,p.property.1⟩ : costaRegularTorusOpen)‖ = s
    simpa [← mul_assoc,mul_inv_cancel₀ hs.ne'] using hh
  · rintro ⟨_,h⟩
    change s⁻¹ * costaTorusPositionNorm p.val = 1
    rw [h,inv_mul_cancel₀ hs.ne']

end SteklovLean.Costa
