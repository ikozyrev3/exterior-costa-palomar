module

public import SteklovLean.Costa.IndexRegularExterior

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff Manifold

/-- Boundary points of the constructed exterior atlas are precisely the
physical sphere level. -/
theorem costaRegularExterior_boundary_iff
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaExteriorAtlasRadius hHM)
    (hεfront : ε < costaPhysicalHoleFrontierRadius hHM) (q : costaRegularExteriorSet ε) :
    letI := costaExteriorChartedSpace hHM ε hε hερ
    letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
    CostaChallenge.SurfaceModel.IsBoundaryPoint q ↔ ‖costaRegularExteriorPosition ε q‖ = 1 := by
  letI := costaExteriorChartedSpace hHM ε hε hερ
  letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
  let d := costaExteriorAtlasChart hHM ε hε hερ q
  have hs := costaExteriorAtlasChart_spec hHM ε hε hερ q
  let a := costaHalfChart (costaRegularExteriorSet ε) d q hs.2.1
  have ha : a ∈ atlas (EuclideanHalfSpace 2) (costaRegularExteriorSet ε) :=
    ⟨q, rfl⟩
  have hq : q ∈ a.source := hs.1
  rw [CostaChallenge.SurfaceModel.isBoundaryPoint_iff_of_mem_atlas
    (show (∞ : ℕ∞ω) ≠ 0 by simp) ha hq]
  have hp : (CostaChallenge.SurfaceModel (a q)) 0 = (d q.val).1 := by
    have h := costaHalfChart_forward_eq _ d q hs.2.1 q hq
    change ((𝓡∂ 2) ((𝓡∂ 2).symm (costaPairPlane (d q.val)))) 0 = _
    rw [h]
    exact costaPairPlane_zero _
  have he : (a.extend CostaChallenge.SurfaceModel).target =
      CostaChallenge.SurfaceModel.symm ⁻¹' a.target ∩ range CostaChallenge.SurfaceModel :=
    OpenPartialHomeomorph.extend_target a
  rw [he]
  have hOp : IsOpen (CostaChallenge.SurfaceModel.symm ⁻¹' a.target) :=
    a.open_target.preimage CostaChallenge.SurfaceModel.continuous_symm
  change CostaChallenge.SurfaceModel (a q) ∈ frontier _ ↔ _
  have hf' := frontier_inter_open_inter (s := range CostaChallenge.SurfaceModel) hOp
  rw [inter_comm (range _) _] at hf'
  have hfr : CostaChallenge.SurfaceModel (a q) ∈ frontier
      (CostaChallenge.SurfaceModel.symm ⁻¹' a.target ∩ range CostaChallenge.SurfaceModel) ↔
      CostaChallenge.SurfaceModel (a q) ∈ frontier (range CostaChallenge.SurfaceModel) := by
    have hh := congrArg (fun S : Set CostaChallenge.Plane => CostaChallenge.SurfaceModel (a q) ∈ S) hf'
    have hy : CostaChallenge.SurfaceModel (a q) ∈
        CostaChallenge.SurfaceModel.symm ⁻¹' a.target := by
      change CostaChallenge.SurfaceModel.symm (CostaChallenge.SurfaceModel (a q)) ∈ a.target
      rw [CostaChallenge.SurfaceModel.left_inv]
      exact a.map_source hq
    simpa only [mem_inter_iff, hy, and_true] using iff_of_eq hh
  rw [hfr]
  change _ ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (CostaChallenge.SurfaceModel (a q)) 0 ↔ _
  rw [hp]
  have hds : 0 ≤ (d q.val).1 := (hs.2.1 _ hs.1).mp q.property
  have heps : (d q.val).1 = 0 ↔ ‖costaEuclideanTorusMap
      (⟨q.val, q.property.1⟩ : costaRegularTorusOpen)‖ = ε := by
    have hqreg := q.property.1
    have hsource : q.val ∈ d.source := hs.1
    let T : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
    have hEq : costaRegularExteriorSet ε ∩ d.source = d ⁻¹' T ∩ d.source := by
      ext x
      simp only [mem_inter_iff, mem_preimage, T, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨fun h => ⟨(hs.2.1 _ h.2).1 h.1, h.2⟩,
        fun h => ⟨(hs.2.1 _ h.2).2 h.1, h.2⟩⟩
    have hfront : q.val ∈ frontier (costaRegularExteriorSet ε) ↔
        (d q.val).1 = 0 := by
      have h₁ := frontier_inter_open_inter (s := costaRegularExteriorSet ε) d.open_source
      have h₂ := frontier_inter_open_inter (s := d ⁻¹' T) d.open_source
      have h₃ := d.preimage_frontier T
      rw [hEq] at h₁
      have h₄ : frontier T = {p : ℝ × ℝ | p.1 = 0} := by
        have he := isOpenMap_fst.preimage_frontier_eq_frontier_preimage
          (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) (Ici 0)
        have ht : T = (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ici 0 := by ext <;> simp [T]
        rw [ht, ← he, frontier_Ici]
        ext p
        simp
      rw [h₄] at h₃
      have hh := congrArg (fun S : Set CostaParameterTorus => q.val ∈ S) h₁
      have hh' := congrArg (fun S : Set CostaParameterTorus => q.val ∈ S) h₂
      have hh'' := congrArg (fun S : Set CostaParameterTorus => q.val ∈ S) h₃
      simp only [mem_inter_iff, hsource, and_true, mem_preimage, mem_ofPred_eq] at hh hh' hh''
      simp only [true_and] at hh''
      exact (iff_of_eq hh).symm.trans ((iff_of_eq hh').trans
        ((iff_of_eq hh'').symm))
    have hregfront : q.val ∈ frontier (costaRegularExteriorSet ε) ↔
        q.val ∈ frontier (costaPhysicalHoleDomain ε) := by
      have hh := frontier_inter_open_inter (s := costaPhysicalHoleDomain ε)
        isOpen_costaRegularTorusDomain
      rw [inter_comm (costaPhysicalHoleDomain ε) _] at hh
      have hh' := congrArg (fun S : Set CostaParameterTorus => q.val ∈ S) hh
      simpa only [mem_inter_iff, q.property.1, and_true, costaRegularExteriorSet] using iff_of_eq hh'
    have hf := costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε
      hεfront
    rw [← hfront, hregfront, hf]
    change (q.val ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q.val = ε) ↔ _
    exact ⟨fun h => h.2, fun h => ⟨q.property.1, h⟩⟩
  change 0 = (d q.val).1 ↔ _
  rw [eq_comm (a := (0 : ℝ)), heps]
  change ‖costaEuclideanTorusMap ⟨q.val, q.property.1⟩‖ = ε ↔
    ‖ε⁻¹ • costaEuclideanTorusMap ⟨q.val, q.property.1⟩‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  constructor <;> intro h <;> field_simp at * <;> nlinarith


end SteklovLean.Costa
