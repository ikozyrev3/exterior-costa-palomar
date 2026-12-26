module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3000000

/-- A map that is smooth near every point of a compact set admits a globally
C² representative agreeing with it on a uniform closed neighborhood. -/
theorem costa_contDiff_two_localize_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (hK : IsCompact K) (f : E → F)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ δ > 0, ∃ g : E → F, ContDiff ℝ 2 g ∧ EqOn g f (cthickening δ K) := by
  let U := {x : E | ContDiffAt ℝ 2 f x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 2 f x from hx).eventually (by norm_num)
  have hKU : K ⊆ U := by intro x hx; exact hf x hx
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let T := cthickening (δ/2) K
  let V := thickening δ K
  have hTV : T ⊆ V := cthickening_subset_thickening' hδ (half_lt_self hδ) K
  obtain ⟨χ,hχ,hχrange,hχsupport,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) (isOpen_thickening : IsOpen V)
      (isClosed_cthickening : IsClosed T) hTV
  have hχts : tsupport χ ⊆ U := by
    change closure (Function.support χ) ⊆ U
    rw [hχsupport]
    exact (closure_thickening_subset_cthickening δ K).trans hδU
  let g : E → F := fun x => χ x • f x
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (show ContDiffAt ℝ 2 f x from hx)
    · have hx' : x ∉ tsupport χ := fun h => hx (hχts h)
      have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp [g,hy]
  refine ⟨δ/2,half_pos hδ,g,hg,?_⟩
  intro x hx
  change χ x • f x = f x
  rw [(hχone x).mp hx,one_smul]

end SteklovLean.Costa
