module

public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

/-! A component of a closed exterior must meet its boundary if its
nonboundary points have ambient neighbourhoods in the exterior. -/
namespace SteklovLean.Costa
open Set Filter
open scoped Topology

theorem component_meets_boundary_of_closedEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [PreconnectedSpace Y]
    (f : X → Y) (hf : Topology.IsClosedEmbedding f)
    (B : Set X)
    (hlocal : ∀ x ∉ B, ∀ U : Set X, IsOpen U → x ∈ U → f '' U ∈ 𝓝 (f x))
    (hout : ∃ y, y ∉ Set.range f) (x : X) :
    ∃ b ∈ B, b ∈ connectedComponent x := by
  classical
  by_contra hn
  have hdis : ∀ b ∈ connectedComponent x, b ∉ B := by
    intro b hb hB
    exact hn ⟨b, hB, hb⟩
  have hc : IsClosed (f '' connectedComponent x) :=
    hf.isClosedMap _ isClosed_connectedComponent
  have ho : IsOpen (f '' connectedComponent x) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨b, hb, rfl⟩
    exact hlocal b (hdis b hb) _ isOpen_connectedComponent hb
  have hx : f x ∈ f '' connectedComponent x := ⟨x, mem_connectedComponent, rfl⟩
  have hall : f '' connectedComponent x = Set.univ :=
    (isClopen_iff.mp (show IsClopen (f '' connectedComponent x) from ⟨hc, ho⟩)).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨_, hx⟩)
  obtain ⟨y, hy⟩ := hout
  have hy' : y ∈ f '' connectedComponent x := hall.symm ▸ Set.mem_univ y
  obtain ⟨b, _, hb⟩ := hy'
  exact hy ⟨b, hb⟩

end SteklovLean.Costa
