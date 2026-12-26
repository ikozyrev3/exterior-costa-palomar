module

public import SteklovLean.Costa.FlowHeightFlatHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal Topology

/-- A pointwise limit of uniformly Hölder maps retains the same Hölder
constant on the domain. -/
theorem costaHolderOnWith_pointwise_limit
    {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (S : Set X) (α C : ℝ≥0) (f : ℕ → X → Y)
    (hholder : ∀ n, HolderOnWith C α (f n) S)
    (hpoint : ∀ x ∈ S, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y)) :
    ∃ g : X → Y, (∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∧
      HolderOnWith C α g S := by
  classical
  let g : X → Y := fun x => if hx : x ∈ S then Classical.choose (hpoint x hx) else 0
  have hg : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    intro x hx
    simpa [g,hx] using Classical.choose_spec (hpoint x hx)
  refine ⟨g,hg,?_⟩
  have he := costaHolderOnWith_of_dist_bound S α (C:ℝ) g (by
    intro x hx y hy
    have ht : Tendsto (fun n => dist (f n x) (f n y)) atTop (𝓝 (dist (g x) (g y))) := (hg x hx).dist (hg y hy)
    exact le_of_tendsto ht (Filter.Eventually.of_forall (fun n => (hholder n).dist_le hx hy)))
  simpa using he


end SteklovLean.Costa
