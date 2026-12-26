module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.BoundaryJetPullback

@[expose] public section

/-! Genuine one-sided normal derivatives of full weighted-source values on
actual inward normal rays. The source is never extended through the hole. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open Filter Set
open scoped Topology ContDiff Manifold NNReal

section Generic
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompactSpace X] in
lemma hasDerivWithinAt_Ici_open_lift_ray
    (U T : Set E) (hU : IsOpen U) (hUT : U ⊆ T) (π : T → X) (hπ : Continuous π)
    (f : C(X, F)) (D : C(X, E →L[ℝ] F))
    (hd : ∀ z : U, HasFDerivAt
      (openLiftReading U (fun y => π ⟨y.val, hUT y.property⟩) f)
      (D (π ⟨z.val, hUT z.property⟩)) z.val)
    (z : E) (hz : z ∈ T) (v : E) (δ : ℝ) (hδ : 0 < δ)
    (henter : ∀ t ∈ Ioo 0 δ, z + t • v ∈ U) :
    HasDerivWithinAt (fun t : ℝ => openLiftReading T π f (z + t • v))
      (D (π ⟨z, hz⟩) v) (Ici 0) 0 := by
  let c : ℝ → E := fun t => z + t • v
  have hc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hc0 : c 0 = z := by simp only [c, zero_smul, add_zero]
  have hcD (t : ℝ) : HasDerivAt c v t := by
    simpa only [c, one_smul, id_eq] using! ((hasDerivAt_id t).smul_const v).const_add z
  have hcT : MapsTo c (Ioo 0 δ) T := fun t ht => hUT (henter t ht)
  let A : C(X, F) := ⟨fun x => D x v, D.continuous.clm_apply continuous_const⟩
  have hcont (g : C(X, F)) : ContinuousWithinAt (openLiftReading T π g ∘ c) (Ioo 0 δ) 0 := by
    have hg : ContinuousWithinAt (openLiftReading T π g) T (c 0) := by
      rw [hc0]
      exact openLiftReading_continuousOn T π hπ g z hz
    exact hg.comp hc.continuousAt.continuousWithinAt hcT
  have hdc (t : ℝ) (ht : t ∈ Ioo 0 δ) :
      HasDerivAt (openLiftReading T π f ∘ c) (openLiftReading T π A (c t)) t := by
    have hct : c t ∈ U := henter t ht
    have hclosed := (hd ⟨c t, hct⟩).congr_of_eventuallyEq
      (openLiftReading_restrict_eventuallyEq U T hU hUT π f hct)
    have he := hclosed.comp_hasDerivAt t (hcD t)
    rw [show openLiftReading T π A (c t) = A (π ⟨c t, hUT hct⟩) from
      openLiftReading_mem T π A ⟨c t, hUT hct⟩]
    exact he
  have hlim : Tendsto (fun t => openLiftReading T π A (c t)) (𝓝[>] (0 : ℝ))
      (𝓝 (D (π ⟨z, hz⟩) v)) := by
    have h := hcont A
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hδ] at h
    have he : openLiftReading T π A (c 0) = D (π ⟨z, hz⟩) v := by
      rw [hc0, show openLiftReading T π A z = A (π ⟨z, hz⟩) from openLiftReading_mem T π A ⟨z, hz⟩]
      rfl
    change Tendsto (fun t => openLiftReading T π A (c t)) (𝓝[>] (0 : ℝ))
      (𝓝 (openLiftReading T π A (c 0))) at h
    rw [he] at h
    exact h
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioo 0 δ) (fun t ht => (hdc t ht).differentiableAt.differentiableWithinAt)
    (hcont f) (Ioo_mem_nhdsGT hδ)
  have heq : (fun t => deriv (openLiftReading T π f ∘ c) t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => openLiftReading T π A (c t)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact (hdc t ht).deriv
  exact hlim.congr' heq.symm

end Generic


end SteklovLean.Costa
