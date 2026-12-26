module

public import SteklovLean.Costa.FlatTorusLocalMetric

@[expose] public section

/-! Local normed-valued Lipschitz estimates for the actual quotient metric. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Topology
open scoped Topology Manifold ContDiff NNReal

/-- A genuine normed-valued ambient C¹ function is locally Lipschitz for the flat torus
quotient distance. No assertion about intrinsic boundary distance is used. -/
lemma costaTorus_contMDiffAt_locally_lipschitz
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : CostaParameterTorus → F) (q : CostaParameterTorus)
    (hG : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) 1 G q) :
    ∃ U : Set CostaParameterTorus, IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K G U := by
  obtain ⟨V, hV, hq, L, hL, _, hproj, _, hdist⟩ :=
    costaTorus_exists_isometric_lift_neighborhood q
  have hG' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) 1 G
      (costaTorusProjection (L q)) := by rwa [hproj q hq]
  have hF : ContDiffAt ℝ 1 (G ∘ costaTorusProjection) (L q) :=
    (hG'.comp (L q) ((contMDiff_costaTorusProjection (L q)).of_le (by simp))).contDiffAt
  obtain ⟨K, t, ht, hFt⟩ := hF.exists_lipschitzOnWith
  have hpull : V ∩ L ⁻¹' t ∈ 𝓝 q :=
    inter_mem (hV.mem_nhds hq) ((hL.continuousAt (hV.mem_nhds hq)).preimage_mem_nhds ht)
  obtain ⟨U, hUsub, hUopen, hUq⟩ := _root_.mem_nhds_iff.mp hpull
  refine ⟨U, hUopen, hUq, K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp r hr
  have hpV := (hUsub hp).1
  have hrV := (hUsub hr).1
  calc
    dist (G p) (G r) = dist ((G ∘ costaTorusProjection) (L p))
        ((G ∘ costaTorusProjection) (L r)) := by
      simp only [Function.comp_apply, hproj p hpV, hproj r hrV]
    _ ≤ K * dist (L p) (L r) := hFt.dist_le_mul (L p) (hUsub hp).2 (L r) (hUsub hr).2
    _ = K * dist p r := by rw [hdist p hpV r hrV]

end SteklovLean.Costa
