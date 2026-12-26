module

public import SteklovLean.Costa.FlatTorusLocalLipschitz

@[expose] public section

/-! Explicit product-coordinate adapter for the actual quotient metric. -/
noncomputable section
namespace SteklovLean.Costa
open Set Manifold
open scoped Topology NNReal ContDiff Manifold

lemma costaTorus_contMDiffAt_real_prod_locally_lipschitz
    (G : CostaParameterTorus → ℝ × ℝ) (q : CostaParameterTorus)
    (hG : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) 1 G q) :
    ∃ U : Set CostaParameterTorus, IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K G U := by
  have hp := (contMDiffAt_prod_module_iff G).mp hG
  obtain ⟨V, hV, hqV, K, hK⟩ := costaTorus_contMDiffAt_locally_lipschitz
    (fun p => (G p).1) q hp.1
  obtain ⟨W, hW, hqW, L, hL⟩ := costaTorus_contMDiffAt_locally_lipschitz
    (fun p => (G p).2) q hp.2
  refine ⟨V ∩ W, hV.inter hW, ⟨hqV, hqW⟩, max K L, ?_⟩
  exact (hK.mono inter_subset_left).prodMk (hL.mono inter_subset_right)

lemma costaTorus_smooth_real_chart_locally_lipschitz
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (q : CostaParameterTorus) (hqs : q ∈ d.source) :
    ∃ U : Set CostaParameterTorus, IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K d U := by
  have hdq : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) 1 (fun p => d p) q :=
    (hd.contMDiffAt (d.open_source.mem_nhds hqs)).of_le (by simp)
  exact costaTorus_contMDiffAt_real_prod_locally_lipschitz (fun p => d p) q hdq

end SteklovLean.Costa
