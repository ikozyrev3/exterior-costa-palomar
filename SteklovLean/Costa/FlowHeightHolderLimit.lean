module

public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.FlowHeightUniformCurry

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

theorem costaHolderOnWith_of_pointwise_limit {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    (S : Set X) (α C : ℝ≥0) (F : ℕ → X → Y) (G : X → Y)
    (hF : ∀ n, HolderOnWith C α (F n) S)
    (hlim : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    HolderOnWith C α G S := by
  intro x hx y hy
  have hbound (n : ℕ) : dist (F n x) (F n y) ≤ C * dist x y ^ (α:ℝ) :=
    ((hF n).dist_le hx hy)
  have ht : Tendsto (fun n => dist (F n x) (F n y)) atTop (𝓝 (dist (G x) (G y))) :=
    (hlim x hx).dist (hlim y hy)
  have h := le_of_tendsto ht (Eventually.of_forall hbound)
  rw [edist_dist,edist_dist]
  simpa only [ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg]
    using ENNReal.ofReal_le_ofReal h


theorem costaPlaneHessianCurry_holder {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (α C : ℝ≥0)
    (g : X → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (hg : HolderOnWith C α g S) :
    HolderOnWith C α (fun x => costaPlaneHessianCurry (g x)) S := by
  let : SeminormedAddCommGroup (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : PseudoMetricSpace (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    SeminormedAddCommGroup.toPseudoMetricSpace
  have hdist (x y : CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :
      dist x y = ‖x-y‖ := by exact dist_eq_norm x y
  have hh : ∀ x ∈ S, ∀ y ∈ S,
      dist (costaPlaneHessianCurry (g x)) (costaPlaneHessianCurry (g y)) ≤
        (C:ℝ) * dist x y ^ (α:ℝ) := by
    intro x hx y hy
    rw [hdist]
    apply (costaPlaneHessianCurry_dist _ _).trans
    simpa [dist_eq_norm] using hg.dist_le hx hy
  have hc := costaHolderOnWith_of_dist_bound S α (C:ℝ)
    (fun x => costaPlaneHessianCurry (g x)) hh
  simpa using hc


end SteklovLean.Costa
