module

public import SteklovLean.Costa.FlowHeightCurry

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem costaPlaneHessianCurry_norm (T : ContinuousMultilinearMap ℝ
    (fun _ : Fin 2 => CostaGTPlane) ℝ) :
    ‖costaPlaneHessianCurry T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ (T.curryLeft v)‖ ≤ ‖T‖ * ‖v‖
  rw [(continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).norm_map,
    ← ContinuousMultilinearMap.curryLeft_norm T]
  exact T.curryLeft.le_opNorm v

theorem costaPlaneHessianCurry_dist (T U : ContinuousMultilinearMap ℝ
    (fun _ : Fin 2 => CostaGTPlane) ℝ) :
    ‖costaPlaneHessianCurry T - costaPlaneHessianCurry U‖ ≤ ‖T-U‖ := by
  have he : costaPlaneHessianCurry (T-U) = costaPlaneHessianCurry T - costaPlaneHessianCurry U := by exact map_sub costaPlaneHessianCurry T U
  rw [← he]
  exact costaPlaneHessianCurry_norm (T-U)


end SteklovLean.Costa
