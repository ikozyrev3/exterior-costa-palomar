module

public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.MeridianActualChartFrontier
public import SteklovLean.Costa.UniformBoundaryHessianTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal Topology Manifold
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The fixed GT boundary interval has an actual physical-boundary reading.
Its Lipschitz constant is at most the hole scale, uniformly in the assembled
chart and source. -/
theorem costaActualGTChart_boundaryReading_lipschitz
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hr : s < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      ∃ q : costaGTBoundaryInterval → CostaPhysicalHoleBoundary s,
        (∀ x, (q x).val = costaTorusProjection
          (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x.val,0))) ∧
        LipschitzWith (Real.toNNReal s) q := by
  obtain ⟨a,ha,hpoints⟩ := costaActualGTChartAssembly_boundary_points H α K
  let e := min a (costaPhysicalHoleFrontierRadius H)
  refine ⟨e,lt_min ha (costaPhysicalHoleFrontierRadius_pos H),?_⟩
  intro s hs hse hr
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro u t₀ W
  have hsA : s < a := hse.trans_le (min_le_left _ _)
  have hsF : s < costaPhysicalHoleFrontierRadius H := hse.trans_le (min_le_right _ _)
  let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
  have hsq (x : costaGTBoundaryInterval) : (x.val,0) ∈ costaGTOuterHalfSquare := by
    change x.val ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
    exact ⟨x.property,by norm_num⟩
  have hex (x : costaGTBoundaryInterval) : ∃ q : CostaPhysicalHoleBoundary s,
      q.val = costaTorusProjection (ψ (x.val,0)) := by
    obtain ⟨_,p,hp,hpoint⟩ := hpoints s hs hsA hr u t₀ W x.val x.property
    have hlevel := (costaRegularExterior_boundary_iff H s hs hr hsF p).mp hp
    have hpos : ‖costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = s := by
      change ‖s⁻¹ • costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = 1 at hlevel
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)] at hlevel
      have hh := congrArg (fun x => s*x) hlevel
      simpa [← mul_assoc,hs.ne'] using hh
    have hfront : p.val ∈ frontier (costaPhysicalHoleDomain s) := by
      rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs hsF]
      exact ⟨p.property.1,hpos⟩
    exact ⟨⟨p.val,hfront⟩,hpoint⟩
  let q : costaGTBoundaryInterval → CostaPhysicalHoleBoundary s := fun x => Classical.choose (hex x)
  have hq (x : costaGTBoundaryInterval) : (q x).val = costaTorusProjection (ψ (x.val,0)) :=
    Classical.choose_spec (hex x)
  have hgraph := W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth W.acceleration_bound t₀ W.speed_lower
  have hmap := costaGTPhysicalArticleMap_lipschitzOn_scaled s W.rho hs W.rho_pos W.rho_le
    W.gamma t₀ W.chart W.speed_upper hgraph
  have hρ := W.rho_pos
  have hcoeff : (Real.toNNReal (12 * s * W.rho / Real.pi) : ℝ) ≤ s := by
    rw [Real.coe_toNNReal _ (by positivity)]
    apply (div_le_iff₀ Real.pi_pos).2
    have hh := mul_le_mul_of_nonneg_left W.rho_le hs.le
    nlinarith [Real.pi_gt_three]
  refine ⟨q,hq,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have ht := costaTorusProjection_lipschitz.dist_le_mul (ψ (x.val,0)) (ψ (y.val,0))
  have hh := hmap.dist_le_mul (x.val,0) (hsq x) (y.val,0) (hsq y)
  have hxy : dist ((x.val,0) : CostaGTPlane) (y.val,0) = dist x y := by
    simp [Prod.dist_eq,Subtype.dist_eq]
  rw [Subtype.dist_eq,hq x,hq y,Real.coe_toNNReal _ hs.le]
  exact (ht.trans (by simpa [hxy] using hh)).trans
    (mul_le_mul_of_nonneg_right hcoeff dist_nonneg)

/-- A scale-weighted Hölder estimate on the physical boundary transfers
without loss of powers to any boundary reading whose Lipschitz constant is
at most the same scale. -/
theorem costaScaledBoundaryData_reading_holder
    {X : Type*} [PseudoMetricSpace X] (s : ℝ) (hs : 0 < s) (α : ℝ≥0)
    (K : ℝ) (q : X → CostaPhysicalHoleBoundary s)
    (hq : LipschitzWith (Real.toNNReal s) q)
    (g : C(CostaPhysicalHoleBoundary s,ℂ)) (hg : MemHolder α g)
    (hsize : costaScaledHolderSize s α g ≤ K*s^3) :
    (∀ x, ‖g (q x)‖ ≤ K*s^3) ∧
      HolderOnWith (Real.toNNReal (K*s^3)) α (fun x => g (q x)) Set.univ := by
  have hpow : 0 ≤ s ^ (α : ℝ) := Real.rpow_nonneg hs.le _
  have hsemi : s ^ (α : ℝ) * (nnHolderNorm α g : ℝ) ≤ K*s^3 := by
    have hh : 0 ≤ ‖g‖ := norm_nonneg _
    unfold costaScaledHolderSize at hsize
    linarith
  have hsup : ‖g‖ ≤ K*s^3 := by
    unfold costaScaledHolderSize at hsize
    have hh : 0 ≤ s ^ (α : ℝ) * (nnHolderNorm α g : ℝ) := by positivity
    linarith
  constructor
  · intro x
    exact (g.norm_coe_le_norm (q x)).trans hsup
  · apply costaHolderOnWith_of_dist_bound
    intro x _ y _
    have hqdist : dist (q x) (q y) ≤ s * dist x y := by
      simpa [Real.coe_toNNReal _ hs.le] using hq.dist_le_mul x y
    have hqpow := Real.rpow_le_rpow dist_nonneg hqdist (NNReal.coe_nonneg α)
    have hh := hg.holderWith.dist_le (q x) (q y)
    calc
      _ ≤ (nnHolderNorm α g : ℝ) * (s * dist x y) ^ (α : ℝ) :=
        hh.trans (mul_le_mul_of_nonneg_left hqpow (NNReal.coe_nonneg _))
      _ = (s ^ (α : ℝ) * (nnHolderNorm α g : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow hs.le dist_nonneg]
        ring
      _ ≤ K*s^3 * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hsemi (Real.rpow_nonneg dist_nonneg _)

end SteklovLean.Costa
