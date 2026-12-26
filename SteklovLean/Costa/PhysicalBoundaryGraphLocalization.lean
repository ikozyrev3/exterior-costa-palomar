module

public import SteklovLean.Costa.PhysicalHoleFrontier
public import SteklovLean.Costa.SaddleGraphNormalAgreement
public import SteklovLean.Costa.SaddleRescaledGraphBoundary

@[expose] public section

/-! Every sufficiently small point of the actual physical-hole boundary is
represented in the genuine local graph chart at the Costa saddle. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped Topology

/-- Uniform localization of the whole physical boundary in the actual saddle
graph chart. The proof uses the embedded compact parameter torus to localize
the physical sublevel, then lifts every boundary point through the local
inverse of the lattice covering. The returned graph-sphere equation is the
actual Euclidean position level, not a model circle. -/
theorem costaPhysicalHoleBoundary_graph_localization
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ q : CostaParameterTorus, q ∈ frontier (costaPhysicalHoleDomain ε) →
          ∃ z : ℂ,
            z ∈ ball omega R ∧ costaTorusProjection z = q ∧
            z ∈ costaRegularParameters ∧ z ∈ saddleHorizontalChart.source ∧
            costaGlobalParametrization z = saddleParametrization z ∧
            costaTorusGaussNormal q =
              graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) ∧
            ‖saddleHorizontalCoordinate z‖ ^ 2 +
              saddleGraphHeight (saddleHorizontalCoordinate z) ^ 2 = ε ^ 2 ∧
            ‖costaEuclideanCover z‖ = ε := by
  obtain ⟨rEq, hrEq, hglobal⟩ := Metric.eventually_nhds_iff.mp
    costaGlobalParametrization_eq_saddle
  let Nnormal : Set ℂ := {z |
    graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) =
      costaGaussNormal z}
  have hNnormal : Nnormal ∈ 𝓝 omega := by
    change ∀ᶠ z in 𝓝 omega, z ∈ Nnormal
    exact costaGraphUnitNormal_eq_GaussNormal_eventually
  have hchartNhd :
      ball omega rEq ∩ saddleHorizontalChart.source ∩ Nnormal ∈ 𝓝 omega :=
    inter_mem (inter_mem (Metric.ball_mem_nhds omega hrEq)
      (saddleHorizontalChart.open_source.mem_nhds omega_mem_saddleHorizontalChart_source))
      hNnormal
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hchartNhd
  let cchart := isLocalHomeomorph_costaTorusProjection.localInverseAt omega
  let q₀ : CostaParameterTorus := costaTorusProjection omega
  have hq₀ : q₀ ∈ cchart.source := by
    exact isLocalHomeomorph_costaTorusProjection.apply_self_mem_localInverseAt_source
  have hcval : cchart q₀ = omega := by
    exact isLocalHomeomorph_costaTorusProjection.localInverseAt_apply_self
  have hccont : ContinuousAt cchart q₀ :=
    cchart.continuousOn.continuousAt (cchart.open_source.mem_nhds hq₀)
  let N : Set CostaParameterTorus :=
    {q | q ∈ cchart.source ∧ cchart q ∈ ball omega R}
  have hN : N ∈ 𝓝 q₀ := by
    change ∀ᶠ q : CostaParameterTorus in 𝓝 q₀, q ∈ N
    have hsource : ∀ᶠ q : CostaParameterTorus in 𝓝 q₀, q ∈ cchart.source :=
      cchart.open_source.mem_nhds hq₀
    have hball : ∀ᶠ q : CostaParameterTorus in 𝓝 q₀, cchart q ∈ ball omega R := by
      have ht := hccont.tendsto
      rw [hcval] at ht
      exact ht.eventually (Metric.ball_mem_nhds omega hR)
    filter_upwards [hsource, hball] with q hqs hqball
    exact ⟨hqs, hqball⟩
  obtain ⟨δ, hδ, hlocalize⟩ := costa_physical_sublevel_localization hHM hN
  let ε₀ : ℝ := min δ (costaPhysicalHoleFrontierRadius hHM)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hδ (costaPhysicalHoleFrontierRadius_pos hHM)
  refine ⟨ε₀, hε₀, R, hR, ?_⟩
  intro ε hε hεsmall q hq
  have hεδ : ε < δ := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεfront : ε < costaPhysicalHoleFrontierRadius hHM :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hsphere : q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q = ε := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront] at hq
    exact hq
  let qreg : costaRegularTorusOpen := ⟨q, hsphere.1⟩
  have hposition : ‖costaEuclideanTorusMap qreg‖ = ε := hsphere.2
  have hpositionSmall : ‖costaEuclideanTorusMap qreg‖ ≤ δ :=
    hposition ▸ hεδ.le
  have hNq := hlocalize qreg hpositionSmall
  let z : ℂ := cchart q
  have hzchart : q ∈ cchart.source := hNq.1
  have hzball : z ∈ ball omega R := hNq.2
  have hcSymm : cchart.symm = costaTorusProjection :=
    isLocalHomeomorph_costaTorusProjection.localInverseAt_symm omega
  have hproj : costaTorusProjection z = q := by
    change costaTorusProjection (cchart q) = q
    rw [← hcSymm]
    exact cchart.left_inv hzchart
  have hzreg : z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain z).mp
    change costaTorusProjection z ∈ costaRegularTorusDomain
    rw [hproj]
    exact hsphere.1
  have hzlocal := hRsub hzball
  have hzglobal : costaGlobalParametrization z = saddleParametrization z :=
    hglobal (y := z) hzlocal.1.1
  have hznormal : graphUnitNormal
      (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) = costaGaussNormal z := by
    exact hzlocal.2
  have hquotientNormal : costaTorusGaussNormal q =
      graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) := by
    calc
      costaTorusGaussNormal q = costaTorusGaussNormal (costaTorusProjection z) := by rw [hproj]
      _ = costaGaussNormal z := costaTorusGaussNormal_lift z
      _ = graphUnitNormal (fderiv ℝ saddleGraphHeight (saddleHorizontalCoordinate z)) :=
        hznormal.symm
  have hcoverNorm : ‖costaEuclideanCover z‖ = ε := by
    calc
      ‖costaEuclideanCover z‖ = costaTorusPositionNorm (costaTorusProjection z) :=
        (costaTorusPositionNorm_coe hzreg).symm
      _ = costaTorusPositionNorm q := congrArg costaTorusPositionNorm hproj
      _ = ε := hsphere.2
  have hlocalParam :
      costaEuclideanCover z = WithLp.toLp 2 (saddleParametrization z) := by
    change costaAmbientCoordinates (costaGlobalParametrization z) = _
    rw [hzglobal]
    rfl
  have hnormSq : ‖WithLp.toLp 2 (saddleParametrization z)‖ ^ 2 = ε ^ 2 := by
    rw [← hlocalParam, hcoverNorm]
  have hgraphSq := saddleParametrization_euclidean_norm_sq_eq_graph hzlocal.1.2
  rw [hgraphSq] at hnormSq
  exact ⟨z, hzball, hproj, hzreg, hzlocal.1.2, hzglobal, hquotientNormal,
    hnormSq, hcoverNorm⟩

end SteklovLean.Costa
