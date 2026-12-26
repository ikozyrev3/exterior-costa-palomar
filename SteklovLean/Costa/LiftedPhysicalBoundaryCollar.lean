module

public import SteklovLean.Costa.BoundaryJetPullback
public import SteklovLean.Costa.PhysicalBoundaryCollar

@[expose] public section

/-! Lift genuine physical collar inverses to the flat complex cover and apply
the full weighted source's derivative compatibility up to the closed face. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open Filter Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal

lemma costaBoundaryCoordinateBox_exists_in_open (ε : ℝ) (V : Set (ℝ × ℝ))
    (hV : IsOpen V) (hcenter : (ε, 0) ∈ V) :
    ∃ r : ℝ, 0 < r ∧ closure (costaBoundaryCoordinateBox ε r) ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV _ hcenter
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro y hy
  rw [costaBoundaryCoordinateBox_closure ε (δ/2) (half_pos hδ)] at hy
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
  change |y.1 - ε| < δ ∧ |y.2| < δ
  constructor <;> rw [abs_lt]
  · constructor <;> linarith [hy.1.1, hy.1.2]
  · constructor <;> linarith [hy.2.1, hy.2.2]

lemma costaBoundaryCoordinateBox_closure_mono (ε : ℝ) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R) :
    closure (costaBoundaryCoordinateBox ε r) ⊆ closure (costaBoundaryCoordinateBox ε R) := by
  rw [costaBoundaryCoordinateBox_closure ε r hr, costaBoundaryCoordinateBox_closure ε R hR]
  intro y hy
  exact ⟨⟨hy.1.1, by linarith [hy.1.2]⟩, ⟨by linarith [hy.2.1], hy.2.2.trans hle⟩⟩

lemma costaBoundaryChart_exists_smooth_complex_inverse_lift
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hdi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target)
    (q : CostaParameterTorus) (hqs : q ∈ d.source) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ d q ∈ V ∧ V ⊆ d.target ∧
      ∃ ψ : (ℝ × ℝ) → ℂ, ContDiffOn ℝ ∞ ψ V ∧
        ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y := by
  obtain ⟨p, hp, hf⟩ := isLocalHomeomorph_costaTorusProjection (Quotient.out q)
  have hpq : p (Quotient.out q) = q :=
    (congrFun hf.symm _).trans (Quotient.out_eq q)
  have hqt : q ∈ p.target := hpq ▸ p.map_source hp
  let V : Set (ℝ × ℝ) := d.target ∩ d.symm ⁻¹' p.target
  have hV : IsOpen V := d.symm.isOpen_inter_preimage p.open_target
  have hcenter : d q ∈ V := by
    refine ⟨d.map_source hqs, ?_⟩
    change d.symm (d q) ∈ p.target
    rw [d.left_inv hqs]
    exact hqt
  let ψ : (ℝ × ℝ) → ℂ := p.symm ∘ d.symm
  refine ⟨V, hV, hcenter, inter_subset_left, ψ, ?_, ?_⟩
  · intro y hy
    have hdiy := hdi.contMDiffAt (d.open_target.mem_nhds hy.1)
    have hpiy := contMDiffAt_costa_cover_inverse p hf.symm (d.symm y) hy.2
    exact ((hpiy.comp y hdiy).contDiffAt).contDiffWithinAt
  · intro y hy
    change costaTorusProjection (p.symm (d.symm y)) = d.symm y
    rw [hf]
    exact p.right_inv hy.2

/-- A smooth Costa normal chart lifts locally to a genuine planar local
diffeomorphism. The local inverse branch is the actual quotient chart of the
Costa torus, and the inverse chart data are retained in the construction.
This is the differential-geometric input needed before any Jacobian or
boundary-volume comparison can be stated. -/
theorem costaBoundaryChart_exists_smooth_localDiffeomorph_lift
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target)
    (q : CostaParameterTorus) (hqs : q ∈ d.source) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ d q ∈ V ∧ V ⊆ d.target ∧
      ∃ ψ : (ℝ × ℝ) → ℂ,
        ContDiffOn ℝ ∞ ψ V ∧
        (∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y) ∧
        ∀ y ∈ V,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 ψ y := by
  let p := costaTorusChart q
  have hqchart : q ∈ p.source := by
    exact mem_costaTorusChart_source q
  have hchart : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p p.source := by
    change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ q) (chartAt ℂ q).source
    exact contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) q)
  let V : Set (ℝ × ℝ) := d.target ∩ d.symm ⁻¹' p.source
  have hV : IsOpen V := d.symm.isOpen_inter_preimage p.open_source
  have hcenter : d q ∈ V := by
    refine ⟨d.map_source hqs, ?_⟩
    change d.symm (d q) ∈ p.source
    rw [d.left_inv hqs]
    exact hqchart
  let ψ : (ℝ × ℝ) → ℂ := p ∘ d.symm
  have hψ : ContDiffOn ℝ ∞ ψ V := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ V := by
      change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (p ∘ d.symm) V
      apply hchart.comp (hdi.mono inter_subset_left)
      intro y hy
      exact hy.2
    exact hcomp.contDiffOn
  have hproj : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y := by
    intro y hy
    change costaTorusProjection (p (d.symm y)) = d.symm y
    rw [← costaTorusChart_symm q]
    exact p.left_inv hy.2
  let D : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (ℝ × ℝ) CostaParameterTorus 2 := {
    toPartialEquiv := d.toPartialEquiv.symm
    open_source := d.open_target
    open_target := d.open_source
    contMDiffOn_toFun := hdi.of_le (by norm_num)
    contMDiffOn_invFun := hd.of_le (by norm_num) }
  let P : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      CostaParameterTorus ℂ 2 := {
    toPartialEquiv := p.toPartialEquiv
    open_source := p.open_source
    open_target := p.open_target
    contMDiffOn_toFun := hchart.of_le (by norm_num)
    contMDiffOn_invFun := by
      change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2
        (costaTorusChart q).symm (costaTorusChart q).target
      rw [costaTorusChart_symm]
      exact (contMDiffOn_univ.mpr
        (contMDiff_costaTorusProjection.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))).mono
          (Set.subset_univ _) }
  let Φ := D.trans P
  have hΦsource : Φ.source = V := by
    ext y
    simp [V, Φ, D, P, PartialDiffeomorph.trans, OpenPartialHomeomorph.trans]
  have hlocal (y : ℝ × ℝ) (hy : y ∈ V) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 ψ y := by
    have hyΦ : y ∈ Φ.source := hΦsource ▸ hy
    have hΦlocal := PartialDiffeomorph.isLocalDiffeomorphAt
      𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 Φ hyΦ
    change IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 (Φ : (ℝ × ℝ) → ℂ) y
    exact hΦlocal
  refine ⟨V, hV, hcenter, inter_subset_left, ψ, hψ, hproj, hlocal⟩

/-- On a smaller neighborhood of each boundary coordinate center, the actual
inverse chart lift has uniformly bounded differential and uniformly bounded
inverse differential. The constants depend on the chosen center and chart;
this is the local quantitative input for comparing coordinate and physical
area measures. -/
theorem costaBoundaryChart_exists_local_uniform_derivative_bounds
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target)
    (q : CostaParameterTorus) (hqs : q ∈ d.source) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ d q ∈ V ∧ V ⊆ d.target ∧
      ∃ ψ : (ℝ × ℝ) → ℂ,
        ContDiffOn ℝ ∞ ψ V ∧
        (∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y) ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ d q ∈ U ∧ U ⊆ V ∧
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            ∀ y ∈ U, ∀ v : ℝ × ℝ,
              c * ‖v‖ ≤ ‖fderiv ℝ ψ y v‖ ∧
              ‖fderiv ℝ ψ y v‖ ≤ C * ‖v‖ := by
  obtain ⟨V, hV, hcenter, hVtarget, ψ, hψ, hproj, hlocal⟩ :=
    costaBoundaryChart_exists_smooth_localDiffeomorph_lift d hd hdi q hqs
  let y₀ := d q
  have hderivCont : ContinuousOn (fderiv ℝ ψ) V :=
    hψ.continuousOn_fderiv_of_isOpen hV (by norm_num)
  let mI : TangentSpace 𝓘(ℝ, ℝ × ℝ) y₀ ≃L[ℝ] (ℝ × ℝ) :=
    NormedSpace.fromTangentSpace y₀
  let mJ : TangentSpace 𝓘(ℝ, ℂ) (ψ y₀) ≃L[ℝ] ℂ :=
    NormedSpace.fromTangentSpace (ψ y₀)
  let eT : TangentSpace 𝓘(ℝ, ℝ × ℝ) y₀ ≃L[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) (ψ y₀) :=
    (hlocal y₀ hcenter).mfderivToContinuousLinearEquiv
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  let hequiv : (ℝ × ℝ) ≃L[ℝ] ℂ := mI.symm.trans (eT.trans mJ)
  have hequiv_deriv : (hequiv : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ ψ y₀ := by
    apply ContinuousLinearMap.ext
    intro v
    change mJ (eT (mI.symm v)) = fderiv ℝ ψ y₀ v
    have hE : (eT : TangentSpace 𝓘(ℝ, ℝ × ℝ) y₀ →L[ℝ]
        TangentSpace 𝓘(ℝ, ℂ) (ψ y₀)) = mfderiv 𝓘(ℝ, ℝ × ℝ)
          𝓘(ℝ, ℂ) ψ y₀ :=
      (hlocal y₀ hcenter).mfderivToContinuousLinearEquiv_coe
        (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have hE_apply : eT (mI.symm v) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ψ y₀ (mI.symm v) :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ) y₀ →L[ℝ]
        TangentSpace 𝓘(ℝ, ℂ) (ψ y₀) => L (mI.symm v)) hE
    rw [hE_apply]
    change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ψ y₀ (mI.symm v) =
      fderiv ℝ ψ y₀ v
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ ψ y₀ v = fderiv ℝ ψ y₀ v
    rfl
  have hinv_ne : (hequiv.symm : ℂ →L[ℝ] (ℝ × ℝ)) ≠ 0 := by
    intro hz
    have hz1 : hequiv.symm (1 : ℂ) = 0 := by
      have := congrArg (fun L : ℂ →L[ℝ] (ℝ × ℝ) => L (1 : ℂ)) hz
      simpa using this
    have hone : (1 : ℂ) = 0 := by
      calc
        (1 : ℂ) = hequiv (hequiv.symm 1) := (hequiv.apply_symm_apply 1).symm
        _ = hequiv 0 := by rw [hz1]
        _ = 0 := map_zero hequiv
    exact one_ne_zero hone
  have hinv_pos : 0 < ‖(hequiv.symm : ℂ →L[ℝ] (ℝ × ℝ))‖ := norm_pos_iff.mpr hinv_ne
  let N : ℝ := ‖(hequiv.symm : ℂ →L[ℝ] (ℝ × ℝ))‖
  let c : ℝ := N⁻¹ / 2
  let C : ℝ := ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ)‖ + c
  have hN : 0 < N := hinv_pos
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    linarith [norm_nonneg (hequiv : (ℝ × ℝ) →L[ℝ] ℂ)]
  have hderivAt : ContinuousAt (fderiv ℝ ψ) y₀ :=
    hderivCont.continuousAt (hV.mem_nhds hcenter)
  have hball : Metric.ball (fderiv ℝ ψ y₀) c ∈ 𝓝 (fderiv ℝ ψ y₀) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hc)
  have hclose : ∀ᶠ y in 𝓝 y₀, ‖fderiv ℝ ψ y - fderiv ℝ ψ y₀‖ < c := by
    filter_upwards [hderivAt hball] with y hy
    simpa [dist_eq_norm] using Metric.mem_ball.mp hy
  let U : Set (ℝ × ℝ) := V ∩ {y | ‖fderiv ℝ ψ y - fderiv ℝ ψ y₀‖ < c}
  have hU : U ∈ 𝓝 y₀ := Filter.inter_mem (hV.mem_nhds hcenter) hclose
  obtain ⟨W, hWU, hWopen, hWcenter⟩ := _root_.mem_nhds_iff.mp hU
  have hbase_lower (v : ℝ × ℝ) :
      N⁻¹ * ‖v‖ ≤ ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ := by
    have hleft : ‖v‖ ≤ N * ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ := by
      have hleftInv : hequiv.symm (hequiv v) = v := hequiv.symm_apply_apply v
      calc
        ‖v‖ = ‖hequiv.symm (hequiv v)‖ := by rw [hleftInv]
        _ ≤ N * ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ :=
          (hequiv.symm : ℂ →L[ℝ] (ℝ × ℝ)).le_opNorm _
    calc
      N⁻¹ * ‖v‖ ≤ N⁻¹ * (N * ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖) :=
        mul_le_mul_of_nonneg_left hleft (inv_nonneg.mpr hN.le)
      _ = ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ := by
        field_simp [ne_of_gt hN]
  refine ⟨V, hV, hcenter, hVtarget, ψ, hψ, hproj, W, hWopen, hWcenter, ?_, c, C, hc, hC, ?_⟩
  · exact fun y hy => (hWU hy).1
  · intro y hy v
    have hyU : y ∈ U := hWU hy
    have hpertNorm :
        ‖(fderiv ℝ ψ y - (hequiv : (ℝ × ℝ) →L[ℝ] ℂ))‖ ≤ c := by
      have hyclose : ‖fderiv ℝ ψ y - fderiv ℝ ψ y₀‖ < c := hyU.2
      rw [hequiv_deriv]
      exact hyclose.le
    have hpert :
        ‖(fderiv ℝ ψ y - (hequiv : (ℝ × ℝ) →L[ℝ] ℂ)) v‖ ≤ c * ‖v‖ :=
      (fderiv ℝ ψ y - (hequiv : (ℝ × ℝ) →L[ℝ] ℂ)).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right hpertNorm (norm_nonneg _))
    have hcenterLower :
        (2 * c) * ‖v‖ ≤ ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ := by
      have hcval : 2 * c = N⁻¹ := by dsimp [c]; ring
      rw [hcval]
      exact hbase_lower v
    have hdecomp :
        (hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v =
          fderiv ℝ ψ y v - (fderiv ℝ ψ y - (hequiv : (ℝ × ℝ) →L[ℝ] ℂ)) v := by
      simp only [ContinuousLinearMap.sub_apply]
      abel
    have hlowerTri :
        ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ ≤
          ‖fderiv ℝ ψ y v‖ +
            ‖(fderiv ℝ ψ y - (hequiv : (ℝ × ℝ) →L[ℝ] ℂ)) v‖ := by
      rw [hdecomp]
      exact norm_sub_le _ _
    have hupperTri :
        ‖fderiv ℝ ψ y v‖ ≤
          ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ +
            ‖(fderiv ℝ ψ y - (hequiv : (ℝ × ℝ) →L[ℝ] ℂ)) v‖ := by
      have hdecomp' :
          fderiv ℝ ψ y v =
            (hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v +
              (fderiv ℝ ψ y - (hequiv : (ℝ × ℝ) →L[ℝ] ℂ)) v := by
        simp only [ContinuousLinearMap.sub_apply]
        abel
      rw [hdecomp']
      exact norm_add_le _ _
    constructor
    · nlinarith [norm_nonneg (fderiv ℝ ψ y v), norm_nonneg v]
    · have hbaseUpper :
          ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ) v‖ ≤
            ‖(hequiv : (ℝ × ℝ) →L[ℝ] ℂ)‖ * ‖v‖ :=
          (hequiv : (ℝ × ℝ) →L[ℝ] ℂ).le_opNorm v
      dsimp [C]
      nlinarith [norm_nonneg v]

lemma costa_exists_weighted_source_closed_boundary_coordinates
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
        ∃ r : ℝ, ∃ V : Set (ℝ × ℝ), ∃ ψ : (ℝ × ℝ) → ℂ,
          0 < r ∧ q ∈ d.source ∧ d q = (ε, 0) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
          (∀ p ∈ d.source, p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε) ∧ IsOpen V ∧
          closure (costaBoundaryCoordinateBox ε r) ⊆ V ∧
          ContDiffOn ℝ ∞ ψ V ∧
          (∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y) ∧
          MapsTo ψ (closure (costaBoundaryCoordinateBox ε r)) (costaPhysicalHoleClosedLift ε) ∧
          MapsTo ψ (costaBoundaryCoordinateBox ε r) (costaPhysicalHoleInteriorLift ε) ∧
          ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
            ContDiffOn ℝ 2 (openLiftReading (costaPhysicalHoleClosedLift ε)
              (costaPhysicalHoleClosedReading ε)
              (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) ∘ ψ)
              (closure (costaBoundaryCoordinateBox ε r)) := by
  obtain ⟨ρ, hρ, hρle, hcollars⟩ := costa_exists_physical_boundary_convex_collar_radius hHM
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ q hq
  obtain ⟨d, R, hR, hqs, hcenter, hside, _hdomainSide, hd, hdi, _, hclosed, hopen, _⟩ :=
    hcollars ε hε hερ q hq
  obtain ⟨V, hV, hVcenter, _, ψ, hψ, hproj⟩ :=
    costaBoundaryChart_exists_smooth_complex_inverse_lift d hdi q hqs
  rw [hcenter] at hVcenter
  obtain ⟨r₁, hr₁, hrV⟩ := costaBoundaryCoordinateBox_exists_in_open ε V hV hVcenter
  let r := min R r₁
  have hr : 0 < r := lt_min hR hr₁
  have hsub := costaBoundaryCoordinateBox_closure_mono ε hr hR (min_le_left R r₁)
  have hSV : closure (costaBoundaryCoordinateBox ε r) ⊆ V :=
    (costaBoundaryCoordinateBox_closure_mono ε hr hr₁ (min_le_right R r₁)).trans hrV
  have hT : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r)) (costaPhysicalHoleClosedLift ε) := by
    intro y hy
    change costaTorusProjection (ψ y) ∈ costaPhysicalHoleDomain ε
    rw [hproj y (hSV hy)]
    exact hclosed (hsub hy)
  have hU : MapsTo ψ (costaBoundaryCoordinateBox ε r) (costaPhysicalHoleInteriorLift ε) := by
    intro y hy
    change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε)
    rw [hproj y (hSV (subset_closure hy))]
    apply hopen
    exact ⟨⟨hy.1.1, by linarith [hy.1.2, min_le_left R r₁]⟩,
      ⟨by linarith [hy.2.1, min_le_left R r₁], hy.2.2.trans_le (min_le_left R r₁)⟩⟩
  refine ⟨d, r, V, ψ, hr, hqs, hcenter, hd, hside, hV, hSV, hψ, hproj, hT, hU, ?_⟩
  intro α u
  exact costaPhysicalHoleWeightedSource_contDiffOn_coordinate_closure hHM ε hε α u
    _ V (costaBoundaryCoordinateBox_isOpen ε r) (costaBoundaryCoordinateBox_convex ε r)
    (costaBoundaryCoordinateBox_nonempty ε r hr) hV hSV ψ (hψ.of_le (by simp)) hT hU


end SteklovLean.Costa
