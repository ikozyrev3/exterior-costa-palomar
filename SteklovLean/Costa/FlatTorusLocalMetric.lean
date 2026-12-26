module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.BoundaryInclusion

@[expose] public section

/-! Exact local metric and curve-length adapters for the actual flat square
torus. These use the quotient metric, not the Euclidean Costa immersion. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ENNReal Manifold ContDiff

lemma costaSquareLattice_infDist_eq_norm {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    infDist v (squareLattice : Set ℂ) = ‖v‖ := by
  apply le_antisymm
  · simpa only [dist_zero_right] using
      (infDist_le_dist_of_mem (x := v) (show (0 : ℂ) ∈ squareLattice from zero_mem _))
  · apply (isGLB_infDist (x := v) (show (squareLattice : Set ℂ).Nonempty from ⟨0, zero_mem _⟩)).2
    rintro _ ⟨l, hl, rfl⟩
    by_cases hzero : l = 0
    · simp [hzero]
    · have hne : (⟨l, hl⟩ : squareLattice) ≠ 0 := by
        intro he
        exact hzero (congrArg Subtype.val he)
      have hlarge := costaSquareLattice_norm_ge_one ⟨l, hl⟩ hne
      have htri := norm_le_norm_sub_add l v
      rw [norm_sub_rev] at htri
      change ‖v‖ ≤ dist v l
      rw [dist_eq_norm]
      linarith

lemma costaTorusProjection_dist_eq_of_norm_sub_le {z w : ℂ} (hzw : ‖z-w‖ ≤ 1/2) :
    dist (costaTorusProjection z) (costaTorusProjection w) = dist z w := by
  change dist (z : CostaParameterTorus) (w : CostaParameterTorus) = dist z w
  rw [costaTorus_dist_coe, costaSquareLattice_infDist_eq_norm hzw, dist_eq_norm]

/-- A quotient point within radius `r` of a projected center has a lift
within the same radius of that center. This quantitative local lifting lemma
uses the actual square-lattice quotient metric, rather than only the covering
map's qualitative local-homeomorphism property. -/
lemma costaTorusProjection_exists_lift_in_ball
    (q : CostaParameterTorus) (z₀ : ℂ) {r : ℝ}
    (hq : dist q (costaTorusProjection z₀) < r) :
    ∃ z : ℂ, costaTorusProjection z = q ∧ dist z z₀ < r := by
  let zq : ℂ := Quotient.out q
  have hqproj : costaTorusProjection zq = q := by
    exact Quotient.out_eq q
  have hdist : dist q (costaTorusProjection z₀) =
      infDist (zq - z₀) (squareLattice : Set ℂ) := by
    rw [← hqproj]
    exact costaTorus_dist_coe zq z₀
  have hnear : infDist (zq - z₀) (squareLattice : Set ℂ) < r := by
    rw [← hdist]
    exact hq
  obtain ⟨l, hl, hdistl⟩ :=
    (Metric.infDist_lt_iff
      (show (squareLattice : Set ℂ).Nonempty from ⟨0, zero_mem _⟩)).mp hnear
  let z : ℂ := zq - l
  have hquot : costaTorusProjection z = costaTorusProjection zq := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change zq - l - zq ∈ squareLattice
    simpa [z] using squareLattice.neg_mem hl
  have hzdist : dist z z₀ = dist (zq - z₀) l := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [z]
    ring
  refine ⟨z, hquot.trans hqproj, ?_⟩
  rw [hzdist]
  exact hdistl

lemma costaTorusProjection_dist_eq_on_quarter_ball (a : ℂ) {z w : ℂ}
    (hz : z ∈ ball a (1/4)) (hw : w ∈ ball a (1/4)) :
    dist (costaTorusProjection z) (costaTorusProjection w) = dist z w := by
  apply costaTorusProjection_dist_eq_of_norm_sub_le
  have ht := dist_triangle z a w
  have hza : dist z a < 1/4 := hz
  have hwa : dist w a < 1/4 := hw
  rw [dist_comm a w, dist_eq_norm z w] at ht
  linarith

lemma isometry_costaTorusProjection_quarter_ball (a : ℂ) :
    Isometry (fun z : ball a (1/4 : ℝ) => costaTorusProjection z.val) := by
  apply Isometry.of_dist_eq
  intro z w
  exact costaTorusProjection_dist_eq_on_quarter_ball a z.property w.property

lemma costaTorusProjection_injOn_quarter_ball (a : ℂ) :
    Set.InjOn costaTorusProjection (ball a (1/4)) := by
  intro z hz w hw he
  apply dist_eq_zero.mp
  rw [← costaTorusProjection_dist_eq_on_quarter_ball a hz hw, he, dist_self]


lemma costaTorus_exists_isometric_lift_neighborhood (q : CostaParameterTorus) :
    ∃ U : Set CostaParameterTorus, IsOpen U ∧ q ∈ U ∧
      ∃ L : CostaParameterTorus → ℂ, ContinuousOn L U ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L U ∧
        (∀ p ∈ U, costaTorusProjection (L p) = p) ∧
        (∀ p ∈ U, L p ∈ ball (L q) (1/4)) ∧
        (∀ p ∈ U, ∀ r ∈ U, dist p r = dist (L p) (L r)) := by
  let z := Quotient.out q
  have hz : costaTorusProjection z = q := Quotient.out_eq q
  obtain ⟨p, hp, hf⟩ := isLocalHomeomorph_costaTorusProjection z
  have hpz : p z = q := (congrFun hf.symm z).trans hz
  have hq : q ∈ p.target := hpz ▸ p.map_source hp
  have hinv : p.symm q = z := by rw [← hpz, p.left_inv hp]
  let U := p.target ∩ p.symm ⁻¹' ball z (1/4 : ℝ)
  have hU : IsOpen U := p.symm.isOpen_inter_preimage isOpen_ball
  have hmem : q ∈ U := by
    refine ⟨hq, ?_⟩
    change p.symm q ∈ ball z (1/4 : ℝ)
    rw [hinv]
    exact mem_ball_self (by norm_num)
  refine ⟨U, hU, hmem, p.symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact p.symm.continuousOn.mono inter_subset_left
  · intro r hr
    exact (contMDiffAt_costa_cover_inverse p hf.symm r hr.1).contMDiffWithinAt
  · intro r hr
    rw [hf]
    exact p.right_inv hr.1
  · intro r hr
    rw [hinv]
    exact hr.2
  · intro r hr s hs
    have her : costaTorusProjection (p.symm r) = r := by rw [hf]; exact p.right_inv hr.1
    have hes : costaTorusProjection (p.symm s) = s := by rw [hf]; exact p.right_inv hs.1
    calc
      dist r s = dist (costaTorusProjection (p.symm r)) (costaTorusProjection (p.symm s)) :=
        congrArg₂ dist her.symm hes.symm
      _ = dist (p.symm r) (p.symm s) :=
        costaTorusProjection_dist_eq_on_quarter_ball z hr.2 hs.2


lemma costaPhysicalBoundary_exists_smooth_isometric_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∃ U : Set (CostaPhysicalHoleBoundary ε), IsOpen U ∧ q ∈ U ∧
      ∃ L : CostaPhysicalHoleBoundary ε → ℂ,
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L U ∧
        (∀ p ∈ U, costaTorusProjection (L p) = p.val) ∧
        (∀ p ∈ U, L p ∈ ball (L q) (1/4)) ∧
        (∀ p ∈ U, ∀ r ∈ U, dist p r = dist (L p) (L r)) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  obtain ⟨V, hV, hq, L, _, hSmooth, hproj, hball, hdist⟩ :=
    costaTorus_exists_isometric_lift_neighborhood q.val
  refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hq,
    L ∘ Subtype.val, ?_, ?_, ?_, ?_⟩
  · exact hSmooth.comp (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hερ).contMDiffOn
      (fun _ h => h)
  · intro p hp
    exact hproj p.val hp
  · intro p hp
    exact hball p.val hp
  · intro p hp r hr
    exact hdist p.val hp r.val hr

end SteklovLean.Costa
