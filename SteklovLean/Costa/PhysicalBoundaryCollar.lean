module

public import SteklovLean.Costa.RealBoundaryNormalForm

@[expose] public section

/-! Genuine one-sided convex coordinate collars of the physical hole boundary. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Manifold

def costaBoundaryCoordinateBox (ε r : ℝ) : Set (ℝ × ℝ) :=
  Ioo ε (ε + r) ×ˢ Ioo (-r) r

lemma costaBoundaryCoordinateBox_isOpen (ε r : ℝ) : IsOpen (costaBoundaryCoordinateBox ε r) :=
  isOpen_Ioo.prod isOpen_Ioo

lemma costaBoundaryCoordinateBox_convex (ε r : ℝ) : Convex ℝ (costaBoundaryCoordinateBox ε r) :=
  (convex_Ioo ε (ε + r)).prod (convex_Ioo (-r) r)

lemma costaBoundaryCoordinateBox_nonempty (ε r : ℝ) (hr : 0 < r) :
    (costaBoundaryCoordinateBox ε r).Nonempty :=
  ⟨(ε + r/2, 0), by constructor <;> constructor <;> linarith⟩

lemma costaBoundaryCoordinateBox_closure (ε r : ℝ) (hr : 0 < r) :
    closure (costaBoundaryCoordinateBox ε r) = Icc ε (ε + r) ×ˢ Icc (-r) r := by
  rw [costaBoundaryCoordinateBox, closure_prod_eq, closure_Ioo (by linarith : ε ≠ ε + r),
    closure_Ioo (by linarith : -r ≠ r)]

lemma costaBoundaryCoordinateBox_center_mem_closure (ε r : ℝ) (hr : 0 < r) :
    (ε, 0) ∈ closure (costaBoundaryCoordinateBox ε r) := by
  rw [costaBoundaryCoordinateBox_closure ε r hr]
  constructor <;> constructor <;> linarith

lemma costa_exists_physical_boundary_convex_collar_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ), ∃ r : ℝ,
          0 < r ∧ q ∈ d.source ∧ d q = (ε, 0) ∧
          (∀ p ∈ d.source, p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε) ∧
          (∀ p ∈ d.source,
            p ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d p).1) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target ∧
          closure (costaBoundaryCoordinateBox ε r) ⊆ d.target ∧
          MapsTo d.symm (closure (costaBoundaryCoordinateBox ε r)) (costaPhysicalHoleDomain ε) ∧
          MapsTo d.symm (costaBoundaryCoordinateBox ε r) (interior (costaPhysicalHoleDomain ε)) ∧
          (∀ t ∈ Icc (-r) r, d.symm (ε, t) ∈ frontier (costaPhysicalHoleDomain ε)) := by
  obtain ⟨ρ, hρ, hρle, hcharts⟩ := costa_exists_real_physical_boundary_normal_forms hHM
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ q hq
  obtain ⟨d, hqs, hcenter, hd, hdi, hside⟩ := hcharts ε hε hερ q hq
  have htarget : (ε, (0 : ℝ)) ∈ d.target := hcenter ▸ d.map_source hqs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp d.open_target (ε, 0) htarget
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := by dsimp [r]; linarith
  have hbox : closure (costaBoundaryCoordinateBox ε r) ⊆ d.target := by
    intro y hy
    rw [costaBoundaryCoordinateBox_closure ε r hr] at hy
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    change |y.1 - ε| < δ ∧ |y.2| < δ
    constructor
    · rw [abs_lt]
      constructor <;> linarith [hy.1.1, hy.1.2]
    · rw [abs_lt]
      constructor <;> linarith [hy.2.1, hy.2.2]
  refine ⟨d, r, hr, hqs, hcenter, (fun p hp => (hside p hp).1),
    (fun p hp => (hside p hp).2), hd, hdi, hbox, ?_, ?_, ?_⟩
  · intro y hy
    have hyt := hbox hy
    apply ((hside (d.symm y) (d.map_target hyt)).2).mpr
    rw [d.right_inv hyt]
    rw [costaBoundaryCoordinateBox_closure ε r hr] at hy
    exact hy.1.1
  · intro y hy
    have hyt := hbox (subset_closure hy)
    let U : Set CostaParameterTorus := d.source ∩ d ⁻¹' {v : ℝ × ℝ | ε < v.1}
    have hU : IsOpen U := d.isOpen_inter_preimage (isOpen_lt continuous_const continuous_fst)
    have hsub : U ⊆ costaPhysicalHoleDomain ε := by
      intro p hp
      exact ((hside p hp.1).2).mpr (le_of_lt hp.2)
    apply hU.subset_interior_iff.mpr hsub
    refine ⟨d.map_target hyt, ?_⟩
    change ε < (d (d.symm y)).1
    rw [d.right_inv hyt]
    exact hy.1.1
  · intro t ht
    have hy : (ε, t) ∈ closure (costaBoundaryCoordinateBox ε r) := by
      rw [costaBoundaryCoordinateBox_closure ε r hr]
      exact ⟨⟨le_rfl, by linarith⟩, ht⟩
    have hyt := hbox hy
    apply ((hside (d.symm (ε, t)) (d.map_target hyt)).1).mpr
    rw [d.right_inv hyt]

end SteklovLean.Costa
