module

public import SteklovLean.Costa.PhysicalBoundaryCollar

@[expose] public section

/-! Local metric control from genuine one-sided closed coordinate boxes. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology NNReal

lemma halfBox_lipschitz_transport
    {X F : Type*} [MetricSpace X] [PseudoMetricSpace F]
    (D : Set X) (q : D) (ε r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph X (ℝ × ℝ)) (hqs : q.val ∈ d.source)
    (hcenter : d q.val = (ε, 0))
    (hside : ∀ p ∈ d.source, p ∈ D ↔ ε ≤ (d p).1)
    (V : Set X) (hV : IsOpen V) (hqV : q.val ∈ V)
    (K : ℝ≥0) (hd : LipschitzOnWith K d V)
    (f : D → F) (g : (ℝ × ℝ) → F) (C : ℝ≥0)
    (hg : LipschitzOnWith C g (closure (costaBoundaryCoordinateBox ε r)))
    (hread : ∀ p : D, p.val ∈ d.source →
      d p.val ∈ closure (costaBoundaryCoordinateBox ε r) → g (d p.val) = f p) :
    ∃ U : Set D, IsOpen U ∧ q ∈ U ∧ LipschitzOnWith (C * K) f U := by
  let R := Ioo (ε - r) (ε + r) ×ˢ Ioo (-r) r
  have hR : R ∈ 𝓝 (d q.val) := by
    rw [hcenter]
    apply (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    constructor <;> constructor <;> linarith
  have hN : {p : D | p.val ∈ d.source} ∩ {p : D | p.val ∈ V} ∩
      {p : D | d p.val ∈ R} ∈ 𝓝 q := by
    apply inter_mem
    · exact inter_mem ((d.open_source.preimage continuous_subtype_val).mem_nhds hqs)
        ((hV.preimage continuous_subtype_val).mem_nhds hqV)
    · exact ((d.continuousAt hqs).comp continuous_subtype_val.continuousAt).preimage_mem_nhds hR
  obtain ⟨U, hUsub, hUopen, hUq⟩ := _root_.mem_nhds_iff.mp hN
  have hbox : ∀ p ∈ U, d p.val ∈ closure (costaBoundaryCoordinateBox ε r) := by
    intro p hp
    rw [costaBoundaryCoordinateBox_closure ε r hr]
    have hcoords := (hUsub hp).2
    exact ⟨⟨(hside p.val (hUsub hp).1.1).mp p.property, hcoords.1.2.le⟩,
      ⟨hcoords.2.1.le, hcoords.2.2.le⟩⟩
  refine ⟨U, hUopen, hUq, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp t ht
  rw [← hread p (hUsub hp).1.1 (hbox p hp), ← hread t (hUsub ht).1.1 (hbox t ht)]
  calc
    dist (g (d p.val)) (g (d t.val)) ≤ C * dist (d p.val) (d t.val) :=
      hg.dist_le_mul _ (hbox p hp) _ (hbox t ht)
    _ ≤ C * (K * dist p.val t.val) := mul_le_mul_of_nonneg_left
      (hd.dist_le_mul _ (hUsub hp).1.2 _ (hUsub ht).1.2) C.coe_nonneg
    _ = (C * K : ℝ≥0) * dist p t := by rw [NNReal.coe_mul, mul_assoc]; rfl

end SteklovLean.Costa
