module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Costa.InputFree.TriangleMap

@[expose] public section

/-!
# The divergence theorem on the fundamental triangle

Only for fields whose flux through each side vanishes. The proof is the fundamental theorem of
calculus on horizontal and vertical segments; nothing is assumed at the vertices.
-/

noncomputable section
namespace SteklovLean.Costa
open Set MeasureTheory Filter Topology

/-- The closed triangle without its vertices, in real coordinates. -/
def costaTrianglePunctured : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1/2 ∧ (0 < p.2 ∨ p.1 < 1/2) ∧ 0 < p.1 ∧ p.2 < 1/2}

/-- The open triangle in real coordinates. -/
def costaTriangleReal : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1/2}

theorem measurableSet_costaTriangleReal : MeasurableSet costaTriangleReal :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))

theorem triangle_divergence {P Q Px Qy : ℝ × ℝ → ℝ}
    (hP : ContinuousOn P costaTrianglePunctured) (hQ : ContinuousOn Q costaTrianglePunctured)
    (hdP : ∀ p ∈ costaTriangleReal, HasDerivAt (fun x => P (x, p.2)) (Px p) p.1)
    (hdQ : ∀ p ∈ costaTriangleReal, HasDerivAt (fun y => Q (p.1, y)) (Qy p) p.2)
    (hiP : IntegrableOn Px costaTriangleReal) (hiQ : IntegrableOn Qy costaTriangleReal)
    (h0 : ∀ x ∈ Ioo (0:ℝ) (1/2), Q (x, 0) = 0) (h1 : ∀ y ∈ Ioo (0:ℝ) (1/2), P (1/2, y) = 0)
    (h2 : ∀ x ∈ Ioo (0:ℝ) (1/2), P (x, x) = 0 ∧ Q (x, x) = 0) :
    ∫ p in costaTriangleReal, (Px p + Qy p) = 0 := by
  have hm := measurableSet_costaTriangleReal
  rw [integral_add hiP hiQ]
  have hP' : Integrable (costaTriangleReal.indicator Px) (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr hiP
  have hQ' : Integrable (costaTriangleReal.indicator Qy) (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr hiQ
  have e1 : ∫ p in costaTriangleReal, Px p = 0 := by
    rw [← integral_indicator hm]
    change ∫ p, _ ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hP']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hP'.prod_left_ae] with y hy
    by_cases hyI : y ∈ Ioo (0:ℝ) (1/2)
    · have hs : (fun x => costaTriangleReal.indicator Px (x, y)) =
          (Ioo y (1/2)).indicator fun x => Px (x, y) := by
        funext x
        by_cases h : x ∈ Ioo y (1/2)
        · rw [indicator_of_mem h, indicator_of_mem (show (x, y) ∈ costaTriangleReal from
            ⟨hyI.1, h.1, h.2⟩)]
        · rw [indicator_of_notMem h, indicator_of_notMem fun k => h ⟨k.2.1, k.2.2⟩]
      rw [hs] at hy
      have hy' := (integrable_indicator_iff measurableSet_Ioo).mp hy
      simp only [hs, Pi.zero_apply]
      rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hyI.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => P (x, y)) hyI.2.le
          (hP.comp (f := fun x : ℝ => (x, y)) (by fun_prop) fun x hx => ?_)
          (fun x hx => hdP (x, y) ⟨hyI.1, hx.1, hx.2⟩)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hyI.2.le).mpr hy')]
      · rw [h1 y hyI, (h2 y hyI).1, sub_zero]
      · exact ⟨hyI.1.le, hx.1, hx.2, .inl hyI.1, hyI.1.trans_le hx.1, hyI.2⟩
    · have hs : (fun x => costaTriangleReal.indicator Px (x, y)) = fun _ => 0 := by
        funext x
        exact indicator_of_notMem (fun k => hyI ⟨k.1, k.2.1.trans k.2.2⟩) _
      simp only [hs, integral_zero, Pi.zero_apply]
  have e2 : ∫ p in costaTriangleReal, Qy p = 0 := by
    rw [← integral_indicator hm]
    change ∫ p, _ ∂(volume.prod volume) = 0
    rw [integral_prod _ hQ']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hQ'.prod_right_ae] with x hx
    by_cases hxI : x ∈ Ioo (0:ℝ) (1/2)
    · have hs : (fun y => costaTriangleReal.indicator Qy (x, y)) =
          (Ioo 0 x).indicator fun y => Qy (x, y) := by
        funext y
        by_cases h : y ∈ Ioo 0 x
        · rw [indicator_of_mem h, indicator_of_mem (show (x, y) ∈ costaTriangleReal from
            ⟨h.1, h.2, hxI.2⟩)]
        · rw [indicator_of_notMem h, indicator_of_notMem fun k => h ⟨k.1, k.2.1⟩]
      rw [hs] at hx
      have hx' := (integrable_indicator_iff measurableSet_Ioo).mp hx
      simp only [hs, Pi.zero_apply]
      rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hxI.1.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => Q (x, y)) hxI.1.le
          (hQ.comp (f := fun y : ℝ => (x, y)) (by fun_prop) fun y hy => ?_)
          (fun y hy => hdQ (x, y) ⟨hy.1, hy.2, hxI.2⟩)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hxI.1.le).mpr hx')]
      · rw [h0 x hxI, (h2 x hxI).2, sub_zero]
      · exact ⟨hy.1, hy.2, hxI.2.le, .inr hxI.2, hxI.1, hy.2.trans_lt hxI.2⟩
    · have hs : (fun y => costaTriangleReal.indicator Qy (x, y)) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (fun k => hxI ⟨k.1.trans k.2.1, k.2.2⟩) _
      simp only [hs, integral_zero, Pi.zero_apply]
  rw [e1, e2, add_zero]

/-- The integral over the triangle in real coordinates. -/
theorem integral_costaTriangle (g : ℂ → ℝ) :
    ∫ z in costaTriangle, g z = ∫ p in costaTriangleReal, g ⟨p.1, p.2⟩ :=
  (Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding g costaTriangle).symm

theorem integrableOn_costaTriangle (g : ℂ → ℝ) :
    IntegrableOn g costaTriangle ↔ IntegrableOn (fun p => g ⟨p.1, p.2⟩) costaTriangleReal :=
  (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.symm.measurableEmbedding).symm

end SteklovLean.Costa
