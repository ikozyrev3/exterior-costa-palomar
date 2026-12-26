module

public import SteklovLean.Costa.GlobalDifferential

@[expose] public section

/-! # Positive conformal metric of the actual differential everywhere regular

All dot products are explicit Euclidean coordinate dot products on Fin 3,
not inner products for the Pi supremum norm.
-/
noncomputable section
namespace SteklovLean.Costa

lemma complex_null_nonzero_real_dot_pos (c : Fin 3 → ℂ)
    (hc : ∑ j : Fin 3, c j ^ 2 = 0) (hn : c ≠ 0) :
    0 < dotProduct (fun j ↦ (c j).re) (fun j ↦ (c j).re) := by
  have he := complex_null_real_dot_eq c hc
  by_contra hp
  have hle := le_of_not_gt hp
  have hr : dotProduct (fun j ↦ (c j).re) (fun j ↦ (c j).re) = 0 := by
    simp only [dotProduct, Fin.sum_univ_three] at hle ⊢
    nlinarith [sq_nonneg (c 0).re, sq_nonneg (c 1).re, sq_nonneg (c 2).re]
  have hi : dotProduct (fun j ↦ (c j).im) (fun j ↦ (c j).im) = 0 := he.symm.trans hr
  have hzeros (a : Fin 3 → ℝ) (ha : dotProduct a a = 0) : ∀ j, a j = 0 := by
    have hs : ∑ j : Fin 3, a j ^ 2 = 0 := by simpa only [dotProduct, pow_two] using ha
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (a j))).mp hs
    intro j
    have hj := hall j (Finset.mem_univ j)
    nlinarith [sq_nonneg (a j)]
  apply hn
  ext j
  apply Complex.ext
  · exact hzeros (fun j ↦ (c j).re) hr j
  · exact hzeros (fun j ↦ (c j).im) hi j

lemma complex_null_real_metric (c : Fin 3 → ℂ) (hc : ∑ j : Fin 3, c j ^ 2 = 0)
    (v w : ℂ) :
    dotProduct (fun j ↦ (c j * v).re) (fun j ↦ (c j * w).re) =
      dotProduct (fun j ↦ (c j).re) (fun j ↦ (c j).re) * (v.re * w.re + v.im * w.im) := by
  have he := complex_null_real_dot_eq c hc
  have ho := complex_null_real_dot_im_zero c hc
  simp only [dotProduct, Fin.sum_univ_three] at he ho ⊢
  simp only [Complex.mul_re]
  linear_combination -(v.im * w.im) * he - (v.re * w.im + v.im * w.re) * ho

lemma costaRealDifferential_metric {z : ℂ} (hz : z ∈ costaRegularParameters) (v w : ℂ) :
    dotProduct (saddleRealDifferential z v) (saddleRealDifferential z w) =
      dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1) *
        (v.re * w.re + v.im * w.im) := by
  rw [saddleRealDifferential_one]
  change dotProduct (fun j ↦ (saddleDifferential z j * v).re)
    (fun j ↦ (saddleDifferential z j * w).re) = _
  exact complex_null_real_metric (saddleDifferential z) (costaDifferential_null hz) v w

lemma costaRealDifferential_length_pos {z : ℂ} (hz : z ∈ costaRegularParameters) :
    0 < dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1) := by
  rw [saddleRealDifferential_one]
  exact complex_null_nonzero_real_dot_pos (saddleDifferential z)
    (costaDifferential_null hz) (costaDifferential_ne_zero hz)

lemma costaRealDifferential_injective {z : ℂ} (hz : z ∈ costaRegularParameters) :
    Function.Injective (saddleRealDifferential z) := by
  intro v w h
  have hd : saddleRealDifferential z (v - w) = 0 := by rw [map_sub, h, sub_self]
  have hm := costaRealDifferential_metric hz (v - w) (v - w)
  rw [hd] at hm
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hm
  have hp := costaRealDifferential_length_pos hz
  have hs : (v - w).re ^ 2 + (v - w).im ^ 2 = 0 := by
    have he : dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1) *
        ((v - w).re ^ 2 + (v - w).im ^ 2) = 0 := by simpa only [pow_two, dotProduct] using hm.symm
    exact (mul_eq_zero.mp he).resolve_left hp.ne'
  have hv : v - w = 0 := by
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
      nlinarith [sq_nonneg (v - w).re, sq_nonneg (v - w).im]
  exact sub_eq_zero.mp hv


end SteklovLean.Costa
