module

public import SteklovLean.Costa.LocalImmersion

@[expose] public section

/-!
# Conformality of the actual local parametrization

The metric statements use the explicit Euclidean dot product on Fin 3 → ℝ,
not its Pi sup norm. They follow from nullity of the actual complex differential.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

lemma saddleDifferential_null_omega : ∑ j : Fin 3, saddleDifferential omega j ^ 2 = 0 := by
  rw [saddleDifferential_omega]
  simp [Fin.sum_univ_three, pow_two]
  ring_nf
  simp [Complex.I_sq]


lemma complex_null_real_dot_eq (c : Fin 3 → ℂ) (hc : ∑ j : Fin 3, c j ^ 2 = 0) :
    dotProduct (fun j ↦ (c j).re) (fun j ↦ (c j).re) =
      dotProduct (fun j ↦ (c j).im) (fun j ↦ (c j).im) := by
  have hr := congrArg Complex.re hc
  simp [Fin.sum_univ_three, pow_two, Complex.mul_re] at hr
  simp [dotProduct, Fin.sum_univ_three]
  linarith

lemma complex_null_real_dot_im_zero (c : Fin 3 → ℂ) (hc : ∑ j : Fin 3, c j ^ 2 = 0) :
    dotProduct (fun j ↦ (c j).re) (fun j ↦ (c j).im) = 0 := by
  have hi := congrArg Complex.im hc
  simp [Fin.sum_univ_three, pow_two, Complex.mul_im] at hi
  simp [dotProduct, Fin.sum_univ_three]
  linarith

lemma saddleRealDifferential_one (z : ℂ) :
    saddleRealDifferential z 1 = fun j ↦ (saddleDifferential z j).re := by
  ext j
  simp [saddleRealDifferential]


end SteklovLean.Costa
