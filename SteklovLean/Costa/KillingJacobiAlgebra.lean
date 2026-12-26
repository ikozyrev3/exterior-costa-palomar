module

public import SteklovLean.Costa.IndexArticleSmoothLimit

@[expose] public section

/-! # Algebra of the second fundamental form in an arbitrary chart

For tangent vectors `a, b`, the unit normal `N` and its derivatives `p, q` in
the two coordinate directions, minimality means that the shape operator
anticommutes with the rotation by a right angle. These identities give the
Jacobi equation of a Killing field without the Codazzi equations. -/
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge

local infixl:74 " ⋆ " => costaIndexCross

theorem cross_ext {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

theorem cross_apply0 (x y : Space) : (x ⋆ y) 0 = x 1 * y 2 - x 2 * y 1 := by
  simp [costaIndexCross, cross_apply]
theorem cross_apply1 (x y : Space) : (x ⋆ y) 1 = x 2 * y 0 - x 0 * y 2 := by
  simp [costaIndexCross, cross_apply]
theorem cross_apply2 (x y : Space) : (x ⋆ y) 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [costaIndexCross, cross_apply]

theorem space_inner (x y : Space) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

macro "cross_tac" : tactic => `(tactic| (
  apply cross_ext <;>
  simp only [cross_apply0, cross_apply1, cross_apply2, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, space_inner] <;> ring))


variable {a b p q N : Space} {W : ℝ}


end SteklovLean.Costa
