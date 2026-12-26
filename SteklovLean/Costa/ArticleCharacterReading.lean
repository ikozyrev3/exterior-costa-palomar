module

public import SteklovLean.Costa.ArticleSourceAveraging

@[expose] public section

/-! Character identification through an injective function reading. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa
open scoped NNReal

theorem signedPullback_fixed_iff {G V X : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    (χ : G →* ℝ)
    (P : G → V →ₗ[ℝ] V) (h1 : P 1 = LinearMap.id)
    (hm : ∀ e f u, P e (P f u) = P (f * e) u)
    (R : V → X → ℝ) (hR : Function.Injective R)
    (hsmul : ∀ (c : ℝ) u x, R (c • u) x = c * R u x)
    (A : G → X → X) (a1 : ∀ x, A 1 x = x)
    (am : ∀ e f x, A (e * f) x = A e (A f x))
    (hp : ∀ e u x, R (P e u) x = R u (A e x)) (u : V) :
    (∀ e, signedPullbackRepresentation χ P h1 hm e u = u) ↔
      (∀ e x, R u (A e x) = χ e * R u x) := by
  constructor
  · intro h e x
    have hh := congrArg (fun v => R v (A e x)) (h e)
    change R (χ e • P e⁻¹ u) (A e x) = R u (A e x) at hh
    rw [hsmul, hp, ← am, inv_mul_cancel, a1] at hh
    exact hh.symm
  · intro h e
    apply hR
    funext x
    change R (χ e • P e⁻¹ u) x = R u x
    rw [hsmul, hp, h, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem signedPullbackAverage_reading {G V X : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V]
    (χ : G →* ℝ) (P : G → V →ₗ[ℝ] V) (h1 : P 1 = LinearMap.id)
    (hm : ∀ e f u, P e (P f u) = P (f * e) u)
    (R : V → X → ℝ) (hR : Function.Injective R)
    (hsmul : ∀ (c : ℝ) u x, R (c • u) x = c * R u x)
    (A : G → X → X) (a1 : ∀ x, A 1 x = x)
    (am : ∀ e f x, A (e * f) x = A e (A f x))
    (hp : ∀ e u x, R (P e u) x = R u (A e x)) (u : V) :
    let v := finiteRepresentationAverage (signedPullbackRepresentation χ P h1 hm) u
    ∀ e x, R v (A e x) = χ e * R v x := by
  exact (signedPullback_fixed_iff χ P h1 hm R hR hsmul A a1 am hp _).1
    (finiteRepresentationAverage_invariant (signedPullbackRepresentation χ P h1 hm) u)

end SteklovLean.Costa
