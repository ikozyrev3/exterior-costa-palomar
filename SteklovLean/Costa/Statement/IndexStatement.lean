module

public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

/-! Finite-dimensional area variations on the actual immersed surface. -/
noncomputable section
namespace CostaChallenge
open Set
open scoped ContDiff Topology

/-- A compactly supported smooth family of ambient variations preserving the
unit sphere. Negativity is tested on the area of the actual compact patch. -/
def HasNegativeAreaSpace {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold SurfaceModel ∞ N]
    (X : SurfaceImmersion N) (n : ℕ) : Prop :=
  ∃ K : Set N, IsCompact K ∧ ∃ F : (Fin n → ℝ) → Space ≃ₜ Space,
    ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × Space ↦ F p.1 p.2) ∧
    F 0 = Homeomorph.refl Space ∧
    (∀ a, (F a) '' UnitSphere = UnitSphere) ∧
    (∀ a p, p ∉ K → F a (X.toFun p) = X.toFun p) ∧
    ∀ a ≠ 0, deriv (deriv (fun t : ℝ ↦
      ((MeasureTheory.Measure.euclideanHausdorffMeasure 2)
        ((F (t • a)) '' (X.toFun '' K))).toReal)) 0 < 0


/-- A negative family of positive dimension supplies an unstable variation. -/
theorem HasNegativeAreaSpace.unstable {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold SurfaceModel ∞ N]
    {X : SurfaceImmersion N} {n : ℕ} (h : HasNegativeAreaSpace X (n+1)) :
    HasNegativeAreaVariation X := by
  classical
  obtain ⟨K, hK, F, hF, h0, hS, hfix, hneg⟩ := h
  let e : Fin (n+1) → ℝ := Pi.single 0 1
  have he : e ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simp [e] at hh
  refine ⟨K, hK, fun t ↦ F (t • e), ?_, ?_, ?_, ?_, hneg e he⟩
  · have hc : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ (p.1 • e, p.2)) := by fun_prop
    exact hF.comp hc
  · simpa using h0
  · intro t
    exact hS _
  · intro t p hp
    exact hfix (t • e) p hp


end CostaChallenge


