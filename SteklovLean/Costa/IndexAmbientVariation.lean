module

public import SteklovLean.Costa.SmallAmbientPerturbation
public import SteklovLean.Costa.Statement.IndexStatement

@[expose] public section

/-! From compactly supported ambient fields to admissible area variations. -/
noncomputable section
namespace CostaChallenge
open Set Filter
open scoped ContDiff Topology NNReal


/-- Compactly supported smooth fields with negative area Hessian for their
linear variations yield the global family required by the index statement. -/
theorem hasNegativeAreaSpace_of_fields {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold SurfaceModel ∞ N]
    (X : SurfaceImmersion N) {n : ℕ} (C : Set N) (hC : IsCompact C)
    (V : Fin n → Space → Space)
    (hc : ∀ i, HasCompactSupport (V i)) (hs : ∀ i, ContDiff ℝ ∞ (V i))
    (hS : ∀ i x, x ∈ UnitSphere → V i x = 0)
    (hfix : ∀ i p, p ∉ C → V i (X.toFun p) = 0)
    (hneg : ∀ a : Fin n → ℝ, a ≠ 0 →
      deriv (deriv (fun t : ℝ ↦
        ((MeasureTheory.Measure.euclideanHausdorffMeasure 2)
          ((fun x : Space ↦ x + ∑ i, (t * a i) • V i x) '' (X.toFun '' C))).toReal)) 0 < 0) :
    HasNegativeAreaSpace X n := by
  obtain ⟨r, hr, F, hF, h0, hSphere, hfixed, hlin⟩ := exists_fieldVariation V hc hs hS
  refine ⟨C, hC, F, hF, h0, hSphere, ?_, ?_⟩
  · intro a p hp
    exact hfixed a _ (fun i ↦ hfix i p hp)
  · intro a ha
    have he : (fun t : ℝ ↦
        ((MeasureTheory.Measure.euclideanHausdorffMeasure 2)
          ((F (t • a)) '' (X.toFun '' C))).toReal) =ᶠ[𝓝 0]
        (fun t : ℝ ↦
          ((MeasureTheory.Measure.euclideanHausdorffMeasure 2)
            ((fun x : Space ↦ x + ∑ i, (t * a i) • V i x) '' (X.toFun '' C))).toReal) := by
      have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |(t • a) i| ≤ r := by
        apply Filter.eventually_all.mpr
        intro i
        have hc : ContinuousAt (fun t : ℝ ↦ |(t • a) i|) 0 := by fun_prop
        exact (hc.eventually_lt continuousAt_const (by simpa using hr)).mono
          (fun t h ↦ h.le)
      filter_upwards [ht] with t ht
      have heq : (F (t • a) : Space → Space) =
          (fun x : Space ↦ x + ∑ i, (t * a i) • V i x) := by
        funext x
        simpa only [Pi.smul_apply, smul_eq_mul] using hlin (t • a) ht x
      rw [heq]
    rw [he.deriv.deriv_eq]
    exact hneg a ha

end CostaChallenge
