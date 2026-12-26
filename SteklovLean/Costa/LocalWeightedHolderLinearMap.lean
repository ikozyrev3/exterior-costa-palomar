module

public import SteklovLean.Costa.LocalWeightedHolderBanach

@[expose] public section

/-! Bounded postcomposition on full local weighted Holder graphs.
The operator bound is independent of the weights and local radii. -/
noncomputable section
namespace SteklovLean.Costa
open scoped Topology NNReal ENNReal
section General
variable {X F G : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [CompactSpace X] in
lemma localWeightedHolderDifference_post (α : ℝ≥0) (b ρ : X → ℝ)
    (L : F →L[ℝ] G) (f : X → F) (p : LocalWeightedHolderPairs X ρ) :
    localWeightedHolderDifference α b ρ (fun x => L (f x)) p =
      L (localWeightedHolderDifference α b ρ f p) := by
  simp only [localWeightedHolderDifference, map_smul, map_sub]

def localWeightedHolderPostContinuous (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (L : F →L[ℝ] G)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) : C(X, G) :=
  ⟨fun x => L (localWeightedHolderToContinuous α a ha b ρ u x),
    L.continuous.comp (localWeightedHolderToContinuous α a ha b ρ u).continuous⟩

lemma localWeightedHolderPost_member (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (L : F →L[ℝ] G)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    LocalWeightedHolderMember α b ρ (localWeightedHolderPostContinuous α a ha b ρ L u) := by
  apply (LocalWeightedHolderMember_iff_bound α b ρ _).mpr
  refine ⟨‖L‖ * ‖u.val.2‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  intro p
  change ‖localWeightedHolderDifference α b ρ
    (fun x => L (localWeightedHolderToContinuous α a ha b ρ u x)) p‖ ≤ _
  rw [localWeightedHolderDifference_post]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (localWeightedHolderSpace_difference_norm_bound α a ha b ρ u p) (norm_nonneg L))

def localWeightedHolderPost (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (L : F →L[ℝ] G)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    LocalWeightedHolderSpace (F := G) α a b ρ :=
  localWeightedHolderOfMember α a ha b ρ
    (localWeightedHolderPostContinuous α a ha b ρ L u)
    (localWeightedHolderPost_member α a ha b ρ L u)

lemma localWeightedHolderPost_read (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (L : F →L[ℝ] G)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    localWeightedHolderToContinuous α a ha b ρ (localWeightedHolderPost α a ha b ρ L u) =
      localWeightedHolderPostContinuous α a ha b ρ L u :=
  localWeightedHolderOfMember_toContinuous α a ha b ρ _ _

lemma localWeightedHolderPost_norm_le (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (L : F →L[ℝ] G)
    (u : LocalWeightedHolderSpace (F := F) α a b ρ) :
    ‖localWeightedHolderPost α a ha b ρ L u‖ ≤ ‖L‖ * ‖u‖ := by
  apply (localWeightedHolderSpace_norm_iff α a ha b ρ _ _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  rw [localWeightedHolderPost_read]
  have hu := (localWeightedHolderSpace_norm_iff α a ha b ρ u ‖u‖ (norm_nonneg u)).mp le_rfl
  constructor
  · intro x
    change ‖a x • L (localWeightedHolderToContinuous α a ha b ρ u x)‖ ≤ _
    rw [← L.map_smul]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu.1 x) (norm_nonneg L))
  · intro p
    change ‖localWeightedHolderDifference α b ρ
      (fun x => L (localWeightedHolderToContinuous α a ha b ρ u x)) p‖ ≤ _
    rw [localWeightedHolderDifference_post]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu.2 p) (norm_nonneg L))

def localWeightedHolderPostCLM (α : ℝ≥0) (a : C(X, ℝ))
    (ha : ∀ x, a x ≠ 0) (b ρ : X → ℝ) (L : F →L[ℝ] G) :
    LocalWeightedHolderSpace (F := F) α a b ρ →L[ℝ]
      LocalWeightedHolderSpace (F := G) α a b ρ :=
  LinearMap.mkContinuous
    { toFun := localWeightedHolderPost α a ha b ρ L
      map_add' := by
        intro u v
        apply localWeightedHolderToContinuous_injective α a ha b ρ
        simp only [localWeightedHolderPost_read]
        ext x
        change L (localWeightedHolderToContinuous α a ha b ρ (u + v) x) = _
        simp only [map_add, ContinuousMap.add_apply, localWeightedHolderPost_read, localWeightedHolderPostContinuous]
        rfl
      map_smul' := by
        intro t u
        apply localWeightedHolderToContinuous_injective α a ha b ρ
        simp only [localWeightedHolderPost_read]
        ext x
        change L (localWeightedHolderToContinuous α a ha b ρ (t • u) x) = _
        simp only [map_smul, ContinuousMap.smul_apply, localWeightedHolderPost_read, localWeightedHolderPostContinuous,
          RingHom.id_apply]
        rfl }
    ‖L‖ (localWeightedHolderPost_norm_le α a ha b ρ L)

abbrev scaledLocalHolderPostCLM (α : ℝ≥0) (w : C(X, ℝ))
    (hw : ∀ x, 0 < w x) (L : F →L[ℝ] G) :
    ScaledLocalHolderSpace (F := F) α w →L[ℝ] ScaledLocalHolderSpace (F := G) α w :=
  localWeightedHolderPostCLM α w (fun x => (hw x).ne')
    (fun x => w x ^ (1 + (α : ℝ))) (fun x => w x / (8 * Real.pi)) L

lemma scaledLocalHolderPostCLM_read (α : ℝ≥0) (w : C(X, ℝ))
    (hw : ∀ x, 0 < w x) (L : F →L[ℝ] G)
    (u : ScaledLocalHolderSpace (F := F) α w) (x : X) :
    scaledLocalHolderToContinuous α w hw (scaledLocalHolderPostCLM α w hw L u) x =
      L (scaledLocalHolderToContinuous α w hw u x) := by
  exact congrArg (fun f : C(X, G) => f x) (localWeightedHolderPost_read α w
    (fun x => (hw x).ne') _ _ L u)


end General
end SteklovLean.Costa
