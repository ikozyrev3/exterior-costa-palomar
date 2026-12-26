module

public import SteklovLean.Costa.CompactHolderBanach
public import SteklovLean.Costa.LocalWeightedHolderBanach

@[expose] public section

/-! Fixed positive-weight comparison of the actual local Holder carrier with
all global Holder functions. Constants depend on explicit lower bounds. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology NNReal ENNReal

section General
variable {X F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma localWeighted_positive_lower_bound (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ w x := by
  let v := localWeightedHolderInverseWeight w (fun x ↦ (hw x).ne')
  have hN : 0 < ‖v‖+1 := by positivity
  refine ⟨1/(‖v‖+1), by positivity, fun x ↦ ?_⟩
  apply (div_le_iff₀ hN).mpr
  have hx : (w x)⁻¹ ≤ ‖v‖+1 := by
    have hv := v.norm_coe_le_norm x
    change ‖(w x)⁻¹‖ ≤ ‖v‖ at hv
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw x))] at hv
    linarith
  have hm := mul_le_mul_of_nonneg_right hx (hw x).le
  rw [inv_mul_cancel₀ (hw x).ne'] at hm
  nlinarith

omit [CompactSpace X] in
lemma localWeightedHolderDifference_norm_le (α C B : ℝ≥0) (b ρ : X → ℝ)
    (hb : ∀ x, 0 ≤ b x) (hB : ∀ x, b x ≤ (B : ℝ)) (f : C(X, F)) (hf : HolderWith C α f)
    (p : LocalWeightedHolderPairs X ρ) :
    ‖localWeightedHolderDifference α b ρ f p‖ ≤ (B : ℝ)*(C : ℝ) := by
  have hd : 0 < dist p.val.2.1 p.val.2.2 ^ (α : ℝ) :=
    Real.rpow_pos_of_pos (dist_pos.mpr p.property.1) _
  rw [localWeightedHolderDifference_norm α b ρ hb]
  apply (div_le_iff₀ hd).mpr
  have hf' : ‖f p.val.2.1-f p.val.2.2‖ ≤ (C : ℝ)*dist p.val.2.1 p.val.2.2 ^ (α : ℝ) := by
    simpa only [dist_eq_norm] using hf.dist_le p.val.2.1 p.val.2.2
  calc
    _ ≤ b p.val.1 * ((C : ℝ)*dist p.val.2.1 p.val.2.2 ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hf' (hb _)
    _ = (b p.val.1 * (C : ℝ))*dist p.val.2.1 p.val.2.2 ^ (α : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB _) C.coe_nonneg) hd.le

omit [CompactSpace X] in
lemma localWeightedHolderMember_of_holderWith (α C B : ℝ≥0) (b ρ : X → ℝ)
    (hb : ∀ x, 0 ≤ b x) (hB : ∀ x, b x ≤ (B : ℝ)) (f : C(X, F)) (hf : HolderWith C α f) :
    LocalWeightedHolderMember α b ρ f := by
  apply (LocalWeightedHolderMember_iff_bound α b ρ f).mpr
  exact ⟨(B : ℝ)*(C : ℝ), by positivity,
    localWeightedHolderDifference_norm_le α C B b ρ hb hB f hf⟩

lemma localWeightedHolderMember_holderWith (α : ℝ≥0) (b ρ : X → ℝ)
    (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) (hb : ∀ x, β ≤ b x) (hρ : ∀ x, r ≤ ρ x)
    (f : C(X, F)) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ p : LocalWeightedHolderPairs X ρ, ‖localWeightedHolderDifference α b ρ f p‖ ≤ K) :
    HolderWith (Real.toNNReal (K/β + 2*‖f‖/r^(α : ℝ))) α f := by
  have hb0 : ∀ x, 0 ≤ b x := fun x ↦ hβ.le.trans (hb x)
  have hpow : 0 < r ^ (α : ℝ) := Real.rpow_pos_of_pos hr _
  have hC : 0 ≤ K/β + 2*‖f‖/r^(α : ℝ) := by positivity
  apply compactHolderWith_of_dist_bound
  intro x y
  rw [Real.coe_toNNReal _ hC, dist_eq_norm]
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  have hd : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
  by_cases hnear : dist x y < r
  · let p : LocalWeightedHolderPairs X ρ := ⟨(x,(x,y)), hxy,
      by simpa only [dist_self] using hr.trans_le (hρ x),
      by simpa only [dist_comm] using hnear.trans_le (hρ x)⟩
    have hq := hf p
    rw [localWeightedHolderDifference_norm α b ρ hb0] at hq
    change b x * ‖f x-f y‖ / dist x y ^ (α : ℝ) ≤ K at hq
    have hm := (div_le_iff₀ hd).mp hq
    have hbase : ‖f x-f y‖ ≤ (K/β)*dist x y ^ (α : ℝ) := by
      calc
        _ ≤ (K*dist x y ^ (α : ℝ))/β := (le_div_iff₀ hβ).mpr (by
          have ht := mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (f x-f y))
          nlinarith)
        _ = _ := by ring
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ 2*‖f‖/r^(α : ℝ) by positivity)) hd.le)
  · have hfar : r ≤ dist x y := le_of_not_gt hnear
    have hp : r ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) := Real.rpow_le_rpow hr.le hfar α.coe_nonneg
    calc
      _ ≤ ‖f x‖+‖f y‖ := norm_sub_le _ _
      _ ≤ 2*‖f‖ := by linarith [f.norm_coe_le_norm x, f.norm_coe_le_norm y]
      _ = (2*‖f‖/r^(α : ℝ))*r^(α : ℝ) := by field_simp
      _ ≤ (2*‖f‖/r^(α : ℝ))*dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (show 0 ≤ K/β by positivity)) hd.le

lemma localWeightedHolderMember_iff_memHolder (α : ℝ≥0) (b : C(X, ℝ))
    (hb : ∀ x, 0 < b x) (ρ : X → ℝ) (r : ℝ) (hr : 0 < r) (hρ : ∀ x, r ≤ ρ x)
    (f : C(X, F)) : LocalWeightedHolderMember α b ρ f ↔ MemHolder α f := by
  constructor
  · intro hf
    obtain ⟨β, hβ, hβb⟩ := localWeighted_positive_lower_bound b hb
    obtain ⟨K, hK, hquot⟩ := (LocalWeightedHolderMember_iff_bound α b ρ f).mp hf
    exact (localWeightedHolderMember_holderWith α b ρ β r hβ hr hβb hρ f K hK hquot).memHolder
  · intro hf
    apply localWeightedHolderMember_of_holderWith α (nnHolderNorm α f) ‖b‖₊ b ρ (fun x ↦ (hb x).le)
    · intro x
      exact (le_abs_self (b x)).trans (b.norm_coe_le_norm x)
    · exact hf.holderWith

def scaledLocalHolderSeminormWeight (α : ℝ≥0) (w : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x ↦ w x ^ (1+(α : ℝ)), (Real.continuous_rpow_const (by positivity : 0 ≤ 1+(α : ℝ))).comp w.continuous⟩

lemma scaledLocalHolderMember_iff_memHolder (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (f : C(X, F)) :
    LocalWeightedHolderMember α (fun x ↦ w x ^ (1+(α : ℝ))) (fun x ↦ w x/(8*Real.pi)) f ↔
      MemHolder α f := by
  obtain ⟨c, hc, hcw⟩ := localWeighted_positive_lower_bound w hw
  exact localWeightedHolderMember_iff_memHolder α (scaledLocalHolderSeminormWeight α w)
    (fun x ↦ Real.rpow_pos_of_pos (hw x) _) _ (c/(8*Real.pi)) (by positivity)
    (fun x ↦ div_le_div_of_nonneg_right (hcw x) (by positivity)) f

lemma scaledLocalHolderToContinuous_range_memHolder (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    Set.range (scaledLocalHolderToContinuous (F := F) α w hw) = {f : C(X, F) | MemHolder α f} := by
  rw [scaledLocalHolderToContinuous_range α w hw]
  ext f
  exact scaledLocalHolderMember_iff_memHolder α w hw f

lemma scaledLocalHolderSpace_memHolder (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (u : ScaledLocalHolderSpace (F := F) α w) :
    MemHolder α (scaledLocalHolderToContinuous α w hw u) :=
  (scaledLocalHolderMember_iff_memHolder α w hw _).mp
    (localWeightedHolderSpace_member α w (fun x ↦ (hw x).ne') _ _ u)

def scaledLocalHolderOfMemHolder (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (f : C(X, F)) (hf : MemHolder α f) : ScaledLocalHolderSpace (F := F) α w :=
  localWeightedHolderOfMember α w (fun x ↦ (hw x).ne') _ _ f
    ((scaledLocalHolderMember_iff_memHolder α w hw f).mpr hf)

lemma scaledLocalHolderOfMemHolder_toContinuous (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (f : C(X, F)) (hf : MemHolder α f) :
    scaledLocalHolderToContinuous α w hw (scaledLocalHolderOfMemHolder α w hw f hf) = f :=
  localWeightedHolderOfMember_toContinuous _ _ _ _ _ _ _

def scaledLocalHolderToHolderLinear (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    ScaledLocalHolderSpace (F := F) α w →ₗ[ℝ] CompactHolderSpace (X := X) (F := F) α where
  toFun u := compactHolderOfMemHolder α (scaledLocalHolderToContinuous α w hw u)
    (scaledLocalHolderSpace_memHolder α w hw u)
  map_add' u v := by
    apply compactHolderToContinuous_injective α
    exact (scaledLocalHolderToContinuous α w hw).map_add u v
  map_smul' c u := by
    apply compactHolderToContinuous_injective α
    exact (scaledLocalHolderToContinuous α w hw).map_smul c u


def holderToScaledLocalHolderLinear (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    CompactHolderSpace (X := X) (F := F) α →ₗ[ℝ] ScaledLocalHolderSpace (F := F) α w where
  toFun f := scaledLocalHolderOfMemHolder α w hw (compactHolderToContinuous α f)
    (compactHolderSpace_memHolder α f)
  map_add' f g := by
    apply scaledLocalHolderToContinuous_injective α w hw
    simp only [scaledLocalHolderOfMemHolder_toContinuous, map_add]
  map_smul' c f := by
    apply scaledLocalHolderToContinuous_injective α w hw
    simp only [scaledLocalHolderOfMemHolder_toContinuous, map_smul, RingHom.id_apply]

lemma holderToScaledLocalHolderLinear_reading (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (f : CompactHolderSpace (X := X) (F := F) α) :
    scaledLocalHolderToContinuous α w hw (holderToScaledLocalHolderLinear α w hw f) =
      compactHolderToContinuous α f :=
  scaledLocalHolderOfMemHolder_toContinuous α w hw (compactHolderToContinuous α f) (compactHolderSpace_memHolder α f)

section Complete
variable [CompleteSpace F]

omit [CompleteSpace F] in
lemma scaledLocalHolderToHolderLinear_graph_closed (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    IsClosed ((scaledLocalHolderToHolderLinear (F := F) α w hw).graph :
      Set (ScaledLocalHolderSpace (F := F) α w × CompactHolderSpace (X := X) (F := F) α)) := by
  have he : ((scaledLocalHolderToHolderLinear (F := F) α w hw).graph :
      Set (ScaledLocalHolderSpace (F := F) α w × CompactHolderSpace (X := X) (F := F) α)) =
      {p | compactHolderToContinuous α p.2 = scaledLocalHolderToContinuous α w hw p.1} := by
    ext p
    change p.2 = scaledLocalHolderToHolderLinear α w hw p.1 ↔
      compactHolderToContinuous α p.2 = scaledLocalHolderToContinuous α w hw p.1
    constructor
    · exact fun h ↦ congrArg (compactHolderToContinuous α) h
    · exact fun h ↦ compactHolderToContinuous_injective α h
  rw [he]
  exact isClosed_eq ((compactHolderToContinuous α).continuous.comp continuous_snd)
    ((scaledLocalHolderToContinuous α w hw).continuous.comp continuous_fst)

omit [CompleteSpace F] in
lemma holderToScaledLocalHolderLinear_graph_closed (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    IsClosed ((holderToScaledLocalHolderLinear (F := F) α w hw).graph :
      Set (CompactHolderSpace (X := X) (F := F) α × ScaledLocalHolderSpace (F := F) α w)) := by
  have he : ((holderToScaledLocalHolderLinear (F := F) α w hw).graph :
      Set (CompactHolderSpace (X := X) (F := F) α × ScaledLocalHolderSpace (F := F) α w)) =
      {p | scaledLocalHolderToContinuous α w hw p.2 = compactHolderToContinuous α p.1} := by
    ext p
    change p.2 = holderToScaledLocalHolderLinear α w hw p.1 ↔
      scaledLocalHolderToContinuous α w hw p.2 = compactHolderToContinuous α p.1
    constructor
    · intro h
      exact (congrArg (scaledLocalHolderToContinuous α w hw) h).trans
        (holderToScaledLocalHolderLinear_reading α w hw p.1)
    · intro h
      apply scaledLocalHolderToContinuous_injective α w hw
      exact h.trans (holderToScaledLocalHolderLinear_reading α w hw p.1).symm
  rw [he]
  exact isClosed_eq ((scaledLocalHolderToContinuous α w hw).continuous.comp continuous_snd)
    ((compactHolderToContinuous α).continuous.comp continuous_fst)

def scaledLocalHolderToHolder (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    ScaledLocalHolderSpace (F := F) α w →L[ℝ] CompactHolderSpace (X := X) (F := F) α :=
  ContinuousLinearMap.ofIsClosedGraph (scaledLocalHolderToHolderLinear_graph_closed α w hw)

def holderToScaledLocalHolder (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    CompactHolderSpace (X := X) (F := F) α →L[ℝ] ScaledLocalHolderSpace (F := F) α w :=
  ContinuousLinearMap.ofIsClosedGraph (holderToScaledLocalHolderLinear_graph_closed α w hw)

lemma scaledLocalHolderToHolder_reading (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (u : ScaledLocalHolderSpace (F := F) α w) :
    compactHolderToContinuous α (scaledLocalHolderToHolder α w hw u) =
      scaledLocalHolderToContinuous α w hw u := rfl

lemma holderToScaledLocalHolder_reading (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (f : CompactHolderSpace (X := X) (F := F) α) :
    scaledLocalHolderToContinuous α w hw (holderToScaledLocalHolder α w hw f) =
      compactHolderToContinuous α f := holderToScaledLocalHolderLinear_reading α w hw f

lemma scaledLocalHolderToHolder_left_inverse (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    Function.LeftInverse (holderToScaledLocalHolder (F := F) α w hw) (scaledLocalHolderToHolder α w hw) := by
  intro u
  apply scaledLocalHolderToContinuous_injective α w hw
  rw [holderToScaledLocalHolder_reading, scaledLocalHolderToHolder_reading]

lemma scaledLocalHolderToHolder_right_inverse (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    Function.RightInverse (holderToScaledLocalHolder (F := F) α w hw) (scaledLocalHolderToHolder α w hw) := by
  intro f
  apply compactHolderToContinuous_injective α
  rw [scaledLocalHolderToHolder_reading, holderToScaledLocalHolder_reading]

def scaledLocalHolderIso (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    ScaledLocalHolderSpace (F := F) α w ≃L[ℝ] CompactHolderSpace (X := X) (F := F) α :=
  ContinuousLinearEquiv.equivOfInverse (scaledLocalHolderToHolder α w hw) (holderToScaledLocalHolder α w hw)
    (scaledLocalHolderToHolder_left_inverse α w hw) (scaledLocalHolderToHolder_right_inverse α w hw)

lemma scaledLocalHolderIso_reading (α : ℝ≥0) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (u : ScaledLocalHolderSpace (F := F) α w) :
    compactHolderToContinuous α (scaledLocalHolderIso α w hw u) = scaledLocalHolderToContinuous α w hw u := rfl


end Complete
end General
end SteklovLean.Costa
