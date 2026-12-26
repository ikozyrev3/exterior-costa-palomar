module

public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Topology CostaChallenge CostaChallenge.MarkedCompactificationData

abbrev CostaCapCircle := CostaChallenge.UnitCircle

def costaCapPolar (p : unitInterval × CostaCapCircle) : ClosedUnitDisk :=
  ⟨p.1.val • p.2.val,by
    simpa [Metric.mem_closedBall,norm_smul,abs_of_nonneg p.1.property.1]
      using p.1.property.2⟩

lemma costaCapPolar_norm (p : unitInterval × CostaCapCircle) :
    ‖(costaCapPolar p).val‖ = p.1.val := by
  simp [costaCapPolar,norm_smul,abs_of_nonneg p.1.property.1]

lemma costaCapPolar_one (w : CostaCapCircle) : costaCapPolar (1,w) = circleToDisk w := by
  apply Subtype.ext
  change (1:ℝ) • w.val = w.val
  exact one_smul _ _

lemma costaCapPolar_surjective : Function.Surjective costaCapPolar := by
  intro x
  by_cases hx : x.val = 0
  · let w : CostaCapCircle := ⟨WithLp.toLp 2 ![1,0],by
      simp [EuclideanSpace.norm_eq,Fin.sum_univ_two]⟩
    exact ⟨(0,w),Subtype.ext (by change (0:ℝ) • w.val = x.val; rw [zero_smul,hx])⟩
  let w : CostaCapCircle := ⟨‖x.val‖⁻¹ • x.val,by
    simp [norm_smul,hx]⟩
  let r : unitInterval := ⟨‖x.val‖,norm_nonneg _,by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property⟩
  refine ⟨(r,w),Subtype.ext ?_⟩
  change ‖x.val‖ • ‖x.val‖⁻¹ • x.val = x.val
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

/-- Descend continuous polar data through the collapsed center of the actual cap. -/
theorem costaCapPolar_descend {T : Type} [TopologicalSpace T]
    (g : unitInterval × CostaCapCircle → T) (hg : Continuous g)
    (h0 : ∀ w v, g (0,w) = g (0,v)) :
    ∃ f : ClosedUnitDisk → T, Continuous f ∧ ∀ p, f (costaCapPolar p) = g p := by
  have hp : Continuous costaCapPolar := by
    exact ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hq := hp.isClosedMap.isQuotientMap hp costaCapPolar_surjective
  let f := g ∘ Function.surjInv costaCapPolar_surjective
  have hf (p) : f (costaCapPolar p) = g p := by
    let q := Function.surjInv costaCapPolar_surjective (costaCapPolar p)
    have h : costaCapPolar q = costaCapPolar p := Function.surjInv_eq _ _
    have ht : q.1 = p.1 := Subtype.ext (by rw [← costaCapPolar_norm q,h,costaCapPolar_norm])
    change g q = g p
    by_cases hz : p.1.val = 0
    · have he : p.1 = 0 := Subtype.ext hz
      rw [← Prod.eta q,← Prod.eta p,ht,he]
      exact h0 _ _
    have he := congrArg Subtype.val h
    change q.1.val • q.2.val = p.1.val • p.2.val at he
    rw [ht] at he
    have hv := congrArg (fun z : Plane => p.1.val⁻¹ • z) he
    simp only [inv_smul_smul₀ hz] at hv
    exact congrArg g (Prod.ext ht (Subtype.ext hv))
  exact ⟨f,hq.continuous_iff.mpr (by rw [show f ∘ costaCapPolar = g from funext hf]; exact hg),hf⟩

/-- Identify the one-circle quotient by two embedded pieces meeting precisely
along the attaching circle. -/
theorem costaCappedSpace_homeomorph {M T : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] [TopologicalSpace T] [T2Space T]
    {n : ℕ} (D : MarkedCompactificationData M n 1)
    (u : M → T) (v : ClosedUnitDisk → T) (hu : Continuous u) (hv : Continuous v)
    (hi : Function.Injective u) (hj : Function.Injective v)
    (hb : ∀ w, u (D.boundaryParam 0 w) = v (circleToDisk w))
    (hover : ∀ x z, u x = v z → ∃ w, z = circleToDisk w)
    (hcover : ∀ y, y ∈ range u ∨ y ∈ range v) :
    Nonempty (CappedSpace D ≃ₜ T) := by
  let g : CappingCarrier M 1 → T := Sum.elim u (v ∘ Prod.snd)
  have hstep (a b) (h : cappingStep D a b) : g a = g b := by
    match a,b with
    | .inl x,.inr (i,z) =>
      obtain ⟨w,rfl,rfl⟩ := h
      rw [Subsingleton.elim i 0]
      exact hb w
    | .inl _,.inl _ | .inr _,_ => contradiction
  have hrel (a b) (h : (cappingSetoid D).r a b) : g a = g b := by
    change Relation.EqvGen _ a b at h
    induction h with
    | rel a b h => exact hstep a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  let f : CappedSpace D → T := Quotient.lift g hrel
  have hf : Continuous f := continuous_quot_lift hrel (hu.sumElim (hv.comp continuous_snd))
  have hglue (x : M) (i : Fin 1) (z) (h : u x = v z) :
      cappedInclusion D x = capDiskInclusion D i z := by
    obtain ⟨w,rfl⟩ := hover x z h
    rw [hi (h.trans (hb w).symm),Subsingleton.elim i 0]
    exact boundary_is_glued D _ _
  have hinj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    rintro (x|⟨i,z⟩) (y|⟨j,w⟩) h
    · rw [hi (show u x = u y from h)]
    · exact hglue x j w h
    · exact (hglue y i z h.symm).symm
    · rw [hj (show v z = v w from h),Subsingleton.elim i j]
  have hsur : Function.Surjective f := by
    intro y
    rcases hcover y with ⟨x,rfl⟩ | ⟨z,rfl⟩
    · exact ⟨cappedInclusion D x,rfl⟩
    · exact ⟨capDiskInclusion D 0 z,rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj,hsur⟩) hf⟩

end SteklovLean.Costa
