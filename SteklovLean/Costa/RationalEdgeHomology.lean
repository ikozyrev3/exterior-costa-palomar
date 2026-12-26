module

public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

/-! Degree-one rational simplicial homology, using the actual Mathlib chain complex. -/
noncomputable section
namespace SteklovLean.Costa.RationalEdge
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial
set_option maxHeartbeats 1000000

abbrev Q := ModuleCat.of ℚ ℚ
abbrev chains (X : SSet.{0}) := X.chainComplex Q
abbrev simplex (X : SSet.{0}) (n : ℕ) := X _⦋n⦌
variable {X : SSet.{0}} {n : ℕ}

def gen (x : simplex X n) : (chains X).X n :=
  (X.ιChainComplex (R := Q) x) (1 : ℚ)

def extend {V : ModuleCat.{0} ℚ} (f : simplex X n → V) : (chains X).X n ⟶ V :=
  Sigma.desc (f := fun _ : simplex X n => Q)
    (fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (f x)))

lemma extend_gen {V : ModuleCat.{0} ℚ} (f : simplex X n → V) (x : simplex X n) :
    extend f (gen x) = f x := by
  unfold gen extend SSet.ιChainComplex
  rw [← ModuleCat.comp_apply,Sigma.ι_comp_desc]
  exact one_smul ℚ (f x)

lemma gen_ext {V : ModuleCat.{0} ℚ} {f g : (chains X).X n ⟶ V}
    (h : ∀ x : simplex X n, f (gen x) = g (gen x)) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro x
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact h x

lemma d_edge (x : simplex X 1) :
    (chains X).d 1 0 (gen x) = gen (X.δ 0 x) - gen (X.δ 1 x) := by
  unfold gen
  rw [← ModuleCat.comp_apply,X.ιChainComplex_d (n := 0),Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,← sub_eq_add_neg]
  rfl

lemma d_triangle (x : simplex X 2) :
    (chains X).d 2 1 (gen x) = gen (X.δ 0 x) - gen (X.δ 1 x) + gen (X.δ 2 x) := by
  unfold gen
  rw [← ModuleCat.comp_apply,X.ιChainComplex_d (n := 1),Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
    pow_zero,pow_one,neg_one_sq,one_smul,neg_smul,← sub_eq_add_neg]
  rfl

abbrev edges (X : SSet.{0}) := (chains X).opcycles 1
def edge (x : simplex X 1) : edges X := (chains X).pOpcycles 1 (gen x)

lemma triangle (x : simplex X 2) : edge (X.δ 1 x) = edge (X.δ 0 x) + edge (X.δ 2 x) := by
  have h := congrArg (fun f : (chains X).X 2 ⟶ edges X => f (gen x))
    ((chains X).d_pOpcycles 2 1)
  change (chains X).pOpcycles 1 ((chains X).d 2 1 (gen x)) = 0 at h
  rw [d_triangle,map_add,map_sub] at h
  unfold edge
  exact (sub_eq_zero.mp (by rw [add_sub_right_comm]; exact h)).symm

/-- A closed edge represents a class in the actual first homology object. -/
lemma loop_class (x : simplex X 1) (hx : X.δ 0 x = X.δ 1 x) :
    ∃ a : (chains X).homology 1, (chains X).homologyι 1 a = edge x := by
  let k : Q ⟶ (chains X).X 1 := X.ιChainComplex x
  have hk : k ≫ (chains X).d 1 0 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (chains X).d 1 0 (gen x) = 0
    rw [d_edge,hx,sub_self]
  let l := (chains X).liftCycles' k 0 rfl hk
  refine ⟨(chains X).homologyπ 1 (l (1 : ℚ)),?_⟩
  have hl : l ≫ (chains X).iCycles 1 = k := liftCycles_i _ _ _ _ _
  rw [← ModuleCat.comp_apply,homology_π_ι,← ModuleCat.comp_apply,
    ← Category.assoc,hl]
  rfl

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Additivity across each triangle is precisely what is needed for
an edge function to descend modulo boundaries of two-chains. -/
theorem descend (w : simplex X 1 → V)
    (hw : ∀ t : simplex X 2, w (X.δ 1 t) = w (X.δ 0 t) + w (X.δ 2 t)) :
    ∃ L : edges X →ₗ[ℚ] V, ∀ x, L (edge x) = w x := by
  let k := extend (V := ModuleCat.of ℚ V) w
  have hk : (chains X).d 2 1 ≫ k = 0 := by
    apply gen_ext
    intro t
    change k ((chains X).d 2 1 (gen t)) = (0 : V)
    rw [d_triangle,map_add,map_sub]
    dsimp only [k]
    rw [extend_gen,extend_gen,extend_gen,hw]
    simp
  let l := (chains X).descOpcycles' k 2 rfl hk
  refine ⟨l.hom,fun x => ?_⟩
  have hl : (chains X).pOpcycles 1 ≫ l = k := p_descOpcycles _ _ _ _ _
  change l ((chains X).pOpcycles 1 (gen x)) = w x
  rw [← ModuleCat.comp_apply,hl]
  exact extend_gen (V := ModuleCat.of ℚ V) w x

/-- An edge decomposition into a period part and a vertex difference
reduces every homology class to its period part. -/
theorem recover (L : edges X →ₗ[ℚ] V) (B : V →ₗ[ℚ] edges X)
    (P : simplex X 0 → edges X)
    (h : ∀ x : simplex X 1, edge x = B (L (edge x)) + (P (X.δ 0 x) - P (X.δ 1 x)))
    (a : (chains X).homology 1) :
    (chains X).homologyι 1 a = B (L ((chains X).homologyι 1 a)) := by
  let p := (chains X).pOpcycles 1
  let k := extend (V := edges X) P
  let b : edges X ⟶ edges X := ModuleCat.ofHom (B.comp L)
  have he : p = p ≫ b + (chains X).d 1 0 ≫ k := by
    apply gen_ext
    intro x
    change edge x = B (L (edge x)) + k ((chains X).d 1 0 (gen x))
    rw [d_edge,map_sub]
    dsimp only [k]
    rw [extend_gen,extend_gen]
    exact h x
  have he' : (chains X).homologyι 1 = (chains X).homologyι 1 ≫ b := by
    rw [← cancel_epi ((chains X).homologyπ 1),← Category.assoc,homology_π_ι]
    change (chains X).iCycles 1 ≫ p = ((chains X).iCycles 1 ≫ p) ≫ b
    conv => lhs; rw [he,Preadditive.comp_add,← Category.assoc,← Category.assoc,
      iCycles_d,Limits.zero_comp,add_zero]
  exact ConcreteCategory.congr_hom he' a

/-- The two edges used for reconstructing a period vector. -/
def periods (a b : edges X) : (Fin 2 → ℚ) →ₗ[ℚ] edges X :=
  (LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight b

/-- Compute first homology from the winding numbers of edges, a pair of
closed generators, and reduction of arbitrary edges modulo triangle boundaries. -/
theorem two_periods (w : simplex X 1 → Fin 2 → ℚ)
    (hw : ∀ t : simplex X 2, w (X.δ 1 t) = w (X.δ 0 t) + w (X.δ 2 t))
    (a b : simplex X 1) (ha : X.δ 0 a = X.δ 1 a) (hb : X.δ 0 b = X.δ 1 b)
    (hwa : w a = ![1,0]) (hwb : w b = ![0,1])
    (P : simplex X 0 → edges X)
    (h : ∀ x : simplex X 1, edge x =
      (w x 0 • edge a + w x 1 • edge b) + (P (X.δ 0 x) - P (X.δ 1 x))) :
    Nonempty ((chains X).homology 1 ≃ₗ[ℚ] (Fin 2 → ℚ)) := by
  obtain ⟨L,hL⟩ := descend w hw
  let F := L.comp ((chains X).homologyι 1).hom
  have hrec := recover L (periods (edge a) (edge b)) P (fun x => by rw [hL]; exact h x)
  have hi : Function.Injective F := by
    intro x y he
    apply (ModuleCat.mono_iff_injective ((chains X).homologyι 1)).mp inferInstance
    exact (hrec x).trans ((congrArg (periods (edge a) (edge b)) he).trans (hrec y).symm)
  have hs : Function.Surjective F := by
    obtain ⟨u,hu⟩ := loop_class a ha
    obtain ⟨v,hv⟩ := loop_class b hb
    have hFu : F u = ![1,0] := by
      change L ((chains X).homologyι 1 u) = _
      rw [hu,hL,hwa]
    have hFv : F v = ![0,1] := by
      change L ((chains X).homologyι 1 v) = _
      rw [hv,hL,hwb]
    intro z
    refine ⟨z 0 • u + z 1 • v,?_⟩
    rw [map_add,map_smul,map_smul,hFu,hFv]
    funext i
    fin_cases i <;> simp
  exact ⟨LinearEquiv.ofBijective F ⟨hi,hs⟩⟩

/-- Specialization to the unmodified Palomar genus definition. -/
theorem genus_one {T : Type} [TopologicalSpace T]
    (h : Nonempty ((chains (TopCat.toSSet.obj (TopCat.of T))).homology 1 ≃ₗ[ℚ] (Fin 2 → ℚ))) :
    CostaChallenge.HasHomologicalGenus T 1 := h

end SteklovLean.Costa.RationalEdge
