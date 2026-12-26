module

public import SteklovLean.Costa.FlatTorusIsometries
public import SteklovLean.Costa.GaussNormal

@[expose] public section

/-! The genuine symmetry homomorphism into isometries of the punctured quotient torus. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set
open scoped ComplexConjugate

def costaHorizontalEmbedding (z : ℂ) : CostaAmbient := WithLp.toLp 2 ![z.re, z.im, 0]

lemma costaHorizontalEmbedding_injective : Function.Injective costaHorizontalEmbedding := by
  intro z w h
  apply Complex.ext
  · exact congrArg (fun v : CostaAmbient ↦ v 0) h
  · exact congrArg (fun v : CostaAmbient ↦ v 1) h

lemma costaAmbientRotation_horizontal (z : ℂ) :
    costaAmbientRotation (costaHorizontalEmbedding z) = costaHorizontalEmbedding (I * z) := by
  ext j
  fin_cases j <;> simp [costaHorizontalEmbedding, costaAmbientRotation_apply, Complex.mul_re, Complex.mul_im]

lemma costaAmbientReflection_horizontal (z : ℂ) :
    costaAmbientReflection (costaHorizontalEmbedding z) = costaHorizontalEmbedding (conj z) := by
  ext j
  fin_cases j <;> simp [costaHorizontalEmbedding, costaAmbientReflection_apply]

lemma costaAmbientRotation_pow_horizontal (n : ℕ) (z : ℂ) :
    (costaAmbientRotation ^ n) (costaHorizontalEmbedding z) = costaHorizontalEmbedding (I ^ n * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [costaAmbientRotation_horizontal, ih]
    congr 1
    ring

def costaPlaneDihedralMap : DihedralGroup 4 → ℂ → ℂ
  | .r i, z => I ^ i.val * z
  | .sr i, z => conj (I ^ i.val * z)

lemma costaDihedralRepresentation_horizontal (g : DihedralGroup 4) (z : ℂ) :
    costaDihedralRepresentation g (costaHorizontalEmbedding z) = costaHorizontalEmbedding (costaPlaneDihedralMap g z) := by
  cases g with
  | r i => exact costaAmbientRotation_pow_horizontal i.val z
  | sr i =>
    change costaAmbientReflection ((costaAmbientRotation ^ i.val) (costaHorizontalEmbedding z)) = _
    rw [costaAmbientRotation_pow_horizontal, costaAmbientReflection_horizontal]
    rfl

lemma costaPlaneDihedralMap_mul (g h : DihedralGroup 4) (z : ℂ) :
    costaPlaneDihedralMap (g * h) z = costaPlaneDihedralMap g (costaPlaneDihedralMap h z) := by
  apply costaHorizontalEmbedding_injective
  calc
    _ = costaDihedralRepresentation (g * h) (costaHorizontalEmbedding z) :=
      (costaDihedralRepresentation_horizontal _ _).symm
    _ = costaDihedralRepresentation g (costaDihedralRepresentation h (costaHorizontalEmbedding z)) := by rw [map_mul]; rfl
    _ = _ := by rw [costaDihedralRepresentation_horizontal, costaDihedralRepresentation_horizontal]

lemma costaPuncturedQuarterTurn_pow_lift (n : ℕ) (q : costaRegularTorusOpen) (z : ℂ)
    (hq : (q : CostaParameterTorus) = (z : CostaParameterTorus)) :
    (((costaPuncturedQuarterTurn ^ n) q : costaRegularTorusOpen) : CostaParameterTorus) =
      ((I ^ n * z : ℂ) : CostaParameterTorus) := by
  induction n generalizing q z with
  | zero => simpa only [pow_zero, one_mul, Homeomorph.one_apply] using hq
  | succ n ih =>
    change (((costaPuncturedQuarterTurn ^ n) (costaPuncturedQuarterTurn q) : costaRegularTorusOpen) :
      CostaParameterTorus) = _
    have hR : ((costaPuncturedQuarterTurn q : costaRegularTorusOpen) : CostaParameterTorus) =
        ((I * z : ℂ) : CostaParameterTorus) := by
      change costaTorusQuarterTurn (q : CostaParameterTorus) = _
      rw [hq, costaTorusQuarterTurn_coe]
    rw [ih _ _ hR]
    congr 1
    rw [pow_succ]
    ring

lemma costaPuncturedDihedralMap_lift (g : DihedralGroup 4) (q : costaRegularTorusOpen) (z : ℂ)
    (hq : (q : CostaParameterTorus) = (z : CostaParameterTorus)) :
    ((costaPuncturedDihedralMap g q : costaRegularTorusOpen) : CostaParameterTorus) =
      ((costaPlaneDihedralMap g z : ℂ) : CostaParameterTorus) := by
  cases g with
  | r i => exact costaPuncturedQuarterTurn_pow_lift i.val q z hq
  | sr i =>
    change costaTorusConj (((costaPuncturedQuarterTurn ^ i.val) q : costaRegularTorusOpen) : CostaParameterTorus) = _
    rw [costaPuncturedQuarterTurn_pow_lift _ _ _ hq, costaTorusConj_coe]
    rfl

lemma costaPuncturedDihedralMap_mul (g h : DihedralGroup 4) :
    costaPuncturedDihedralMap (g * h) = costaPuncturedDihedralMap g * costaPuncturedDihedralMap h := by
  apply Homeomorph.ext
  intro q
  apply Subtype.ext
  let z := Quotient.out (q : CostaParameterTorus)
  have hq : (q : CostaParameterTorus) = (z : CostaParameterTorus) := (Quotient.out_eq _).symm
  have hh := costaPuncturedDihedralMap_lift h q z hq
  have hg := costaPuncturedDihedralMap_lift g (costaPuncturedDihedralMap h q) (costaPlaneDihedralMap h z) hh
  change ((costaPuncturedDihedralMap (g * h) q : costaRegularTorusOpen) : CostaParameterTorus) =
    ((costaPuncturedDihedralMap g (costaPuncturedDihedralMap h q) : costaRegularTorusOpen) : CostaParameterTorus)
  rw [costaPuncturedDihedralMap_lift _ _ _ hq, hg, costaPlaneDihedralMap_mul]


def costaPuncturedDihedralIsometryHom : DihedralGroup 4 →* (costaRegularTorusOpen ≃ᵢ costaRegularTorusOpen) where
  toFun := costaPuncturedDihedralIsometry
  map_one' := by ext q; rfl
  map_mul' g h := by
    apply IsometryEquiv.ext
    intro q
    exact congrArg (fun e : costaRegularTorusOpen ≃ₜ costaRegularTorusOpen ↦ e q) (costaPuncturedDihedralMap_mul g h)

def costaArticleDihedralHom : DihedralGroup 4 →* costaArticleSymmetryGroup where
  toFun g := ⟨costaDihedralRepresentation g, costaArticleSymmetryGroup_eq.ge ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one costaDihedralRepresentation)
  map_mul' g h := Subtype.ext (map_mul costaDihedralRepresentation g h)

lemma costaArticleDihedralHom_bijective : Function.Bijective costaArticleDihedralHom := by
  constructor
  · intro g h he
    exact costaDihedralRepresentation_injective (congrArg Subtype.val he)
  · intro e
    obtain ⟨g, hg⟩ := costaArticleSymmetryGroup_preimage e
    exact ⟨g, Subtype.ext hg⟩

def costaArticleDihedralEquiv : DihedralGroup 4 ≃* costaArticleSymmetryGroup :=
  MulEquiv.ofBijective costaArticleDihedralHom costaArticleDihedralHom_bijective

lemma costaArticleDihedralEquiv_symm_rep (e : costaArticleSymmetryGroup) :
    costaDihedralRepresentation (costaArticleDihedralEquiv.symm e) = e.val :=
  congrArg Subtype.val (costaArticleDihedralEquiv.apply_symm_apply e)

/-- The symmetry homomorphism on the article's actual orthogonal subgroup. -/
def costaArticleSourceAction : costaArticleSymmetryGroup →* (costaRegularTorusOpen ≃ᵢ costaRegularTorusOpen) :=
  costaPuncturedDihedralIsometryHom.comp costaArticleDihedralEquiv.symm.toMonoidHom

lemma costaArticleSourceAction_position (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaEuclideanTorusMap (costaArticleSourceAction e q) = e.val (costaEuclideanTorusMap q) := by
  change costaEuclideanTorusMap (costaPuncturedDihedralMap (costaArticleDihedralEquiv.symm e) q) = _
  rw [costaEuclideanTorusMap_dihedral, costaArticleDihedralEquiv_symm_rep]

lemma costaArticleSourceAction_normal (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaUnitNormal (costaArticleSourceAction e q) = costaArticleCharacter e • e.val (costaUnitNormal q) := by
  change costaUnitNormal (costaPuncturedDihedralMap (costaArticleDihedralEquiv.symm e) q) = _
  rw [costaUnitNormal_dihedral]
  have hc : costaDihedralCharacter (costaArticleDihedralEquiv.symm e) = costaArticleCharacter e := by
    unfold costaDihedralCharacter costaArticleCharacter
    rw [costaArticleDihedralEquiv_symm_rep]
  rw [hc, costaArticleDihedralEquiv_symm_rep]

def costaSaddleParameter : costaRegularTorusOpen :=
  ⟨(omega : CostaParameterTorus), (mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters⟩

lemma costaPuncturedQuarterTurn_saddle : costaPuncturedQuarterTurn costaSaddleParameter = costaSaddleParameter :=
  Subtype.ext costaTorusQuarterTurn_saddle

lemma costaPuncturedConj_saddle : costaPuncturedConj costaSaddleParameter = costaSaddleParameter :=
  Subtype.ext costaTorusConj_saddle

lemma costaPuncturedQuarterTurn_pow_saddle (n : ℕ) :
    (costaPuncturedQuarterTurn ^ n) costaSaddleParameter = costaSaddleParameter := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (costaPuncturedQuarterTurn ^ n) (costaPuncturedQuarterTurn costaSaddleParameter) = _
    rw [costaPuncturedQuarterTurn_saddle, ih]

lemma costaPuncturedDihedralMap_saddle (g : DihedralGroup 4) :
    costaPuncturedDihedralMap g costaSaddleParameter = costaSaddleParameter := by
  cases g with
  | r i => exact costaPuncturedQuarterTurn_pow_saddle i.val
  | sr i =>
    change costaPuncturedConj ((costaPuncturedQuarterTurn ^ i.val) costaSaddleParameter) = _
    rw [costaPuncturedQuarterTurn_pow_saddle, costaPuncturedConj_saddle]

lemma costaArticleSourceAction_saddle (e : costaArticleSymmetryGroup) :
    costaArticleSourceAction e costaSaddleParameter = costaSaddleParameter :=
  costaPuncturedDihedralMap_saddle (costaArticleDihedralEquiv.symm e)

lemma costaSaddleParameter_position : costaEuclideanTorusMap costaSaddleParameter = 0 :=
  (costaEuclideanTorusMap_lift omega_mem_costaRegularParameters).trans costaEuclideanCover_omega

lemma costaSaddleParameter_normal : costaUnitNormal costaSaddleParameter = WithLp.toLp 2 ![0, 0, 1] :=
  costaTorusGaussNormal_saddle

lemma costaTorusQuarterTurnIsometry_pow_coe (n : ℕ) (z : ℂ) :
    (costaTorusQuarterTurnIsometry ^ n) (z : CostaParameterTorus) = ((I ^ n * z : ℂ) : CostaParameterTorus) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    change (costaTorusQuarterTurnIsometry ^ n) (costaTorusQuarterTurn (z : CostaParameterTorus)) = _
    rw [costaTorusQuarterTurn_coe, ih]
    congr 1
    rw [pow_succ]
    ring

def costaFullTorusDihedralMap : DihedralGroup 4 → (CostaParameterTorus ≃ᵢ CostaParameterTorus)
  | .r i => costaTorusQuarterTurnIsometry ^ i.val
  | .sr i => costaTorusConjIsometry * costaTorusQuarterTurnIsometry ^ i.val

lemma costaFullTorusDihedralMap_coe (g : DihedralGroup 4) (z : ℂ) :
    costaFullTorusDihedralMap g (z : CostaParameterTorus) =
      ((costaPlaneDihedralMap g z : ℂ) : CostaParameterTorus) := by
  cases g with
  | r i => exact costaTorusQuarterTurnIsometry_pow_coe i.val z
  | sr i =>
    change costaTorusConj ((costaTorusQuarterTurnIsometry ^ i.val) (z : CostaParameterTorus)) = _
    rw [costaTorusQuarterTurnIsometry_pow_coe, costaTorusConj_coe]
    rfl

lemma costaFullTorusDihedralMap_mul (g h : DihedralGroup 4) :
    costaFullTorusDihedralMap (g * h) = costaFullTorusDihedralMap g * costaFullTorusDihedralMap h := by
  apply IsometryEquiv.ext
  intro q
  induction q using Quotient.inductionOn with
  | _ z =>
    change costaFullTorusDihedralMap (g * h) (z : CostaParameterTorus) =
      costaFullTorusDihedralMap g (costaFullTorusDihedralMap h (z : CostaParameterTorus))
    rw [costaFullTorusDihedralMap_coe, costaFullTorusDihedralMap_coe,
      costaFullTorusDihedralMap_coe, costaPlaneDihedralMap_mul]

def costaFullTorusDihedralHom : DihedralGroup 4 →* (CostaParameterTorus ≃ᵢ CostaParameterTorus) where
  toFun := costaFullTorusDihedralMap
  map_one' := rfl
  map_mul' := costaFullTorusDihedralMap_mul

def costaArticleFullTorusAction : costaArticleSymmetryGroup →* (CostaParameterTorus ≃ᵢ CostaParameterTorus) :=
  costaFullTorusDihedralHom.comp costaArticleDihedralEquiv.symm.toMonoidHom

lemma costaFullTorusDihedralMap_restrict (g : DihedralGroup 4) (q : costaRegularTorusOpen) :
    costaFullTorusDihedralMap g (q : CostaParameterTorus) =
      ((costaPuncturedDihedralMap g q : costaRegularTorusOpen) : CostaParameterTorus) := by
  let z := Quotient.out (q : CostaParameterTorus)
  have hq : (q : CostaParameterTorus) = (z : CostaParameterTorus) := (Quotient.out_eq _).symm
  rw [hq, costaFullTorusDihedralMap_coe]
  exact (costaPuncturedDihedralMap_lift g q z hq).symm

lemma costaArticleFullTorusAction_restrict (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaArticleFullTorusAction e (q : CostaParameterTorus) =
      ((costaArticleSourceAction e q : costaRegularTorusOpen) : CostaParameterTorus) :=
  costaFullTorusDihedralMap_restrict (costaArticleDihedralEquiv.symm e) q

lemma costaArticleFullTorusAction_position (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaAmbientCoordinates (costaTorusParametrization (costaArticleFullTorusAction e (q : CostaParameterTorus))) =
      e.val (costaEuclideanTorusMap q) := by
  rw [costaArticleFullTorusAction_restrict]
  exact costaArticleSourceAction_position e q

lemma costaArticleFullTorusAction_normal (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaTorusGaussNormal (costaArticleFullTorusAction e (q : CostaParameterTorus)) =
      costaArticleCharacter e • e.val (costaUnitNormal q) := by
  rw [costaArticleFullTorusAction_restrict]
  exact costaArticleSourceAction_normal e q

lemma costaArticleFullTorusAction_saddle (e : costaArticleSymmetryGroup) :
    costaArticleFullTorusAction e (omega : CostaParameterTorus) = (omega : CostaParameterTorus) := by
  have h := costaArticleFullTorusAction_restrict e costaSaddleParameter
  rw [costaArticleSourceAction_saddle] at h
  exact h

lemma costaArticleFullTorusAction_regular (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
    costaArticleFullTorusAction e q ∈ costaRegularTorusDomain ↔ q ∈ costaRegularTorusDomain := by
  have hf (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) (hq : q ∈ costaRegularTorusDomain) :
      costaArticleFullTorusAction e q ∈ costaRegularTorusDomain := by
    have h := costaArticleFullTorusAction_restrict e (⟨q, hq⟩ : costaRegularTorusOpen)
    rw [h]
    exact (costaArticleSourceAction e (⟨q, hq⟩ : costaRegularTorusOpen)).property
  constructor
  · intro h
    have h' := hf e⁻¹ (costaArticleFullTorusAction e q) h
    simpa only [map_inv, IsometryEquiv.inv_apply_self] using h'
  · exact hf e q

end SteklovLean.Costa
