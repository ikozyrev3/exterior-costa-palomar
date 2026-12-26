module

public import SteklovLean.Costa.FlowEndCoefficients

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ContDiff RealInnerProductSpace

abbrev CostaEndMatrix := Fin 4 → Fin 3 → ℝ
abbrev CostaEndParameters := (ℝ × ℝ × ℝ × ℝ) × CostaEndMatrix × CostaEndMatrix × CostaEndMatrix × CostaEndMatrix
abbrev CostaVerticalJet := ℝ × ℝ × ℝ × ℝ × ℝ

def costaEndContract (F : CostaEndMatrix) (W : Fin 4 → ℝ) (s t : ℝ) : ℝ :=
  ∑ i, ∑ j, W i * costaEndEntryWeights s t j * F i j

def costaEndPolynomial (d : CostaEndParameters) (j : CostaVerticalJet) : ℝ :=
  let (r,n,v,w) := d.1
  let (p,q,h,k,l) := j
  let A := 1 + (v*p + p*v + r*(p*p))
  let B := v*q + p*w + r*(p*q)
  let C := 1 + (w*q + q*w + r*(q*q))
  let S := B * (q*n) - C * (p*n)
  let T := B * (p*n) - A * (q*n)
  let W := ![A*C-B^2,S,T,p*S+q*T]
  let Z := (A*C-B^2)*n + S*(v+r*p) + T*(w+r*q)
  costaEndContract d.2.1 W q q - costaEndContract d.2.2.1 W p p -
    (costaEndContract d.2.2.2.1 W p q + costaEndContract d.2.2.2.2 W p q) +
    Z * (C*h - B*k + A*l)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contract_smooth {F : E → CostaEndMatrix} {W : E → Fin 4 → ℝ} {s t : E → ℝ}
    (hf : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ W)
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun x => costaEndContract (F x) (W x) (s x) (t x)) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have hj : ContDiff ℝ ∞ (fun x => costaEndEntryWeights (s x) (t x) j) := by
    fin_cases j <;> simp [costaEndEntryWeights] <;> fun_prop
  exact ((contDiff_pi.mp hw i).mul hj).mul (contDiff_pi.mp (contDiff_pi.mp hf i) j)

set_option maxHeartbeats 800000 in
theorem costaEndPolynomial_smooth :
    ContDiff ℝ ∞ (fun x : CostaEndParameters × CostaVerticalJet => costaEndPolynomial x.1 x.2) := by
  unfold costaEndPolynomial
  dsimp only
  apply ContDiff.add
  · apply ContDiff.sub
    all_goals first | apply ContDiff.sub | apply ContDiff.add
    all_goals apply contract_smooth
    all_goals first | (apply contDiff_pi.mpr; intro i; fin_cases i <;> simp <;> fun_prop) | fun_prop
  · fun_prop

def costaEndScalarData (z : ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (costaInverseCoverMetric z,costaGaussNormal z 2,costaEndFrame z 1 2,costaEndFrame z 2 2)

lemma costaEndEntry_vertical (z x y : ℂ) (s t : ℝ) :
    let r := costaInverseCoverMetric z
    let D := fderiv ℝ costaEuclideanCover z
    costaEndEntry z x y s t = (r • D x) 2 * t + s * (r • D y) 2 + r * (s*t) := by
  have h : costaVerticalUnitDirection 2 = 1 := rfl
  unfold costaEndEntry costaMetricIncrement
  dsimp only
  rw [real_inner_smul_right,real_inner_smul_left _ _ s,costaVerticalUnitDirection_inner,
    real_inner_comm _ costaVerticalUnitDirection,costaVerticalUnitDirection_inner,
    real_inner_smul_left,real_inner_smul_right,costaVerticalUnitDirection_inner,h]
  ring

def costaEndVerticalTrace (z : ℂ) (j : CostaVerticalJet) : ℝ :=
  let (p,q,h,k,l) := j
  let A := 1 + costaEndEntry z 1 1 p p
  let B := costaEndEntry z 1 I p q
  let C := 1 + costaEndEntry z I I q q
  let N := costaEndGramVector (costaInverseCoverMetric z) (costaGaussNormal z)
    (costaEndFrame z 1) (costaEndFrame z 2)
    (p • costaVerticalUnitDirection) (q • costaVerticalUnitDirection)
  costaEndSingularTerm z 1 1 I I p q q q - costaEndSingularTerm z 1 1 1 1 p q p p -
    (costaEndSingularTerm z 1 I 1 I p q p q + costaEndSingularTerm z I 1 1 I p q p q) +
    N 2 * (C*h - B*k + A*l)

theorem costaReducedScalar_vertical (z : ℂ) (P : ℂ →L[ℝ] CostaAmbient)
    (K : ℂ →L[ℝ] ℂ →L[ℝ] CostaAmbient) (p q h k l : ℝ)
    (hp : P 1 = p • costaVerticalUnitDirection) (hq : P I = q • costaVerticalUnitDirection)
    (hh : K 1 1 = h • costaVerticalUnitDirection)
    (hk : K 1 I + K I 1 = k • costaVerticalUnitDirection)
    (hl : K I I = l • costaVerticalUnitDirection) :
    let r := costaInverseCoverMetric z
    let D := fderiv ℝ costaEuclideanCover z
    costaReducedScalar r (costaGaussNormal z) (r • D 1) (r • D I)
      (fderiv ℝ (fderiv ℝ costaEuclideanCover) z) P K =
      costaEndVerticalTrace z (p,q,h,k,l) := by
  let N := costaEndGramVector (costaInverseCoverMetric z) (costaGaussNormal z)
    (costaEndFrame z 1) (costaEndFrame z 2)
    (p • costaVerticalUnitDirection) (q • costaVerticalUnitDirection)
  let H := fderiv ℝ (fderiv ℝ costaEuclideanCover) z
  simp only [costaReducedScalar,hp,hq]
  change ⟪N,costaReducedTrace (costaEndEntry z 1 1 p p) (costaEndEntry z 1 I p q)
    (costaEndEntry z I I q q) H K⟫ = _
  simp only [costaReducedTrace,hh,hk,hl,inner_add_right,inner_sub_right,
    real_inner_smul_right,costaVerticalUnitDirection_inner]
  unfold costaEndVerticalTrace costaEndSingularTerm
  dsimp only
  have h₂ {E : Type} (a b c d : E) : ![a,b,c,d] (2 : Fin 4) = c := rfl
  simp only [N,H,costaEndFrame,Matrix.cons_val_one,Matrix.cons_val_zero,h₂]
  ring

lemma vertical_gram (z : ℂ) (p q : ℝ) :
    let A := 1 + costaEndEntry z 1 1 p p
    let B := costaEndEntry z 1 I p q
    let C := 1 + costaEndEntry z I I q q
    let n := costaGaussNormal z 2
    let r := costaInverseCoverMetric z
    let V := costaEndFrame z 1
    let W := costaEndFrame z 2
    costaEndGramVector r (costaGaussNormal z) V W (p • costaVerticalUnitDirection)
      (q • costaVerticalUnitDirection) 2 =
      (A*C-B^2)*n + (B*(q*n)-C*(p*n))*(V 2+r*p) + (B*(p*n)-A*(q*n))*(W 2+r*q) := by
  intro A B C n r V W
  change costaReducedNormal (costaGaussNormal z) (V + r • p • costaVerticalUnitDirection)
    (W + r • q • costaVerticalUnitDirection) (p • costaVerticalUnitDirection)
    (q • costaVerticalUnitDirection) A B C 2 = _
  have he : costaVerticalUnitDirection 2 = 1 := rfl
  simp only [costaReducedNormal,real_inner_smul_left,real_inner_comm _ costaVerticalUnitDirection,
    costaVerticalUnitDirection_inner,PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,
    smul_eq_mul,he,n]
  ring

theorem costaEndPolynomial_eq (z : ℂ) (F G J L : CostaEndMatrix)
    (p q h k l : ℝ)
    (hf : costaEndSingularTerm z 1 1 I I p q q q = costaEndContract F (costaEndWeights z p q) q q)
    (hg : costaEndSingularTerm z 1 1 1 1 p q p p = costaEndContract G (costaEndWeights z p q) p p)
    (hj : costaEndSingularTerm z 1 I 1 I p q p q = costaEndContract J (costaEndWeights z p q) p q)
    (hl : costaEndSingularTerm z I 1 1 I p q p q = costaEndContract L (costaEndWeights z p q) p q) :
    costaEndVerticalTrace z (p,q,h,k,l) =
      costaEndPolynomial (costaEndScalarData z,F,G,J,L) (p,q,h,k,l) := by
  simp only [costaEndVerticalTrace,hf,hg,hj,hl,vertical_gram,costaEndWeights,
    real_inner_smul_left,real_inner_comm _ costaVerticalUnitDirection,
    costaVerticalUnitDirection_inner,costaEndEntry_vertical]
  rfl

def CostaLipGerm {V : Type} [NormedAddCommGroup V] (f : ℂ → V) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 (0 : ℂ), ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ K * ‖x-y‖

lemma CostaLipGerm.prod {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f : ℂ → V} {g : ℂ → W} (hf : CostaLipGerm f) (hg : CostaLipGerm g) :
    CostaLipGerm (fun z => (f z,g z)) := by
  obtain ⟨K,hk,U,hu,hf⟩ := hf
  obtain ⟨L,hl,V,hv,hg⟩ := hg
  refine ⟨max K L,le_max_of_le_left hk,U ∩ V,inter_mem hu hv,?_⟩
  intro x hx y hy
  rw [Prod.norm_def]
  exact max_le ((hf x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((hg x hx.2 y hy.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

lemma matrix_germ {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) (u v x y : ℂ) :
    ∃ F : ℂ → CostaEndMatrix, CostaLipGerm F ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ p q s t : ℝ,
        costaEndSingularTerm (a+w) u v x y p q s t =
          costaEndContract (F w) (costaEndWeights (a+w) p q) s t := by
  obtain ⟨F,_,R,K,hr,hk,hl,he⟩ := costaEndSingularTerm_coefficients ha u v x y
  have h : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < R :=
    continuousAt_id.norm.eventually (gt_mem_nhds (by simpa using hr))
  refine ⟨F,⟨K,hk,_,h,fun w hw z hz => hl w z hw hz⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with w hw hR
  exact he w hw hR

theorem costaEndPolynomial_germ {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ d : ℂ → CostaEndParameters, CostaLipGerm d ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ j : CostaVerticalJet,
        costaEndVerticalTrace (a+w) j = costaEndPolynomial (d w) j := by
  obtain ⟨F,hf,ef⟩ := matrix_germ ha 1 1 I I
  obtain ⟨G,hg,eg⟩ := matrix_germ ha 1 1 1 1
  obtain ⟨J,hj,ej⟩ := matrix_germ ha 1 I 1 I
  obtain ⟨L,hl,el⟩ := matrix_germ ha I 1 1 I
  obtain ⟨n,hn,_,_,en⟩ := costaEndNormal_germ ha
  obtain ⟨v,hv,_,_,ev⟩ := costaEndFrame_germ ha 1
  obtain ⟨b,hb,_,_,eb⟩ := costaEndFrame_germ ha 2
  obtain ⟨m,_,_,hr,er⟩ := costaEndMetric_extension ha
  let D := fun w => (normSq w ^ 2 * m w,n w 2,v w 2,b w 2)
  let P : CostaAmbient →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  have hd : ContDiffAt ℝ 1 D 0 := by
    apply ContDiffAt.of_le (n := ∞) _ (by simp)
    exact hr.prodMk ((P.contDiff.contDiffAt.comp 0 hn).prodMk
      ((P.contDiff.contDiffAt.comp 0 hv).prodMk (P.contDiff.contDiffAt.comp 0 hb)))
  obtain ⟨K,U,hu,hk⟩ := hd.exists_lipschitzOnWith
  have hD : CostaLipGerm D := by
    refine ⟨K,K.coe_nonneg,U,hu,fun x hx y hy => ?_⟩
    simpa only [dist_eq_norm] using hk.dist_le_mul x hx y hy
  refine ⟨_,hD.prod (hf.prod (hg.prod (hj.prod hl))),?_⟩
  filter_upwards [en,ev,eb,er,ef,eg,ej,el] with w n' v' b' r' f' g' j' l'
  have he : D w = costaEndScalarData (a+w) := by
    simp only [D,costaEndScalarData,n',v',b',r',normSq_eq_norm_sq,← pow_mul]
  rintro ⟨p,q,h,k,l⟩
  rw [he]
  exact costaEndPolynomial_eq _ _ _ _ _ _ _ _ _ _ (f' _ _ _ _) (g' _ _ _ _) (j' _ _ _ _) (l' _ _ _ _)

end SteklovLean.Costa
