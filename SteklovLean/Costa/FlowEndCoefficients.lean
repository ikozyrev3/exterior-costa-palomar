module

public import SteklovLean.Costa.FlowEndHessian
public import SteklovLean.Costa.FlowEndQuotient

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

/-- The spatial coefficient extends Lipschitz continuously by zero. -/
def CostaEndCoefficient (f : ℂ → ℝ) : Prop :=
  ∃ g : ℂ → ℝ, g 0 = 0 ∧ g =ᶠ[𝓝[≠] 0] f ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 (0 : ℂ), ∀ x ∈ U, ∀ y ∈ U,
      |g x - g y| ≤ K * ‖x - y‖

theorem costaEndCoefficient_pair {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ))
    {N : ℂ → CostaAmbient} (hn : ContDiffAt ℝ ∞ N 0)
    (h₀ : N 0 0 = 0) (h₁ : N 0 1 = 0) (u v x y : ℂ) (s t : ℝ) :
    CostaEndCoefficient fun w =>
      let r := costaInverseCoverMetric (a+w)
      let D := fderiv ℝ costaEuclideanCover (a+w)
      costaMetricIncrement r (r • D x) (r • D y)
        (s • costaVerticalUnitDirection) (t • costaVerticalUnitDirection) *
        ⟪N w,fderiv ℝ (fderiv ℝ costaEuclideanCover) (a+w) u v⟫ := by
  obtain ⟨B,hb,hb₀,eb⟩ := costaEndHessian_pair_factor ha hn h₀ h₁ u v
  obtain ⟨H,hh,eh⟩ := costaEndMetric_factor ha x y s t
  have hc : CostaLipZero (fun z => conj z) :=
    CostaLipZero.smooth conjCLE.contDiff.contDiffAt (map_zero _)
  obtain ⟨hf,K,hk,U,hU,hK⟩ := hc.cubic_real hc hh (CostaLipZero.smooth (hb.of_le (by simp)) hb₀)
  refine ⟨fun z => (((conj z * conj z * H z).re : ℂ) * (B z / z ^ 3)).re,
    congrArg Complex.re hf,?_,K,hk,U,hU,?_⟩
  · filter_upwards [eb,eh] with w hw hm
    dsimp only at hm ⊢
    rw [hm,hw,re_ofReal_mul]
  intro w hw z hz
  rw [← sub_re]
  exact (abs_re_le_norm _).trans (hK w hw z hz)

def costaEndFrame (z : ℂ) (i : Fin 4) : CostaAmbient :=
  let r := costaInverseCoverMetric z
  let D := fderiv ℝ costaEuclideanCover z
  ![costaGaussNormal z,r • D 1,r • D I,r • costaVerticalUnitDirection] i

theorem costaEndFrame_germ {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) (i : Fin 4) :
    ∃ N : ℂ → CostaAmbient, ContDiffAt ℝ ∞ N 0 ∧ N 0 0 = 0 ∧ N 0 1 = 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), N w = costaEndFrame (a+w) i := by
  fin_cases i
  · exact costaEndNormal_germ ha
  · obtain ⟨N,h,hz,he⟩ := costaEndTangent_extension ha 1
    exact ⟨N,h,by rw [hz]; rfl,by rw [hz]; rfl,he⟩
  · obtain ⟨N,h,hz,he⟩ := costaEndTangent_extension ha I
    exact ⟨N,h,by rw [hz]; rfl,by rw [hz]; rfl,he⟩
  · obtain ⟨m,_,_,hr,er⟩ := costaEndMetric_extension ha
    refine ⟨fun w => (normSq w ^ 2 * m w) • costaVerticalUnitDirection,
      hr.smul (contDiffAt_const (c := costaVerticalUnitDirection)),?_,?_,?_⟩
    · simp
    · simp
    filter_upwards [er] with w hw
    change _ = costaInverseCoverMetric (a+w) • costaVerticalUnitDirection
    rw [hw,normSq_eq_norm_sq,← pow_mul]

def costaEndEntry (z x y : ℂ) (s t : ℝ) : ℝ :=
  let r := costaInverseCoverMetric z
  let D := fderiv ℝ costaEuclideanCover z
  costaMetricIncrement r (r • D x) (r • D y)
    (s • costaVerticalUnitDirection) (t • costaVerticalUnitDirection)

def costaEndBasisProduct (z u v x y : ℂ) (i : Fin 4) (j : Fin 3) : ℝ :=
  ![costaEndEntry z x y 1 0,costaEndEntry z x y 0 1,costaEndEntry z x y 1 1] j *
    ⟪costaEndFrame z i,fderiv ℝ (fderiv ℝ costaEuclideanCover) z u v⟫

theorem costaEndBasisProduct_coefficient {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ))
    (u v x y : ℂ) (i : Fin 4) (j : Fin 3) :
    CostaEndCoefficient (fun w => costaEndBasisProduct (a+w) u v x y i j) := by
  obtain ⟨N,hn,h₀,h₁,he⟩ := costaEndFrame_germ ha i
  have h (s t : ℝ) : CostaEndCoefficient (fun w => costaEndEntry (a+w) x y s t *
      ⟪costaEndFrame (a+w) i,fderiv ℝ (fderiv ℝ costaEuclideanCover) (a+w) u v⟫) := by
    obtain ⟨g,hg,eg,hl⟩ := costaEndCoefficient_pair ha hn h₀ h₁ u v x y s t
    refine ⟨g,hg,eg.trans ?_,hl⟩
    filter_upwards [he] with w hw
    rw [hw]
    rfl
  fin_cases j
  · exact h 1 0
  · exact h 0 1
  · exact h 1 1

def costaEndWeights (z : ℂ) (p q : ℝ) : Fin 4 → ℝ :=
  let A := 1 + costaEndEntry z 1 1 p p
  let B := costaEndEntry z 1 I p q
  let C := 1 + costaEndEntry z I I q q
  let n := costaGaussNormal z
  let P := p • costaVerticalUnitDirection
  let Q := q • costaVerticalUnitDirection
  let S := B * ⟪Q,n⟫ - C * ⟪P,n⟫
  let T := B * ⟪P,n⟫ - A * ⟪Q,n⟫
  ![A*C-B^2,S,T,p*S+q*T]

def costaEndEntryWeights (s t : ℝ) : Fin 3 → ℝ := ![s-s*t,t-s*t,s*t]

lemma costaEndEntry_expand (z x y : ℂ) (s t : ℝ) :
    costaEndEntry z x y s t =
      ∑ j : Fin 3, costaEndEntryWeights s t j *
        ![costaEndEntry z x y 1 0,costaEndEntry z x y 0 1,costaEndEntry z x y 1 1] j := by
  simp [Fin.sum_univ_three,costaEndEntryWeights,costaEndEntry,costaMetricIncrement,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma costaEndFrame_expand (z : ℂ) (p q : ℝ) :
    let r := costaInverseCoverMetric z
    let D := fderiv ℝ costaEuclideanCover z
    costaEndGramVector r (costaGaussNormal z) (r • D 1) (r • D I)
      (p • costaVerticalUnitDirection) (q • costaVerticalUnitDirection) =
      ∑ i : Fin 4, costaEndWeights z p q i • costaEndFrame z i := by
  have h {E : Type} (a b c d : E) : ![a,b,c,d] (3 : Fin 4) = d := rfl
  have k {E : Type} (a b c d : E) : ![a,b,c,d] (2 : Fin 4) = c := rfl
  simp only [Fin.sum_univ_four,costaEndWeights,costaEndFrame,costaEndGramVector,
    costaReducedNormal,costaEndEntry,h,k,Matrix.cons_val_zero,Matrix.cons_val_one]
  module

def costaEndSingularTerm (z u v x y : ℂ) (p q s t : ℝ) : ℝ :=
  let r := costaInverseCoverMetric z
  let D := fderiv ℝ costaEuclideanCover z
  let N := costaEndGramVector r (costaGaussNormal z) (r • D 1) (r • D I)
    (p • costaVerticalUnitDirection) (q • costaVerticalUnitDirection)
  costaEndEntry z x y s t * ⟪N,fderiv ℝ (fderiv ℝ costaEuclideanCover) z u v⟫

theorem costaEndSingularTerm_expand (z u v x y : ℂ) (p q s t : ℝ) :
    costaEndSingularTerm z u v x y p q s t =
      ∑ i : Fin 4, ∑ j : Fin 3, costaEndWeights z p q i * costaEndEntryWeights s t j *
        costaEndBasisProduct z u v x y i j := by
  unfold costaEndSingularTerm
  dsimp only
  have h := costaEndFrame_expand z p q
  dsimp only at h
  rw [h, costaEndEntry_expand z x y s t, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left]
  unfold costaEndBasisProduct
  ring

theorem costaEndSingularTerm_coefficients {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ))
    (u v x y : ℂ) :
    ∃ F : ℂ → Fin 4 → Fin 3 → ℝ, F 0 = 0 ∧
      ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      (∀ w z : ℂ, ‖w‖ < R → ‖z‖ < R → ‖F w - F z‖ ≤ K * ‖w-z‖) ∧
      ∀ w : ℂ, w ≠ 0 → ‖w‖ < R → ∀ p q s t : ℝ,
        costaEndSingularTerm (a+w) u v x y p q s t =
          ∑ i : Fin 4, ∑ j : Fin 3, costaEndWeights (a+w) p q i *
            costaEndEntryWeights s t j * F w i j := by
  have hc := costaEndBasisProduct_coefficient ha u v x y
  unfold CostaEndCoefficient at hc
  choose g h₀ he hl using hc
  choose L hL U hU hb using hl
  let K := ∑ i, ∑ j, L i j
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hL i j
  have hle (i j) : L i j ≤ K := by
    exact (Finset.single_le_sum (f := L i) (fun k _ => hL i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, L k l)
        (fun k _ => Finset.sum_nonneg (fun l _ => hL k l)) (Finset.mem_univ i))
  have h : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i j, w ∈ U i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hU i j
  have e : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ i j,
      g i j w = costaEndBasisProduct (a+w) u v x y i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => he i j
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨d,hd,esub⟩ := Metric.mem_nhdsWithin_iff.mp e
  refine ⟨fun w i j => g i j w,funext fun i => funext (h₀ i),min r d,K,lt_min hr hd,hk,?_,?_⟩
  · intro w z hw hz
    have hn : 0 ≤ K * ‖w-z‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hn).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hb i j w (hsub (by simpa using (lt_min_iff.mp hw).1) i j)
      z (hsub (by simpa using (lt_min_iff.mp hz).1) i j)).trans
        (mul_le_mul_of_nonneg_right (hle i j) (norm_nonneg _))
  intro w hw hrw p q s t
  have hw' := esub (show w ∈ Metric.ball (0 : ℂ) d ∩ ({0} : Set ℂ)ᶜ from
    ⟨by simpa using (lt_min_iff.mp hrw).2,hw⟩)
  rw [costaEndSingularTerm_expand]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp only; rw [hw' i j]

end SteklovLean.Costa
