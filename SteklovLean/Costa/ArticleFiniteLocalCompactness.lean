module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import SteklovLean.LpMeasureRestriction
public import SteklovLean.TotallyBoundedByRestrictions

@[expose] public section

/-! A finite family of compact local readings yields compactness of the
original family whenever those readings control its metric. -/

noncomputable section

open MeasureTheory Set

namespace SteklovLean.Costa

/-- An isometric reading reflects total boundedness of an image back to the
original family. This is the metric step used with measure-preserving chart
pullbacks, whose local `L²` norms are unchanged. -/
theorem totallyBounded_of_distance_preserving_image
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (family : Set X) (read : X → Y)
    (hdist : ∀ x ∈ family, ∀ y ∈ family,
      dist (read x) (read y) = dist x y)
    (himage : TotallyBounded (read '' family)) :
    TotallyBounded family := by
  have hcontrol : ∀ ε > 0, ∃ i : Unit, ∀ x ∈ family, ∀ y ∈ family,
      dist x y ≤ dist ((fun _ : Unit => read) i x)
        ((fun _ : Unit => read) i y) + ε := by
    intro ε hε
    refine ⟨(), ?_⟩
    intro x hx y hy
    rw [hdist x hx y hy]
    linarith
  have hrestricted : ∀ i : Unit,
      TotallyBounded (((fun _ : Unit => read) i) '' family) := by
    intro i
    simpa using himage
  exact SteklovLean.TotallyBoundedByRestrictions.of_restrictions
    (fun _ : Unit => Y) family (fun _ : Unit => read) hcontrol hrestricted

/-- A family is totally bounded if a finite set of complete local readings
has totally bounded images and jointly controls distances from below. The
constant `K` is the norm of the inverse reading on the family. This is the
metric assembly step for later finite-chart Rellich arguments. -/
theorem totallyBounded_of_finite_local_readings
    {X : Type*} [MetricSpace X]
    {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)] [∀ i, CompleteSpace (Y i)]
    (family : Set X) (read : ∀ i, X → Y i)
    (hcontrol : ∀ ε > 0, ∀ x ∈ family, ∀ y ∈ family,
      dist x y ≤ dist (fun i ↦ read i x) (fun i ↦ read i y) + ε)
    (hlocal : ∀ i, TotallyBounded (read i '' family)) :
    TotallyBounded family := by
  classical
  let R : X → ∀ i, Y i := fun x i ↦ read i x
  let localClosure : ∀ i, Set (Y i) := fun i ↦ closure (read i '' family)
  let productClosure : Set (∀ i, Y i) := Set.pi Set.univ localClosure
  have hlocalCompact : ∀ i, IsCompact (localClosure i) := by
    intro i
    exact (hlocal i).closure.isCompact_of_isClosed isClosed_closure
  have hproductCompact : IsCompact productClosure := by
    simpa [productClosure, localClosure] using
      (isCompact_univ_pi hlocalCompact)
  have hRmem : R '' family ⊆ productClosure := by
    rintro y ⟨x, hx, rfl⟩
    simp only [productClosure, localClosure, Set.mem_pi, Set.mem_univ,
      true_implies]
    intro i
    exact subset_closure ⟨x, hx, rfl⟩
  have hRTB : TotallyBounded (R '' family) :=
    hproductCompact.totallyBounded.subset hRmem
  let singletonRead : Unit → X → ∀ i, Y i := fun _ ↦ R
  have hcontrol' : ∀ ε > 0, ∃ i : Unit, ∀ x ∈ family, ∀ y ∈ family,
      dist x y ≤ dist (singletonRead i x) (singletonRead i y) + ε := by
    intro ε hε
    exact ⟨(), fun x hx y hy ↦ hcontrol ε hε x hx y hy⟩
  have hrestricted : ∀ i : Unit, TotallyBounded (singletonRead i '' family) := by
    intro i
    simpa [singletonRead] using hRTB
  exact SteklovLean.TotallyBoundedByRestrictions.of_restrictions
    (fun _ : Unit ↦ ∀ i, Y i) family singletonRead hcontrol' hrestricted

/-- The global `L²` energy on a set covered by finitely many chart
domains is bounded by the sum of the local `L²` energies. The local measures
are the restrictions of the same source measure to the intersections with the
global carrier, so this lemma does not identify different chart coordinate
carriers or measures. -/
theorem eLpNorm_two_sq_le_sum_restrictions
    {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure α) (S : Set α) (U : ι → Set α) (f : α → E)
    (hcover : S ⊆ ⋃ i, U i) :
    eLpNorm f 2 (μ.restrict S) ^ (2 : ℝ) ≤
      ∑ i, eLpNorm f 2 (μ.restrict (S ∩ U i)) ^ (2 : ℝ) := by
  have hmeasure : μ.restrict S ≤ Measure.sum (fun i ↦ μ.restrict (S ∩ U i)) := by
    calc
      μ.restrict S = μ.restrict (S ∩ ⋃ i, U i) := by
        congr 1
        exact Set.inter_eq_left.mpr hcover |>.symm
      _ = μ.restrict (⋃ i, S ∩ U i) := by
        congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨hxS, i, hxi⟩
          exact ⟨i, hxS, hxi⟩
        · rintro ⟨i, hxS, hxi⟩
          exact ⟨hxS, i, hxi⟩
      _ ≤ Measure.sum (fun i ↦ μ.restrict (S ∩ U i)) :=
        μ.restrict_iUnion_le
  by_cases hm : ∀ i, AEStronglyMeasurable f (μ.restrict (S ∩ U i))
  case neg =>
    push Not at hm
    obtain ⟨i,hi⟩ := hm
    apply le_trans _ (Finset.single_le_sum (f := fun j =>
      eLpNorm f 2 (μ.restrict (S ∩ U j)) ^ (2 : ℝ)) (fun _ _ => bot_le) (Finset.mem_univ i))
    rw [eLpNorm_of_not_aestronglyMeasurable hi, ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
  have hglobal := (aestronglyMeasurable_sum_measure_iff.mpr hm).mono_measure hmeasure
  calc
    eLpNorm f 2 (μ.restrict S) ^ (2 : ℝ) =
        ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ.restrict S :=
      eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hglobal
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)
        ∂Measure.sum (fun i ↦ μ.restrict (S ∩ U i)) :=
      lintegral_mono' hmeasure le_rfl
    _ = ∑ i, eLpNorm f 2 (μ.restrict (S ∩ U i)) ^ (2 : ℝ) := by
      rw [lintegral_sum_measure]
      simp only [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i hi
      symm
      exact eLpNorm_nnreal_pow_eq_lintegral (by norm_num) (hm i)

/-- Under global `L²` integrability, a finite chart cover controls the global
`L²` norm by the sum of the local norms. The integrability premise is stated
on the global restricted measure; every local premise is derived by measure
monotonicity. -/
theorem eLpNorm_two_toReal_le_sum_restrictions
    {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure α) (S : Set α) (U : ι → Set α) (f : α → E)
    (hcover : S ⊆ ⋃ i, U i)
    (hf : MemLp f 2 (μ.restrict S)) :
    (eLpNorm f 2 (μ.restrict S)).toReal ≤
      ∑ i, (eLpNorm f 2 (μ.restrict (S ∩ U i))).toReal := by
  have hlocal : ∀ i, MemLp f 2 (μ.restrict (S ∩ U i)) := by
    intro i
    apply hf.mono_measure
    exact Measure.restrict_mono inter_subset_left le_rfl
  have hpow_ne_top (i : ι) :
      eLpNorm f 2 (μ.restrict (S ∩ U i)) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hlocal i).eLpNorm_ne_top
  have hsum_ne_top :
      (∑ i, eLpNorm f 2 (μ.restrict (S ∩ U i)) ^ (2 : ℝ)) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro i hi
    exact hpow_ne_top i
  have hsq := eLpNorm_two_sq_le_sum_restrictions μ S U f hcover
  have hsqReal :
      (eLpNorm f 2 (μ.restrict S)).toReal ^ 2 ≤
        ∑ i, (eLpNorm f 2 (μ.restrict (S ∩ U i))).toReal ^ 2 := by
    calc
      (eLpNorm f 2 (μ.restrict S)).toReal ^ 2 =
          (eLpNorm f 2 (μ.restrict S) ^ (2 : ℝ)).toReal := by
        calc
          _ = (eLpNorm f 2 (μ.restrict S)).toReal ^ (2 : ℝ) :=
            (Real.rpow_natCast _ _).symm
          _ = _ := ENNReal.toReal_rpow _ _
      _ ≤ (∑ i, eLpNorm f 2 (μ.restrict (S ∩ U i)) ^ (2 : ℝ)).toReal :=
        ENNReal.toReal_mono hsum_ne_top hsq
      _ = ∑ i, (eLpNorm f 2 (μ.restrict (S ∩ U i))).toReal ^ 2 := by
        rw [ENNReal.toReal_sum (s := Finset.univ)]
        · apply Finset.sum_congr rfl
          intro i hi
          calc
            (eLpNorm f 2 (μ.restrict (S ∩ U i)) ^ (2 : ℝ)).toReal =
                (eLpNorm f 2 (μ.restrict (S ∩ U i))).toReal ^ (2 : ℝ) :=
              (ENNReal.toReal_rpow _ _).symm
            _ = _ := Real.rpow_natCast _ _
        · intro i hi
          exact hpow_ne_top i
  have hsumSq :
      (∑ i, (eLpNorm f 2 (μ.restrict (S ∩ U i))).toReal ^ 2) ≤
        (∑ i, (eLpNorm f 2 (μ.restrict (S ∩ U i))).toReal) ^ 2 := by
    apply Finset.sum_sq_le_sq_sum_of_nonneg
    intro i hi
    exact ENNReal.toReal_nonneg
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (Finset.sum_nonneg fun i hi =>
    ENNReal.toReal_nonneg)).1 (hsqReal.trans hsumSq)

/-- The canonical restriction from the global carrier to one chart carrier.
The local measure is the restriction of the same source measure to the chart
intersection. -/
noncomputable def finiteCoverLpRestriction
    {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure α) (S : Set α) (U : ι → Set α) (i : ι) :
    Lp E 2 (μ.restrict S) →L[ℝ] Lp E 2 (μ.restrict (S ∩ U i)) :=
  LpMeasureRestriction.continuous (𝕜 := ℝ) (E := E) (p := 2)
    (Measure.restrict_mono inter_subset_left le_rfl)

/-- Compactness of every restriction to a finite cover implies compactness in
the global `L²` carrier when all readings are restrictions of the same source
measure. The proof scales each local reading by the number of charts: its
finite-product sup distance then controls the sum of the local distances and
hence the global distance. -/
theorem totallyBounded_of_finite_cover_L2_restrictions
    {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure α) (S : Set α) (U : ι → Set α)
    (family : Set (Lp E 2 (μ.restrict S)))
    (hcover : S ⊆ ⋃ i, U i)
    (hlocal : ∀ i, TotallyBounded
      (finiteCoverLpRestriction μ S U i '' family)) :
    TotallyBounded family := by
  let count : ℝ := Fintype.card ι
  have hcount : 0 < count := by
    dsimp [count]
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty ι›)
  let read : ∀ i, Lp E 2 (μ.restrict S) → Lp E 2 (μ.restrict (S ∩ U i)) :=
    fun i f ↦ count • finiteCoverLpRestriction μ S U i f
  have hlocal' : ∀ i, TotallyBounded (read i '' family) := by
    intro i
    have hscale : UniformContinuous
        (fun f : Lp E 2 (μ.restrict (S ∩ U i)) ↦ count • f) :=
      (lipschitzWith_smul count).uniformContinuous
    have himage := (hlocal i).image hscale
    have himage_eq : read i '' family =
        (fun f : Lp E 2 (μ.restrict (S ∩ U i)) ↦ count • f) ''
          (finiteCoverLpRestriction μ S U i '' family) := by
      ext z
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨finiteCoverLpRestriction μ S U i f, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨f, hf, rfl⟩
    rw [himage_eq]
    exact himage
  have hcontrol : ∀ ε > 0, ∀ x ∈ family, ∀ y ∈ family,
      dist x y ≤ dist (fun i ↦ read i x) (fun i ↦ read i y) + ε := by
    intro ε hε x hx y hy
    let f : α → E := fun a ↦ (x : α → E) a - (y : α → E) a
    have hglobal : dist x y = (eLpNorm f 2 (μ.restrict S)).toReal := by
      rw [Lp.dist_def]
      apply congrArg ENNReal.toReal
      exact eLpNorm_congr_ae (ae_eq_rfl)
    have hlocalNorm (i : ι) :
        dist (finiteCoverLpRestriction μ S U i x)
            (finiteCoverLpRestriction μ S U i y) =
          (eLpNorm f 2 (μ.restrict (S ∩ U i))).toReal := by
      rw [Lp.dist_def]
      apply congrArg ENNReal.toReal
      exact eLpNorm_congr_ae
        ((LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) (E := E) (p := 2)
          (Measure.restrict_mono inter_subset_left le_rfl) x).sub
          (LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) (E := E) (p := 2)
            (Measure.restrict_mono inter_subset_left le_rfl) y))
    have hsum : dist x y ≤ ∑ i,
        dist (finiteCoverLpRestriction μ S U i x)
          (finiteCoverLpRestriction μ S U i y) := by
      rw [hglobal]
      simpa only [hlocalNorm] using
        (eLpNorm_two_toReal_le_sum_restrictions μ S U f hcover
          ((memLp_congr_ae (Lp.coeFn_sub x y)).mp (Lp.memLp (x - y))))
    have hscaledDist (i : ι) :
        dist (read i x) (read i y) = count *
          dist (finiteCoverLpRestriction μ S U i x)
            (finiteCoverLpRestriction μ S U i y) := by
      change dist (count • finiteCoverLpRestriction μ S U i x)
          (count • finiteCoverLpRestriction μ S U i y) = _
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hcount.le, dist_eq_norm]
    have hcomponent (i : ι) :
        count * dist (finiteCoverLpRestriction μ S U i x)
            (finiteCoverLpRestriction μ S U i y) ≤
          dist (fun i ↦ read i x) (fun i ↦ read i y) := by
      rw [← hscaledDist i]
      exact dist_le_pi_dist (fun i ↦ read i x) (fun i ↦ read i y) i
    have hlocalBound (i : ι) :
        dist (finiteCoverLpRestriction μ S U i x)
            (finiteCoverLpRestriction μ S U i y) ≤
          dist (fun i ↦ read i x) (fun i ↦ read i y) / count :=
      (le_div_iff₀ hcount).2 (by simpa [mul_comm] using hcomponent i)
    have hsumBound :
        (∑ i, dist (finiteCoverLpRestriction μ S U i x)
          (finiteCoverLpRestriction μ S U i y)) ≤
            count * (dist (fun i ↦ read i x) (fun i ↦ read i y) / count) := by
      simpa [count, nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul Finset.univ
          (fun i ↦ dist (finiteCoverLpRestriction μ S U i x)
            (finiteCoverLpRestriction μ S U i y))
          (dist (fun i ↦ read i x) (fun i ↦ read i y) / count)
          (fun i hi ↦ hlocalBound i))
    calc
      dist x y ≤ ∑ i,
          dist (finiteCoverLpRestriction μ S U i x)
            (finiteCoverLpRestriction μ S U i y) := hsum
      _ ≤ count * (dist (fun i ↦ read i x) (fun i ↦ read i y) / count) := hsumBound
      _ = dist (fun i ↦ read i x) (fun i ↦ read i y) := by
        field_simp [hcount.ne']
      _ ≤ dist (fun i ↦ read i x) (fun i ↦ read i y) + ε :=
      le_add_of_nonneg_right hε.le
  exact totallyBounded_of_finite_local_readings family read hcontrol hlocal'


end SteklovLean.Costa
