module

public import SteklovLean.Costa.EndExteriorConnected
public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Topology CostaChallenge Manifold
open scoped ContDiff Manifold

theorem costaGraphPoint_norm_sq (f : Plane → ℝ) (x : Plane) :
    ‖graphPoint f x‖ ^ 2 = ‖x‖ ^ 2 + (f x)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, graphPoint,
    add_assoc]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold SurfaceModel ∞ M] {X : SurfaceImmersion M} (E : ArticleRegularGraphEnd X)

theorem costaGraphEnd_norm_tendsto :
    Tendsto (fun x => ‖X.toFun (E.chart x).val‖)
      (comap (fun x : PositiveExteriorBase E.R => ‖x.val‖) atTop) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (b + ‖E.frame 0‖))] with x hx
  change b + ‖E.frame 0‖ ≤ ‖x.val‖ at hx
  have hl : ‖x.val‖ ≤ ‖graphPoint E.f x.val‖ := by
    nlinarith [costaGraphPoint_norm_sq E.f x.val, norm_nonneg (graphPoint E.f x.val),
      sq_nonneg (E.f x.val)]
  have hu := dist_triangle (E.frame (X.toFun (E.chart x).val)) (E.frame 0) 0
  rw [E.frame.isometry.dist_eq,dist_zero_right,dist_zero_right,dist_zero_right,E.immersion_chart] at hu
  linarith

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K] [T2Space K]
  (A : MarkedCompactificationData K 3 1) (F : M ≃ₜ A.PuncturedCarrier)

theorem costaGraphEnd_cluster_puncture (hc : Continuous X.toFun) {q : K}
    (hq : MapClusterPt q (comap (fun x : PositiveExteriorBase E.R => ‖x.val‖) atTop)
      (fun x => (F (E.chart x).val).val)) : q ∈ range A.puncture := by
  by_contra hn
  let p : A.PuncturedCarrier := ⟨q,fun i h => hn ⟨i,h.symm⟩⟩
  let b := ‖X.toFun (F.symm p)‖ + 1
  have hb : {y : A.PuncturedCarrier | ‖X.toFun (F.symm y)‖ < b} ∈ 𝓝 p :=
    (isOpen_lt (hc.comp F.symm.continuous).norm continuous_const).mem_nhds
      (show ‖X.toFun (F.symm p)‖ < b by dsimp [b]; linarith)
  obtain ⟨U,hU,hs⟩ := (mem_nhds_subtype _ _ _).mp hb
  obtain ⟨x,hx,hx'⟩ := ((mapClusterPt_iff_frequently.mp hq U hU).and_eventually
    ((costaGraphEnd_norm_tendsto E).eventually (eventually_ge_atTop b))).exists
  have hlt : ‖X.toFun (F.symm (F (E.chart x).val))‖ < b := hs hx
  rw [F.symm_apply_apply] at hlt
  exact hlt.not_ge hx'

omit [ConnectedSpace K] in
/-- A connected planar end with finitely many possible accumulation points
in a compact Hausdorff space converges to one of them. -/
theorem costaExterior_finite_cluster_limit {R : ℝ} (hR : 0 < R)
    {g : PositiveExteriorBase R → K} (hg : Continuous g)
    {S : Set K} (hs : S.Finite)
    (hc : ∀ q, MapClusterPt q (comap (fun x : PositiveExteriorBase R => ‖x.val‖) atTop) g → q ∈ S) :
    ∃ q ∈ S, Tendsto g (comap (fun x : PositiveExteriorBase R => ‖x.val‖) atTop) (𝓝 q) := by
  let L := comap (fun x : PositiveExteriorBase R => ‖x.val‖) atTop
  have hr : 1 < Module.rank ℝ Plane :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])
  have : L.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨b,hb⟩ := mem_atTop_sets.mp ht
    obtain ⟨x,hx⟩ := (costaNormExterior_isPathConnected hr (max R b)
      (hR.le.trans (le_max_left _ _))).nonempty
    exact ⟨⟨x,(le_max_left _ _).trans_lt hx⟩,hb _ ((le_max_right _ _).trans hx.le)⟩
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_mapClusterPt (u := g) (f := L) (by simp)
  have hall : Tendsto g L (𝓝ˢ S) :=
    isCompact_univ.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall (fun _ => mem_univ _))
      (fun p _ => hc p)
  refine ⟨q,hc q hq,?_⟩
  intro W hW
  obtain ⟨W',hw,hwo,hqw⟩ := mem_nhds_iff.mp hW
  obtain ⟨U,V,hu,hv,hqu,hvS,hd⟩ := SeparatedNhds.of_finite (finite_singleton q)
    (hs.sdiff (t := {q})) (by simp)
  have hqU : q ∈ U ∩ W' := ⟨hqu rfl,hqw⟩
  have hcover : S ⊆ U ∩ W' ∪ V := by
    intro y hy
    by_cases h : y = q
    · exact Or.inl (h.symm ▸ hqU)
    · exact Or.inr (hvS ⟨hy,h⟩)
  have hev : ∀ᶠ x in L, g x ∈ U ∩ W' ∪ V :=
    hall (((hu.inter hwo).union hv).mem_nhdsSet.mpr hcover)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_comap.mp hev)
  let a := max R b
  let j : PositiveExteriorBase a → PositiveExteriorBase R :=
    fun x => ⟨x.val,(le_max_left _ _).trans_lt x.property⟩
  have : ConnectedSpace (PositiveExteriorBase a) := isConnected_iff_connectedSpace.mp
    (costaNormExterior_isPathConnected hr a (hR.le.trans (le_max_left _ _))).isConnected
  have hpre := isPreconnected_range (hg.comp (show Continuous j from continuous_subtype_val.subtype_mk _))
  have hsub : range (g ∘ j) ⊆ U ∩ W' ∪ V := by
    rintro _ ⟨x,rfl⟩
    exact hb ‖x.val‖ ((le_max_right _ _).trans x.property.le) (j x) rfl
  have htail : ∀ᶠ x in L, a < ‖x.val‖ := tendsto_comap.eventually (eventually_gt_atTop a)
  obtain ⟨x,hx,ha⟩ := ((mapClusterPt_iff_frequently.mp hq _
    ((hu.inter hwo).mem_nhds hqU)).and_eventually htail).exists
  have hin := hpre.subset_left_of_subset_union (hu.inter hwo) hv
    (hd.mono_left inter_subset_left) hsub ⟨g x,⟨⟨x.val,ha⟩,rfl⟩,hx⟩
  exact htail.mono fun y hy => hw (hin (show g y ∈ range (g ∘ j) from ⟨⟨y.val,hy⟩,rfl⟩)).2

theorem costaGraphEnd_tendsto_puncture (hc : Continuous X.toFun) :
    ∃ i, Tendsto (fun x => (F (E.chart x).val).val)
      (comap (fun x : PositiveExteriorBase E.R => ‖x.val‖) atTop) (𝓝 (A.puncture i)) := by
  have hg := continuous_subtype_val.comp (F.continuous.comp (continuous_subtype_val.comp E.chart.continuous))
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := costaExterior_finite_cluster_limit E.hR hg (finite_range A.puncture)
    (fun _ => costaGraphEnd_cluster_puncture E A F hc)
  exact ⟨i,hi⟩

theorem costaGraphEnd_bounded_shell (b : ℝ) :
    ∃ C : ℝ, ∀ x : PositiveExteriorBase E.R, ‖x.val‖ ≤ b → ‖X.toFun (E.chart x).val‖ ≤ C := by
  let f := fun r : ℝ => E.growth * Real.log r + E.verticalConstant
  have hf : ContinuousOn f (Icc E.R b) :=
    (continuousOn_const.mul (Real.continuousOn_log.mono
      (fun r hr => (E.hR.trans_le hr.1).ne'))).add continuousOn_const
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨b + (E.remainderConstant / E.R + B) + ‖E.frame 0‖,?_⟩
  intro x hx
  have h := hB ‖x.val‖ ⟨x.property.le,hx⟩
  rw [Real.norm_eq_abs] at h
  have ht := (E.value_asymptotic x.val x.property.le).trans
    (div_le_div_of_nonneg_left E.remainderConstant_nonneg E.hR x.property.le)
  have hheight : |E.f x.val| ≤ E.remainderConstant / E.R + B :=
    (abs_sub_abs_le_abs_sub _ _).trans ht |> fun h' =>
      (sub_le_iff_le_add.mp h').trans (add_le_add le_rfl h)
  have hu := dist_triangle (E.frame (X.toFun (E.chart x).val)) 0 (E.frame 0)
  rw [E.frame.isometry.dist_eq,dist_zero_right,dist_zero_right,dist_comm,dist_zero_right,
    E.immersion_chart] at hu
  apply hu.trans
  have ht' : ‖graphPoint E.f x.val‖ ≤ ‖x.val‖ + |E.f x.val| := by
    nlinarith [costaGraphPoint_norm_sq E.f x.val, sq_abs (E.f x.val),
      mul_nonneg (norm_nonneg x.val) (abs_nonneg (E.f x.val)), norm_nonneg x.val, abs_nonneg (E.f x.val)]
  exact add_le_add (ht'.trans (add_le_add hx hheight)) le_rfl

theorem costaGraphEnd_puncture_of_closure (hX : IsProperlyEmbeddedExteriorFBMS X)
    {i j : Fin 3} (hj : A.puncture j ∈ closure ((fun p => (F p).val) '' E.endSet))
    (hi : Tendsto (fun x => (F (E.chart x).val).val)
      (comap (fun x : PositiveExteriorBase E.R => ‖x.val‖) atTop) (𝓝 (A.puncture i))) : i = j := by
  by_contra hne
  obtain ⟨U,V,hu,hv,hui,hvj,hd⟩ := t2_separation (A.puncture_injective.ne hne)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_comap.mp (hi.eventually (hu.eventually_mem hui)))
  obtain ⟨C,hC⟩ := costaGraphEnd_bounded_shell E b
  let g := fun p => (F p).val
  have hclosed := ((hX.ambient_isClosedEmbedding.isProperMap.isCompact_preimage
    (isCompact_closedBall (0:Space) C)).image (continuous_subtype_val.comp F.continuous)).isClosed
  have hnot : A.puncture j ∉ g '' (X.toFun ⁻¹' Metric.closedBall 0 C) := by
    rintro ⟨p,_,h⟩
    exact (F p).property j h
  obtain ⟨_,⟨hV,hout⟩,p,hp,rfl⟩ := mem_closure_iff.mp hj _ (hv.inter hclosed.isOpen_compl) ⟨hvj,hnot⟩
  obtain ⟨x,hx⟩ := E.chart.surjective ⟨p,hp⟩
  have he : (E.chart x).val = p := congrArg Subtype.val hx
  by_cases hl : ‖x.val‖ ≤ b
  · have hc := hC x hl
    rw [he] at hc
    exact hout ⟨p,by simpa [Metric.mem_closedBall] using hc,rfl⟩
  · have hm : (F (E.chart x).val).val ∈ U := hb _ (le_of_not_ge hl) x rfl
    rw [he] at hm
    exact Set.disjoint_left.mp hd hm hV

theorem costaThreeEnds_puncture_equiv (D : CostaThreeEndConfiguration X)
    (hX : IsProperlyEmbeddedExteriorFBMS X) (hd : DenseRange (fun p => (F p).val)) :
    ∃ σ : Fin 3 ≃ Fin 3, ∀ i,
      Tendsto (fun x => (F ((D.ends i).chart x).val).val)
        (comap (fun x : PositiveExteriorBase (D.ends i).R => ‖x.val‖) atTop)
        (𝓝 (A.puncture (σ i))) := by
  choose σ hσ using fun i => costaGraphEnd_tendsto_puncture (D.ends i) A F
    hX.ambient_isClosedEmbedding.continuous
  suffices hs : Function.Surjective σ from ⟨Equiv.ofBijective σ hs.bijective_of_finite,hσ⟩
  obtain ⟨core,hc,hcover⟩ := D.exhaustive
  let g := fun p => (F p).val
  have hclosed : IsClosed (g '' core) :=
    (hc.image (continuous_subtype_val.comp F.continuous)).isClosed
  have hsub : range g ⊆ g '' core ∪ ⋃ i, g '' (D.ends i).endSet := by
    rintro _ ⟨p,rfl⟩
    by_cases hp : p ∈ core
    · exact Or.inl ⟨p,hp,rfl⟩
    obtain ⟨i,hi⟩ := (hcover p).mp hp
    exact Or.inr (mem_iUnion.mpr ⟨i,p,hi,rfl⟩)
  intro j
  have hj := closure_mono hsub (hd (A.puncture j))
  rw [closure_union,hclosed.closure_eq,closure_iUnion_of_finite] at hj
  rcases hj with ⟨p,_,h⟩ | h
  · exact ((F p).property j h).elim
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact ⟨i,costaGraphEnd_puncture_of_closure (D.ends i) A F hX hi (hσ i)⟩

end SteklovLean.Costa
