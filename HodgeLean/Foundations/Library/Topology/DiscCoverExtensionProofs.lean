module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs
public import HodgeLean.Foundations.Library.Hurwitz.CoveringLiftCriterion
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc
open Set Topology Filter
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs
open scoped unitInterval

namespace HodgeLean.Foundations.Library.Topology.DiscCoverExtensionProofs

open HodgeLean.Foundations.Library.Hurwitz

private theorem covering_prod_id {P E X : Type*}
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : P → P) f) := by
  intro x
  obtain ⟨hI, U, hx, hU, hpre, H, hH⟩ := hf x.2
  let source := Homeomorph.Set.prod (Set.univ : Set P) (f ⁻¹' U)
  let target := Homeomorph.Set.prod (Set.univ : Set P) U
  have heq : (Prod.map (id : P → P) f) ⁻¹' (Set.univ ×ˢ U) =
      Set.univ ×ˢ (f ⁻¹' U) := rfl
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨hI, Set.univ ×ˢ U, ⟨Set.mem_univ _, hx⟩, isOpen_univ.prod hU, ?_, ?_, ?_⟩
  · rw [heq]
    exact isOpen_univ.prod hpre
  · exact (Homeomorph.setCongr heq).trans (source.trans
      (((Homeomorph.refl _).prodCongr H).trans
        ((Homeomorph.prodAssoc _ _ _).symm.trans (target.symm.prodCongr (Homeomorph.refl _)))))
  · intro z
    exact Prod.ext rfl (hH (source (Homeomorph.setCongr heq z)).2)

private theorem mapOfEq_round_trip
    {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
    (p : C(E, X)) (q : C(F, X)) {e : E} {f : F} (h : q f = p e)
    (a : FundamentalGroup E e) (b : FundamentalGroup F f)
    (hab : FundamentalGroup.map p e a = FundamentalGroup.mapOfEq q h b) :
    FundamentalGroup.mapOfEq p h.symm a = FundamentalGroup.map q f b := by
  rw [FundamentalGroup.mapOfEq_apply] at hab ⊢
  have hpath : (FundamentalGroup.map p e a).toPath =
      (Path.Homotopic.Quotient.map b.toPath q).cast h.symm h.symm :=
    congrArg FundamentalGroup.toPath hab
  change FundamentalGroup.fromPath ((FundamentalGroup.map p e a).toPath.cast h h) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.map b.toPath q)
  rw [hpath, Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem model_isCoveringMap
    (P : Type*) [TopologicalSpace P] {k : ℕ} (hk : 0 < k) :
    IsCoveringMap (puncturedProjection P hk) :=
  by
    let U : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 1}
    let power : ℂ → ℂ := fun z ↦ z ^ k
    have hpre : U = power ⁻¹' U := by
      ext z
      change (z ≠ 0 ∧ ‖z‖ < 1) ↔ (z ^ k ≠ 0 ∧ ‖z ^ k‖ < 1)
      rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg z) hk.ne']
      refine and_congr_left' ⟨pow_ne_zero k, ?_⟩
      intro hz he
      apply hz
      rw [he, zero_pow hk.ne']
    have hU : U ⊆ ({(0 : ℂ)} : Set ℂ)ᶜ := fun _ hz ↦ hz.1
    have hpower := ((isCoveringMapOn_npow (𝕜 := ℂ) k
      (Nat.cast_ne_zero.mpr hk.ne')).mono hU).isCoveringMap_restrictPreimage
    let restrict : Punctured → Punctured :=
      U.restrictPreimage power ∘ Homeomorph.setCongr hpre
    have hrestrict : IsCoveringMap restrict := hpower.comp_homeomorph (Homeomorph.setCongr hpre)
    exact covering_prod_id (P := P) hrestrict

example : IsCoveringMap (puncturedProjection ℂ (k := 2) (by decide)) :=
  model_isCoveringMap ℂ (by decide)

private theorem model_isProperMap
    (P : Type*) [TopologicalSpace P] {k : ℕ} (hk : 0 < k) :
    IsProperMap (filledProjection P hk) := by
  have hpower : IsProperMap (fun z : ℂ ↦ z ^ k) := by
    apply isProperMap_iff_tendsto_cocompact.mpr
    refine ⟨continuous_id.pow k, Filter.tendsto_cocompact_cocompact_of_norm ?_⟩
    intro M
    refine ⟨max M 1, fun z hz ↦ ?_⟩
    rw [norm_pow]
    exact ((le_max_left M 1).trans_lt hz).trans_le
      (le_self_pow₀ ((le_max_right M 1).trans hz.le) hk.ne')
  have hdisc : IsProperMap (projection hk) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨(projection hk).continuous, ?_⟩
    intro K hK
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' (projection hk ⁻¹' K) =
        (fun z : ℂ ↦ z ^ k) ⁻¹' ((Subtype.val : Disc → ℂ) '' K) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨projection hk w, hw, rfl⟩
      · rintro ⟨w, hw, heq⟩
        change w.val = z ^ k at heq
        have hz : ‖z‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg z) hk.ne').mp
          (by rw [← norm_pow, ← heq]; exact w.property)
        exact ⟨⟨z, hz⟩, show projection hk ⟨z, hz⟩ ∈ K from
          (Subtype.ext heq.symm : projection hk ⟨z, hz⟩ = w).symm ▸ hw, rfl⟩
    rw [he]
    exact hpower.isCompact_preimage (hK.image continuous_subtype_val)
  exact isProperMap_id.prodMap hdisc

private theorem continuousAt_of_closed_projection
    {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    {f : A → B} {p : B → Y} {x : A} (hp : IsClosedMap p)
    (hc : ContinuousAt (p ∘ f) x)
    (hunique : ∀ y, p y = p (f x) → y = f x) : ContinuousAt f x := by
  apply continuousAt_def.mpr
  intro U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  have hopen : IsOpen (p '' Vᶜ)ᶜ := (hp _ hV.isClosed_compl).isOpen_compl
  have hx : p (f x) ∈ (p '' Vᶜ)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hy ((hunique y he).symm ▸ hxV)
  refine Filter.mem_of_superset
    (continuousAt_def.mp hc _ (hopen.mem_nhds hx)) ?_
  intro z hz
  exact hVU (Classical.byContradiction fun h ↦ hz ⟨f z, h, rfl⟩)

theorem punctured_disc_cover_extension_aux
    {P F : Type*} [TopologicalSpace P] [TopologicalSpace F] [T2Space F]
    {k : ℕ} (hk : 0 < k) (Q : C(F, P × Disc)) (hQ : IsProperMap Q)
    (hzero : ∀ t : P, ∃! x : F, Q x = (t, ⟨0, by norm_num⟩))
    [PathConnectedSpace (NonzeroPreimage Q)] [LocallyPathConnectedSpace (NonzeroPreimage Q)]
    [PathConnectedSpace (P × Punctured)] [LocallyPathConnectedSpace (P × Punctured)]
    (hq : IsCoveringMap (restrictProjection Q))
    (a : P × Punctured) (b : NonzeroPreimage Q)
    (hbase : restrictProjection Q b = puncturedProjection P hk a)
    (hloops : (FundamentalGroup.mapOfEq (restrictProjection Q) hbase).range =
      (FundamentalGroup.map (puncturedProjection P hk) a).range) :
    ∃ e : (P × Disc) ≃ₜ F, e (includePunctured P a) = b.val ∧
      ∀ z, Q (e z) = filledProjection P hk z := by
  classical
  let p := puncturedProjection P hk
  let q := restrictProjection Q
  have hg : (FundamentalGroup.map q b).range ≤
      (FundamentalGroup.mapOfEq p hbase.symm).range := by
    rintro _ ⟨loop, rfl⟩
    obtain ⟨lift, hlift⟩ := hloops.le ⟨loop, rfl⟩
    exact ⟨lift, mapOfEq_round_trip p q hbase lift loop hlift⟩
  obtain ⟨L, hL, hproj, _⟩ := covering_conjugacy_of_range_le p q
    (model_isCoveringMap P hk) hq (Homeomorph.refl _) a b hbase hloops.ge hg
  let centre (t : P) : F := (ExistsUnique.exists (hzero t)).choose
  have hcentre (t : P) : Q (centre t) = (t, ⟨0, by norm_num⟩) :=
    (ExistsUnique.exists (hzero t)).choose_spec
  let fill (z : P × Disc) : F :=
    if h : z.2.val ≠ 0 then (L (z.1, ⟨z.2.val, h, z.2.property⟩)).val else centre z.1
  have hfill (z : P × Disc) : Q (fill z) = filledProjection P hk z := by
    by_cases hz : z.2.val ≠ 0
    · rw [show fill z = (L (z.1, ⟨z.2.val, hz, z.2.property⟩)).val from dite_eq_left hz]
      exact congrArg (includePunctured P) (hproj (z.1, ⟨z.2.val, hz, z.2.property⟩))
    · rw [show fill z = centre z.1 from dite_eq_right hz, hcentre]
      refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      change (0 : ℂ) = z.2.val ^ k
      rw [not_ne_iff.mp hz, zero_pow hk.ne']
  have hc : Continuous fill := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.2.val ≠ 0
    · let U : Set (P × Disc) := {z | z.2.val ≠ 0}
      have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage
        (continuous_subtype_val.comp continuous_snd)
      have hcU : ContinuousOn fill U := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        let puncture (x : U) : P × Punctured :=
          (x.val.1, ⟨x.val.2.val, x.property, x.val.2.property⟩)
        have hpunc : Continuous puncture :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
        exact (continuous_subtype_val.comp (L.continuous.comp hpunc)).congr
          (fun x ↦ by
            change (L (puncture x)).val =
              (if h : x.val.2.val ≠ 0 then
                (L (x.val.1, ⟨x.val.2.val, h, x.val.2.property⟩)).val else centre x.val.1)
            rw [dif_pos (show x.val.2.val ≠ 0 from x.property)] <;> rfl)
      exact hcU.continuousAt (hU.mem_nhds hz)
    · apply continuousAt_of_closed_projection hQ.isClosedMap
      · exact ((filledProjection P hk).continuous.congr (fun z ↦ (hfill z).symm)).continuousAt
      · have hzeroProj : Q (fill z) = (z.1, ⟨0, by norm_num⟩) :=
          (congrArg Q (dite_eq_right hz)).trans (hcentre z.1)
        obtain ⟨x, _, huniq⟩ := hzero z.1
        exact fun y hy ↦ (huniq y (hy.trans hzeroProj)).trans (huniq _ hzeroProj).symm
  have hbij : Function.Bijective fill := by
    constructor
    · intro z w he
      have ht := congrArg Prod.fst ((hfill z).symm.trans ((congrArg Q he).trans (hfill w)))
      change z.1 = w.1 at ht
      by_cases hz : z.2.val = 0
      · have hw := congrArg (fun x : P × Disc ↦ x.2.val)
          ((hfill z).symm.trans ((congrArg Q he).trans (hfill w)))
        change z.2.val ^ k = w.2.val ^ k at hw
        rw [hz, zero_pow hk.ne'] at hw
        exact Prod.ext ht (Subtype.ext (hz.trans (eq_zero_of_pow_eq_zero hw.symm).symm))
      · have hw : w.2.val ≠ 0 := by
          intro hw
          have hp := congrArg (fun x : P × Disc ↦ x.2.val)
            ((hfill z).symm.trans ((congrArg Q he).trans (hfill w)))
          change z.2.val ^ k = w.2.val ^ k at hp
          rw [hw, zero_pow hk.ne'] at hp
          exact hz (eq_zero_of_pow_eq_zero hp)
        dsimp only [fill] at he
        rw [dite_eq_left hz, dite_eq_left hw] at he
        have he' := L.injective (Subtype.ext he)
        exact congrArg (includePunctured P) he'
    · intro x
      by_cases hx : (Q x).2.val ≠ 0
      · obtain ⟨z, hz⟩ := L.surjective ⟨x, hx⟩
        exact ⟨includePunctured P z,
          (dite_eq_left z.2.property.1).trans (congrArg Subtype.val hz)⟩
      · obtain ⟨y, _, huniq⟩ := hzero (Q x).1
        let z : P × Disc := ((Q x).1, ⟨0, by norm_num⟩)
        have he : Q x = z := Prod.ext rfl (Subtype.ext (not_ne_iff.mp hx))
        exact ⟨z, (dite_eq_right (not_ne_iff.mpr rfl)).trans
          ((huniq _ (hcentre (Q x).1)).trans (huniq _ he).symm)⟩
  have hproper : IsProperMap (Q ∘ fill) := by
    rw [show Q ∘ fill = filledProjection P hk from funext hfill]
    exact model_isProperMap P hk
  have hp : IsProperMap fill := isProperMap_of_comp_of_t2 hc Q.continuous hproper
  have hhomeo : IsHomeomorph fill :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hc, hp.isClosedMap, hbij⟩
  let E := hhomeo.homeomorph
  exact ⟨E, (dite_eq_left a.2.property.1).trans (congrArg Subtype.val hL), hfill⟩

private theorem range_of_based_homeomorph {E F Y : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace Y]
    (L : E ≃ₜ F) (q : C(F, Y)) (a : E) (p : C(E, Y))
    (h : q.comp ⟨L, L.continuous⟩ = p) :
    (FundamentalGroup.mapOfEq q (show q (L a) = p a from DFunLike.congr_fun h a)).range =
      (FundamentalGroup.map p a).range := by
  subst p
  let LC : C(E, F) := ⟨L, L.continuous⟩
  have hsurj : Function.Surjective (FundamentalGroup.map LC a) := by
    intro γ
    obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
    let δ : Path a a := (γ'.map L.symm.continuous).cast
      (L.symm_apply_apply a).symm (L.symm_apply_apply a).symm
    refine ⟨FundamentalGroup.fromPath ⟦δ⟧, ?_⟩
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (δ.map L.continuous) = γ.toPath
    rw [← hγ']
    congr 1
    ext t
    exact L.apply_symm_apply (γ' t)
  have hmap (γ : FundamentalGroup E a) :
      FundamentalGroup.mapOfEq q rfl (FundamentalGroup.map LC a γ) =
        FundamentalGroup.map (q.comp LC) a γ := by
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp.symm
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩
    obtain ⟨η, rfl⟩ := hsurj γ
    exact ⟨η, (hmap η).symm⟩
  · rintro _ ⟨γ, rfl⟩
    exact ⟨FundamentalGroup.map LC a γ, hmap γ⟩

private theorem puncturedModel_pathConnected : PathConnectedSpace Punctured := by
  let : PathConnectedSpace {z : ℂ // z ≠ 0} :=
    (unitsHomeomorphNeZero (G₀ := ℂ)).pathConnectedSpace
  let h := Homeomorph.unitBall (E := ℂ)
  have hzero (z : ℂ) : (h z).val = 0 ↔ z = 0 := by
    constructor
    · intro hz
      apply h.injective
      exact Subtype.ext (hz.trans (Homeomorph.coe_unitBall_apply_zero (E := ℂ)).symm)
    · rintro rfl
      exact Homeomorph.coe_unitBall_apply_zero
  let g (z : {z : ℂ // z ≠ 0}) : Punctured :=
    ⟨(h z.val).val, fun hz ↦ z.property ((hzero z.val).mp hz),
      (by simpa only [Metric.mem_ball, dist_zero_right] using (h z.val).property)⟩
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨w, hw⟩ := h.surjective ⟨z.val, by simpa only [Metric.mem_ball, dist_zero_right] using z.property.2⟩
    have hne : w ≠ 0 := fun he ↦ z.property.1
      ((congrArg Subtype.val hw).symm.trans ((hzero w).mpr he))
    refine ⟨⟨w, hne⟩, Subtype.ext ?_⟩
    change (h w).val = z.val
    exact congrArg Subtype.val hw
  exact hg.pathConnectedSpace
    ((continuous_subtype_val.comp (h.continuous.comp continuous_subtype_val)).subtype_mk _)

private theorem puncturedModel_locallyPathConnected : LocallyPathConnectedSpace Punctured :=
  ((isClosed_singleton.isOpen_compl : IsOpen ({(0 : ℂ)} : Set ℂ)ᶜ).inter
    ((continuous_norm (E := ℂ)).isOpen_preimage _ (isOpen_Iio : IsOpen (Iio (1 : ℝ))))).locallyPathConnectedSpace

example :
    ∃ Q : C(Unit × Disc, Unit × Disc),
      (∀ x, (Q x).2.val = -x.2.val ^ 2) ∧
      ∃ e : (Unit × Disc) ≃ₜ (Unit × Disc), ∀ x,
        Q (e x) = filledProjection Unit (k := 2) (by decide) x := by
  let hk : 0 < (2 : ℕ) := by decide
  let rot := (Homeomorph.refl Unit).prodCongr (PowerDisc.rotation Complex.I Complex.norm_I)
  let Q := (filledProjection Unit hk).comp ⟨rot.symm, rot.symm.continuous⟩
  have hQ (x : Unit × Disc) : (Q x).2.val = -x.2.val ^ 2 := by
    change (Complex.I⁻¹ * x.2.val) ^ 2 = -x.2.val ^ 2
    rw [mul_pow, inv_pow, Complex.I_sq, inv_neg, inv_one, neg_one_mul]
  have hproper : IsProperMap Q :=
    (model_isProperMap Unit hk).comp rot.symm.isHomeomorph.isProperMap
  have hzero (t : Unit) : ∃! x : Unit × Disc, Q x = (t, ⟨0, by norm_num⟩) := by
    refine ⟨(t, ⟨0, by norm_num⟩), Prod.ext rfl (Subtype.ext ?_), ?_⟩
    · rw [hQ]
      norm_num
    · intro y hy
      have hyz := congrArg (fun x : Unit × Disc ↦ x.2.val) hy
      change (Q y).2.val = 0 at hyz
      rw [hQ, neg_eq_zero] at hyz
      exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext (eq_zero_of_pow_eq_zero hyz))
  have hn (x : Unit × Disc) : x.2.val ≠ 0 ↔ (Q (rot x)).2.val ≠ 0 := by
    change x.2.val ≠ 0 ↔ ((filledProjection Unit hk) (rot.symm (rot x))).2.val ≠ 0
    rw [rot.symm_apply_apply]
    exact ⟨pow_ne_zero 2, fun h he ↦ h (by change x.2.val ^ 2 = 0; rw [he]; norm_num)⟩
  let inc : (Unit × Punctured) ≃ₜ {x : Unit × Disc // x.2.val ≠ 0} :=
    { toFun x := ⟨includePunctured Unit x, x.2.property.1⟩
      invFun x := (x.val.1, ⟨x.val.2.val, x.property, x.val.2.property⟩)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
      continuous_invFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  let L : (Unit × Punctured) ≃ₜ NonzeroPreimage Q := inc.trans (rot.subtype hn)
  let p := puncturedProjection Unit hk
  let q := restrictProjection Q
  have hproj : q.comp ⟨L, L.continuous⟩ = p := by
    apply ContinuousMap.ext
    intro x
    have he : Q (L x).val = filledProjection Unit hk (includePunctured Unit x) := by
      change filledProjection Unit hk (rot.symm (rot (includePunctured Unit x))) = _
      rw [rot.symm_apply_apply]
    change q (L x) = p x
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (Q (L x).val).1 = (filledProjection Unit hk (includePunctured Unit x)).1
      exact congrArg Prod.fst he
    · change (Q (L x).val).2.val = (filledProjection Unit hk (includePunctured Unit x)).2.val
      exact congrArg (fun z : Unit × Disc ↦ z.2.val) he
  have hq : IsCoveringMap q := by
    rw [← show p.comp ⟨L.symm, L.symm.continuous⟩ = q by
      apply ContinuousMap.ext
      intro x
      change p (L.symm x) = q x
      rw [← hproj]
      exact congrArg q (L.apply_symm_apply x)]
    exact (model_isCoveringMap Unit hk).comp_homeomorph L.symm
  let : PathConnectedSpace Punctured := puncturedModel_pathConnected
  let : LocallyPathConnectedSpace Punctured := puncturedModel_locallyPathConnected
  let : PathConnectedSpace (NonzeroPreimage Q) := L.pathConnectedSpace
  let : LocallyPathConnectedSpace (NonzeroPreimage Q) := L.locallyPathConnectedSpace
  let a : Unit × Punctured := ((), ⟨1 / 2, by
    constructor
    · norm_num
    · norm_num [norm_div, Complex.norm_two]⟩)
  have hbase : q (L a) = p a := DFunLike.congr_fun hproj a
  obtain ⟨e, _, he⟩ := punctured_disc_cover_extension_aux hk Q hproper hzero hq a (L a) hbase
    (range_of_based_homeomorph L q a p hproj)
  exact ⟨Q, hQ, e, he⟩

private theorem complex_ray_pow (s : ℝ) (z : ℂ) (k : ℕ) :
    (s • z) ^ k = s ^ k • z ^ k := by
  rw [Complex.real_smul, mul_pow, ← Complex.ofReal_pow, ← Complex.real_smul]

private theorem shifted_ray_endpoint {d z : ℂ} {R : ℝ} {k : ℕ}
    (hk : 0 < k) (hd : ‖d‖ < R) (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 ≤ s →
      (‖d + (s • z) ^ k‖ ≤ R ↔ s ≤ r) ∧
      (‖d + (s • z) ^ k‖ = R ↔ s = r) := by
  let f (s : ℝ) := ‖d + (s • z) ^ k‖
  have hf : Continuous f :=
    (continuous_const.add ((continuous_id.smul continuous_const).pow k)).norm
  have h0 : f 0 = ‖d‖ := by simp only [f, zero_smul, zero_pow hk.ne', add_zero]
  have hzn : 0 < ‖z ^ k‖ := norm_pos_iff.mpr (pow_ne_zero k hz)
  let M := max 1 ((R + ‖d‖) / ‖z ^ k‖)
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hlarge : R ≤ f M := by
    have hpow : R + ‖d‖ ≤ M ^ k * ‖z ^ k‖ :=
      ((div_le_iff₀ hzn).mp (le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hM hk.ne') hzn.le)
    have hnorm : ‖(M • z) ^ k‖ = M ^ k * ‖z ^ k‖ := by
      rw [complex_ray_pow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM' _)]
    have htri := norm_sub_le (d + (M • z) ^ k) d
    rw [add_sub_cancel_left, hnorm] at htri
    change R ≤ ‖d + (M • z) ^ k‖
    linarith
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hM' hf.continuousOn
    (show R ∈ Icc (f 0) (f M) from ⟨h0 ▸ hd.le, hlarge⟩)
  have hrpos : 0 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro he
    subst r
    exact hd.ne (h0.symm.trans hre)
  let A := ‖z ^ k‖ ^ 2
  let B := 2 * (d.re * (z ^ k).re + d.im * (z ^ k).im)
  let C := ‖d‖ ^ 2 - R ^ 2
  have hA : 0 < A := pow_pos hzn _
  have hC : C < 0 := sub_neg.mpr
    ((pow_lt_pow_iff_left₀ (norm_nonneg d) (lt_of_le_of_lt (norm_nonneg d) hd).le
      (by decide : (2 : ℕ) ≠ 0)).mpr hd)
  have hpoly (s : ℝ) : f s ^ 2 - R ^ 2 = A * (s ^ k) ^ 2 + B * s ^ k + C := by
    dsimp only [f, A, B, C]
    rw [complex_ray_pow, Complex.sq_norm, Complex.sq_norm d, Complex.sq_norm (z ^ k)]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hrk : 0 < r ^ k := pow_pos hrpos _
  have hroot : A * (r ^ k) ^ 2 + B * r ^ k + C = 0 := by
    rw [← hpoly, hre, sub_self]
  have hB : B = -A * r ^ k - C / r ^ k := by
    have hdiv : C / r ^ k * r ^ k = C := div_mul_cancel₀ _ hrk.ne'
    apply (mul_left_inj' hrk.ne').mp
    rw [sub_mul, hdiv]
    linear_combination hroot
  refine ⟨r, hrpos, ?_⟩
  intro s hs
  have hfactor : f s ^ 2 - R ^ 2 = (s ^ k - r ^ k) * (A * s ^ k - C / r ^ k) := by
    rw [hpoly, hB]
    have hdiv : C / r ^ k * r ^ k = C := div_mul_cancel₀ _ hrk.ne'
    linear_combination -hdiv
  have hpos : 0 < A * s ^ k - C / r ^ k :=
    sub_pos.mpr ((div_neg_of_neg_of_pos hC hrk).trans_le
      (mul_nonneg hA.le (pow_nonneg hs _)))
  have hR : 0 ≤ R := (norm_nonneg d).trans hd.le
  have hf0 : 0 ≤ f s := norm_nonneg _
  constructor
  · change f s ≤ R ↔ s ≤ r
    have hpow : s ^ k - r ^ k ≤ 0 ↔ s ≤ r :=
      sub_nonpos.trans (pow_le_pow_iff_left₀ hs hrpos.le hk.ne')
    rw [← sq_le_sq₀ hf0 hR, ← sub_nonpos, hfactor, ← hpow]
    exact ⟨fun h ↦ le_of_not_gt (fun hgt ↦ (mul_pos hgt hpos).not_ge h),
      fun h ↦ mul_nonpos_of_nonpos_of_nonneg h hpos.le⟩
  · change f s = R ↔ s = r
    rw [← sq_eq_sq₀ hf0 hR, ← sub_eq_zero, hfactor,
      mul_eq_zero, or_iff_left hpos.ne', sub_eq_zero]
    exact pow_left_inj₀ hs hrpos.le hk.ne'

private theorem shifted_boundary_projection_proper {P : Type*} [TopologicalSpace P]
    {k : ℕ} (hk : 0 < k) {R : ℝ} (d : C(P, ℂ)) (hd : ∀ t, ‖d t‖ < R) :
    IsProperMap (fun x : {q : P × ℂ // ‖d q.1 + q.2 ^ k‖ = R} ↦ x.val.1) := by
  let B := {q : P × ℂ // ‖d q.1 + q.2 ^ k‖ = R}
  let K := Metric.closedBall (0 : ℂ) (max 1 (2 * R))
  have hbound (x : B) : x.val.2 ∈ K := by
    have h := norm_sub_le (d x.val.1 + x.val.2 ^ k) (d x.val.1)
    rw [add_sub_cancel_left, x.property, norm_pow] at h
    rw [show K = Metric.closedBall 0 (max 1 (2 * R)) from rfl,
      Metric.mem_closedBall, dist_zero_right]
    by_cases hle : ‖x.val.2‖ ≤ 1
    · exact hle.trans (le_max_left _ _)
    · have hl := le_self_pow₀ (le_of_not_ge hle) hk.ne'
      exact (hl.trans (h.trans (by linarith [hd x.val.1]))).trans (le_max_right _ _)
  let enc (x : B) : P × K := (x.val.1, ⟨x.val.2, hbound x⟩)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hclosed : IsClosed {q : P × K | ‖d q.1 + q.2.val ^ k‖ = R} :=
    isClosed_eq ((d.continuous.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).pow k)).norm continuous_const
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_fst.comp continuous_subtype_val, ?_⟩
  intro u t ht
  obtain ⟨y, hy, hlim⟩ := isProperMap_fst_of_compactSpace.ultrafilter_le_nhds_of_tendsto
    (𝒰 := Ultrafilter.map enc u) (y := t) (by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      exact ht)
  have henc : Tendsto enc (u : Filter B) (𝓝 y) := hlim
  have hmem := hclosed.mem_of_tendsto henc (Eventually.of_forall fun x : B ↦ x.property)
  let x : B := ⟨(y.1, y.2.val), hmem⟩
  refine ⟨x, hy, tendsto_subtype_rng.mpr ?_⟩
  exact (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto.comp henc

private theorem shifted_cone_quotient {P : Type*} [TopologicalSpace P]
    {k : ℕ} (hk : 0 < k) {R : ℝ} (d : C(P, ℂ)) (hd : ∀ t, ‖d t‖ < R) :
    ∃ cone : {q : P × ℂ // ‖d q.1 + q.2 ^ k‖ = R} × unitInterval →
        {q : P × ℂ // ‖d q.1 + q.2 ^ k‖ ≤ R},
      IsQuotientMap cone ∧
      (∀ q, (cone q).val = (q.1.val.1, (q.2 : ℝ) • q.1.val.2)) ∧
      ∀ q w, cone q = cone w ↔ q.1.val.1 = w.1.val.1 ∧ q.2 = w.2 ∧
        ((q.2 : ℝ) = 0 ∨ q.1 = w.1) := by
  let B := {q : P × ℂ // ‖d q.1 + q.2 ^ k‖ = R}
  let D := {q : P × ℂ // ‖d q.1 + q.2 ^ k‖ ≤ R}
  have hne (x : B) : x.val.2 ≠ 0 := by
    intro he
    have hp := x.property
    rw [he, zero_pow hk.ne', add_zero] at hp
    exact (hd x.val.1).ne hp
  have hend (x : B) (s : ℝ) (hs : 0 ≤ s) :
      (‖d x.val.1 + (s • x.val.2) ^ k‖ ≤ R ↔ s ≤ 1) ∧
      (‖d x.val.1 + (s • x.val.2) ^ k‖ = R ↔ s = 1) := by
    obtain ⟨r, _, hr⟩ := shifted_ray_endpoint hk (hd x.val.1) (hne x)
    have he : (1 : ℝ) = r :=
      (hr 1 zero_le_one).2.mp (by simpa only [one_smul] using x.property)
    rw [he]
    exact hr s hs
  let cone (q : B × unitInterval) : D :=
    ⟨(q.1.val.1, (q.2 : ℝ) • q.1.val.2), (hend q.1 q.2 q.2.property.1).1.mpr q.2.property.2⟩
  have hc : Continuous cone :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
  have hclosed : IsClosedMap cone := by
    have hbase : IsProperMap (fun q : B × unitInterval ↦ q.1.val.1) :=
      (shifted_boundary_projection_proper hk d hd).comp isProperMap_fst_of_compactSpace
    apply (isProperMap_iff_ultrafilter.mpr ⟨hc, ?_⟩).isClosedMap
    intro u y hy
    let base (z : D) : P := z.val.1
    have hbaseCont : Continuous base := continuous_fst.comp continuous_subtype_val
    have hbaseLim : Tendsto (fun q : B × unitInterval ↦ q.1.val.1)
        (u : Filter (B × unitInterval)) (𝓝 (base y)) :=
      (hbaseCont.tendsto y).comp hy
    obtain ⟨x, hx, hlim⟩ := hbase.ultrafilter_le_nhds_of_tendsto hbaseLim
    refine ⟨x, Subtype.ext (Prod.ext ?_ ?_), hlim⟩
    · change x.1.val.1 = y.val.1
      exact hx
    let coord (y : D) := y.val.2
    have hcoord : Continuous coord := continuous_snd.comp continuous_subtype_val
    have hxlim : Tendsto cone (u : Filter (B × unitInterval)) (𝓝 (cone x)) :=
      (hc.tendsto x).mono_left hlim
    exact tendsto_nhds_unique
      ((hcoord.tendsto (cone x)).comp hxlim) ((hcoord.tendsto y).comp hy)
  have hsurj : Function.Surjective cone := by
    intro y
    by_cases hy : y.val.2 = 0
    · obtain ⟨r, hrpos, hr⟩ := shifted_ray_endpoint (z := (1 : ℂ)) hk (hd y.val.1) one_ne_zero
      let x : B := ⟨(y.val.1, r • (1 : ℂ)), (hr r hrpos.le).2.mpr rfl⟩
      exact ⟨(x, 0), Subtype.ext (Prod.ext rfl (by rw [hy]; exact zero_smul _ _))⟩
    · obtain ⟨r, hrpos, hr⟩ := shifted_ray_endpoint hk (hd y.val.1) hy
      have h1 : 1 ≤ r :=
        (hr 1 zero_le_one).1.mp (by simpa only [one_smul] using y.property)
      let x : B := ⟨(y.val.1, r • y.val.2), (hr r hrpos.le).2.mpr rfl⟩
      let t : unitInterval := ⟨r⁻¹, inv_nonneg.mpr hrpos.le, inv_le_one_of_one_le₀ h1⟩
      exact ⟨(x, t), Subtype.ext (Prod.ext rfl (inv_smul_smul₀ hrpos.ne' _))⟩
  refine ⟨cone, hclosed.isQuotientMap hc hsurj, fun _ ↦ rfl, ?_⟩
  intro q w
  constructor
  · intro he
    have ht := congrArg (fun x : D ↦ x.val.1) he
    have hz := congrArg (fun x : D ↦ x.val.2) he
    change (q.2 : ℝ) • q.1.val.2 = (w.2 : ℝ) • w.1.val.2 at hz
    by_cases hq : (q.2 : ℝ) = 0
    · have hw : (w.2 : ℝ) = 0 := by
        rw [hq, zero_smul] at hz
        exact (smul_eq_zero.mp hz.symm).resolve_right (hne w.1)
      exact ⟨ht, Subtype.ext (hq.trans hw.symm), Or.inl hq⟩
    · have hw : (w.2 : ℝ) ≠ 0 := by
        intro hw
        rw [hw, zero_smul] at hz
        exact (smul_eq_zero.mp hz).elim hq (hne q.1)
      have hscale : ((q.2 : ℝ) / (w.2 : ℝ)) • q.1.val.2 = w.1.val.2 := by
        rw [div_eq_inv_mul, mul_smul, hz, inv_smul_smul₀ hw]
      have hs : (q.2 : ℝ) / (w.2 : ℝ) = 1 :=
        (hend q.1 _ (div_nonneg q.2.property.1 w.2.property.1)).2.mp (by
          rw [hscale, ht]
          exact w.1.property)
      have heq : (q.2 : ℝ) = (w.2 : ℝ) := (div_eq_one_iff_eq hw).mp hs
      have hz' : q.1.val.2 = w.1.val.2 := by
        simpa only [hs, one_smul] using hscale
      exact ⟨ht, Subtype.ext heq, Or.inr (Subtype.ext (Prod.ext ht hz'))⟩
  · rintro ⟨ht, hs, hzero | hsame⟩
    · apply Subtype.ext
      refine Prod.ext ht ?_
      change (q.2 : ℝ) • q.1.val.2 = (w.2 : ℝ) • w.1.val.2
      rw [← hs, hzero, zero_smul, zero_smul]
    · exact congrArg cone (Prod.ext hsame hs)

theorem parametrized_radial_disc_extension_aux
    {P : Type*} [TopologicalSpace P] {k : ℕ} (hk : 0 < k)
    {R : ℝ} (hR : 0 < R) (δ : C(P, ℂ)) (hδ : ∀ p, ‖δ p‖ < R)
    (b : {q : P × ℂ // ‖q.2 ^ k‖ = R} ≃ₜ {q : P × ℂ // ‖δ q.1 + q.2 ^ k‖ = R})
    (hb : ∀ q, (b q).val.1 = q.val.1) :
    ∃ e : {q : P × ℂ // ‖q.2 ^ k‖ ≤ R} ≃ₜ {q : P × ℂ // ‖δ q.1 + q.2 ^ k‖ ≤ R},
      (∀ q, (e q).val.1 = q.val.1) ∧
      ∀ (q : {q : P × ℂ // ‖q.2 ^ k‖ = R}) (s : unitInterval)
        (hs : ‖((s : ℝ) • q.val.2) ^ k‖ ≤ R),
        (e ⟨(q.val.1, (s : ℝ) • q.val.2), hs⟩).val.2 = (s : ℝ) • (b q).val.2 := by
  have hsource := shifted_cone_quotient hk (0 : C(P, ℂ))
    (fun _ ↦ show ‖(0 : ℂ)‖ < R by rw [norm_zero]; exact hR)
  have hB : (fun z : P × ℂ ↦ ‖(0 : C(P, ℂ)) z.1 + z.2 ^ k‖ = R) =
      (fun z ↦ ‖z.2 ^ k‖ = R) := by
    funext z
    rw [ContinuousMap.zero_apply, zero_add]
  have hD : (fun z : P × ℂ ↦ ‖(0 : C(P, ℂ)) z.1 + z.2 ^ k‖ ≤ R) =
      (fun z ↦ ‖z.2 ^ k‖ ≤ R) := by
    funext z
    rw [ContinuousMap.zero_apply, zero_add]
  rw [hB, hD] at hsource
  obtain ⟨p, hp, hpval, hpker⟩ := hsource
  obtain ⟨q, hq, hqval, hqker⟩ := shifted_cone_quotient hk δ hδ
  let transport := b.prodCongr (Homeomorph.refl unitInterval)
  let pc : C(_, _) := ⟨p, hp.continuous⟩
  let qc : C(_, _) := ⟨q ∘ transport, hq.continuous.comp transport.continuous⟩
  have hpc : IsQuotientMap pc := hp
  have hqc : IsQuotientMap qc := hq.comp transport.isQuotientMap
  have hker : ∀ z w, Setoid.ker pc z w ↔ Setoid.ker qc z w := by
    intro z w
    change p z = p w ↔ q (transport z) = q (transport w)
    rw [hpker, hqker]
    change (_ ∧ _ ∧ _) ↔
      ( (b z.1).val.1 = (b w.1).val.1 ∧ z.2 = w.2 ∧ ((z.2 : ℝ) = 0 ∨ b z.1 = b w.1))
    rw [hb z.1, hb w.1, b.injective.eq_iff]
  let E := (hpc.homeomorph.symm.trans (Homeomorph.Quotient.congrRight hker)).trans hqc.homeomorph
  have hE (z : _ × unitInterval) : E (p z) = q (transport z) := by
    have hpz : hpc.homeomorph (Quotient.mk _ z) = p z := rfl
    rw [← hpz]
    simp only [E, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨E, ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := hp.surjective x
    rw [hE, hqval, hpval]
    exact hb z.1
  · intro x s hs
    have he : p (x, s) = ⟨(x.val.1, (s : ℝ) • x.val.2), hs⟩ := Subtype.ext (hpval (x, s))
    rw [← he, hE, hqval]
    rfl

#print axioms punctured_disc_cover_extension_aux
#print axioms parametrized_radial_disc_extension_aux

end HodgeLean.Foundations.Library.Topology.DiscCoverExtensionProofs
