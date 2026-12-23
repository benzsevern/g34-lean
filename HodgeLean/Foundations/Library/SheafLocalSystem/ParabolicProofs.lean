module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomology
public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupParabolicProofs
public import HodgeLean.Foundations.Library.SheafLocalSystem.PushforwardEdgeMap
public import HodgeLean.Foundations.Library.SheafLocalSystem.LerayLowDegree
public import HodgeLean.Foundations.Library.SheafLocalSystem.SheafH1ComapFunctorial
public import HodgeLean.Foundations.Library.SheafLocalSystem.PuncturedDiscRadius

@[expose] public section

/-!
# Parabolic classes in first sheaf cohomology of a local system: proofs (unit C10)

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473, read through DW1 §1.3, Lemma 1.2.

Bodies of the statements of `HodgeLean.Foundations.Library.SheafLocalSystem.Parabolic`.
`parabolic_iff_mem_range_aux` is filled (the algebraic core is in `GroupParabolicProofs`).
`sheafH1_pushforward_restrict_injective_range_aux` (DW1 Prop. 1.1 (ii) with the local-cohomology
step of the proof of Lemma 1.2) is filled: injectivity from
`PushforwardEdgeMap.pushforwardCohomologyMap_one_injective`; the range from the five foundations of
unit C10. F-A (`LerayLowDegree.pushforwardCohomologyMap_one_mem_range_iff`) turns the range into
vanishing on `j⁻¹ V` near every point of `X`; F-B (`LerayLowDegree.sheafH_one_exists_opens_eq_zero`)
covers the points of `Dᶜ`; at `d ∈ D`, F-D (`sheafH1Comap_eq_zero_iff_cohomologyPullback_eq_zero`)
and F-E (`sheafH1Comap_comp_eq_zero_iff`) move vanishing between opens and the punctured disc
(`sheafH1Comap_eq_zero_of_mapsTo_opens`, `cohomologyPullback_opensInclusion_eq_zero_of_factor`),
and F-C (`sheafH1Comap_puncturedDiscRestrict_injective`) passes from a small punctured disc to
the whole one. `sheafH1_pushforward_equiv_parabolic_aux` is assembled from it.
-/

noncomputable section

open CategoryTheory TopologicalSpace groupCohomology


namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

/-- Transport along the reversed path, the coefficient map of `monodromyH1Comap`, is bijective:
`L` sends the isomorphism `basePointIso f x' γ` to an isomorphism.
Source: `CategoryTheory.Functor.map_comp`, `CategoryTheory.Iso.hom_inv_id`. -/
theorem monodromyComapHom_bijective (L : d1_LocalSystem B) {B' : Type} [TopologicalSpace B']
    (f : C(B', B)) {x₀ : B} (x' : B') (γ : Path x₀ (f x')) :
    Function.Bijective (L.monodromyComapHom f x' γ).hom := by
  let α := basePointIso f x' γ
  have h1 : ∀ v, (L.functor.map α.hom).hom ((L.functor.map α.inv).hom v) = v := fun v ↦ by
    change ((L.functor.map α.inv) ≫ (L.functor.map α.hom)).hom v = v
    rw [← L.functor.map_comp, Iso.inv_hom_id, L.functor.map_id]
    rfl
  have h2 : ∀ v, (L.functor.map α.inv).hom ((L.functor.map α.hom).hom v) = v := fun v ↦ by
    change ((L.functor.map α.hom) ≫ (L.functor.map α.inv)).hom v = v
    rw [← L.functor.map_comp, Iso.hom_inv_id, L.functor.map_id]
    rfl
  show Function.Bijective (L.functor.map α.inv).hom
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-- Body of `parabolic_iff_mem_range`. -/
theorem parabolic_iff_mem_range_aux (L : d1_LocalSystem B)
    [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    {E : Type} [TopologicalSpace E] [ContractibleSpace E] (p : E → B) (hp : IsCoveringMap p)
    (x₀ : B) {ι : Type} (B' : ι → Type) [∀ i, TopologicalSpace (B' i)]
    [∀ i, PathConnectedSpace (B' i)] [∀ i, LocallyPathConnectedSpace (B' i)]
    (E' : ι → Type) [∀ i, TopologicalSpace (E' i)] [∀ i, ContractibleSpace (E' i)]
    (p' : ∀ i, E' i → B' i) (hp' : ∀ i, IsCoveringMap (p' i))
    (f : ∀ i, C(B' i, B)) (x' : ∀ i, B' i) (γ : ∀ i, Path x₀ (f i (x' i)))
    (t : ∀ i, FundamentalGroup (B' i) (x' i)) (ht : ∀ i h, h ∈ Subgroup.zpowers (t i)) :
    ∃ e : Sheaf.H.{0} L.toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of (L.monodromy x₀)),
      ∀ x : groupCohomology.cocycles₁ (Rep.of (L.monodromy x₀)),
        e.symm ((groupCohomology.H1π _).hom x) ∈ L.parabolicH1 f ↔
          ∀ i, x (fundamentalGroupComap (f i) (x' i) (γ i) (t i)) ∈
            LinearMap.range (L.monodromy x₀ (fundamentalGroupComap (f i) (x' i) (γ i) (t i)) - 1) := by
  obtain ⟨e, e', he⟩ := L.sheafH1_localSystem_equiv_groupCohomology p hp x₀ B' E' p' hp' f x' γ
  refine ⟨e, fun x ↦ (L.mem_parabolicH1_iff f _).trans (forall_congr' fun i ↦ ?_)⟩
  refine (e' i).map_eq_zero_iff.symm.trans ?_
  rw [he i, AddEquiv.apply_symm_apply]
  exact HodgeLean.Foundations.Library.SheafLocalSystem.GroupParabolicProofs.groupCohomology_map_H1π_eq_zero_iff_mem_range_aux
    _ _ (L.monodromyComapHom_bijective (f i) (x' i) (γ i)) (t i) (ht i) x

end d1_LocalSystem

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicProofs

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.SheafLocalSystem

open TopCat.SheafCohomology in
/-- If a class of `H¹(B, L)` restricts to zero on an open `W ⊆ B` (F1's sheaf pullback), then its
local-system pullback along every map with image in `W` vanishes.
Source: `sheafH1Comap_eq_zero_iff_cohomologyPullback_eq_zero` (F-D of unit C10) at the inclusion
of `W`, then `sheafH1Comap_comp_eq_zero_iff` (F-E of unit C10). -/
theorem sheafH1Comap_eq_zero_of_mapsTo_opens {B : Type} [TopologicalSpace B]
    (L : d1_LocalSystem B) (W : Opens (TopCat.of B)) (c : Sheaf.H.{0} L.toAbSheaf 1)
    (hc : cohomologyPullback (LerayLowDegree.opensInclusion W) L.toAbSheaf 1 c = 0)
    {B' : Type} [TopologicalSpace B'] (g : C(B', B)) (hg : ∀ b, g b ∈ W) :
    L.sheafH1Comap g c = 0 := by
  let ι : C(↥W, B) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : L.sheafH1Comap ι c = 0 :=
    (sheafH1Comap_eq_zero_iff_cohomologyPullback_eq_zero L ι
      (LerayLowDegree.opensInclusion_isOpenEmbedding W) c).2 hc
  let k : C(B', ↥W) := ⟨fun b ↦ ⟨g b, hg b⟩, g.continuous.subtype_mk _⟩
  have hgk : g = ι.comp k := ContinuousMap.ext fun _ ↦ rfl
  have h := (sheafH1Comap_comp_eq_zero_iff L ι k c).2 (by rw [hι, map_zero])
  rwa [← hgk] at h

open TopCat.SheafCohomology in
/-- If the local-system pullback of a class of `H¹(B, L)` along `g : B' → B` vanishes, and the
inclusion of an open `W ⊆ B` factors through `g`, then the class restricts to zero on `W`
(F1's sheaf pullback).
Source: `sheafH1Comap_comp_eq_zero_iff` (F-E of unit C10), then
`sheafH1Comap_eq_zero_iff_cohomologyPullback_eq_zero` (F-D of unit C10) at the inclusion of `W`. -/
theorem cohomologyPullback_opensInclusion_eq_zero_of_factor {B : Type} [TopologicalSpace B]
    (L : d1_LocalSystem B) (W : Opens (TopCat.of B)) (c : Sheaf.H.{0} L.toAbSheaf 1)
    {B' : Type} [TopologicalSpace B'] (g : C(B', B)) (hg : L.sheafH1Comap g c = 0)
    (k : C(↥W, B')) (hk : ∀ w, g (k w) = w.1) :
    cohomologyPullback (LerayLowDegree.opensInclusion W) L.toAbSheaf 1 c = 0 := by
  let ι : C(↥W, B) := ⟨Subtype.val, continuous_subtype_val⟩
  have hgk : g.comp k = ι := ContinuousMap.ext hk
  have h := (sheafH1Comap_comp_eq_zero_iff L g k c).2 (by rw [hg, map_zero])
  rw [hgk] at h
  exact (sheafH1Comap_eq_zero_iff_cohomologyPullback_eq_zero L ι
    (LerayLowDegree.opensInclusion_isOpenEmbedding W) c).1 h

/-- Over an open `W ⊆ Dᶜ` inside the range of the disc chart at `d`, the punctured-disc inclusion
at `d` has a continuous section: the inverse of the chart.
Source: Mathlib `Topology.IsEmbedding.toHomeomorph`, `Homeomorph.apply_symm_apply`;
`PuncturedDiscs.chart_mem_iff`. -/
theorem exists_inclusion_section_of_le_range {X : Type} [TopologicalSpace X] {D : Set X}
    (P : PuncturedDiscs X D) (d : D) (W : Opens (TopCat.of ↥(Dᶜ : Set X)))
    (hW : ∀ w ∈ W, ((w : ↥(Dᶜ : Set X)) : X) ∈ Set.range (P.chart d)) :
    ∃ k : C(↥W, puncturedUnitDisc), ∀ w, P.inclusion d (k w) = w.1 := by
  have he := (P.isOpenEmbedding d).isEmbedding
  let e := he.toHomeomorph
  let y : ↥W → Set.range (P.chart d) := fun w ↦ ⟨((w.1 : ↥(Dᶜ : Set X)) : X), hW w.1 w.2⟩
  have hy : Continuous y :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hchart : ∀ w, P.chart d (e.symm (y w)) = ((w.1 : ↥(Dᶜ : Set X)) : X) := fun w ↦
    (he.toHomeomorph_apply_coe _).symm.trans (congrArg Subtype.val (e.apply_symm_apply (y w)))
  have hne : ∀ w, ((e.symm (y w) : unitDisc) : ℂ) ≠ 0 := fun w h0 ↦ by
    have hmem := (P.chart_mem_iff d (e.symm (y w))).2 h0
    rw [hchart w] at hmem
    exact (w.1 : ↥(Dᶜ : Set X)).2 hmem
  exact ⟨⟨fun w ↦ ⟨e.symm (y w), hne w⟩, (e.symm.continuous.comp hy).subtype_mk _⟩,
    fun w ↦ Subtype.ext (hchart w)⟩

/-- Body of `sheafH1_pushforward_restrict_injective_range`. Injectivity is
`PushforwardEdgeMap.pushforwardCohomologyMap_one_injective`. For the range, F-A reduces membership to
vanishing on `j⁻¹ V` for a neighbourhood `V` of every point of `X`. (⇒) At `d ∈ D` the chart pulls
`V` back to a neighbourhood of `0`, which contains a disc of radius `r > 0`; the class vanishes on
that punctured disc (F-D, F-E), hence on the whole punctured disc (F-C). (⇐) At `d ∈ D` take
`V` the chart range, over which the punctured-disc inclusion has a section (F-D, F-E); at
`x ∈ Dᶜ`, F-B gives an open of `Dᶜ`, which is `j⁻¹ V` for an open `V` of `X`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3, Prop. 1.1 (ii) and the proof of
Lemma 1.2 (checked against source); foundations F-A to F-E of
unit C10. -/
theorem sheafH1_pushforward_restrict_injective_range_aux {X : Type} [TopologicalSpace X]
    (D : Set X) (hD : IsClosed D) (P : PuncturedDiscs X D) (L : d1_LocalSystem ↥(Dᶜ : Set X)) :
    Function.Injective (pushforwardRestrictH1 (complementInclusion D) L.toAbSheaf) ∧
      ∀ c, c ∈ Set.range (pushforwardRestrictH1 (complementInclusion D) L.toAbSheaf) ↔
        c ∈ L.parabolicH1 P.inclusion := by
  refine ⟨PushforwardEdgeMap.pushforwardCohomologyMap_one_injective
    (TopCat.ofHom (complementInclusion D))
    L.toAbSheaf, fun c ↦ ?_⟩
  rw [L.mem_parabolicH1_iff P.inclusion c]
  refine (LerayLowDegree.pushforwardCohomologyMap_one_mem_range_iff
    (TopCat.ofHom (complementInclusion D)) L.toAbSheaf c).trans ⟨fun h d ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨V, hdV, hV⟩ := h (d : X)
    have hopen : IsOpen ((P.chart d) ⁻¹' (V : Set X)) :=
      (P.chart d).continuous.isOpen_preimage _ V.isOpen
    have hcentre : unitDiscCentre ∈ (P.chart d) ⁻¹' (V : Set X) := by
      show P.chart d unitDiscCentre ∈ (V : Set X)
      rw [P.chart_centre d]
      exact hdV
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen unitDiscCentre hcentre
    have hmaps : ∀ b : {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r},
        P.chart d (b.1 : unitDisc) ∈ (V : Set X) := fun b ↦ by
      refine hball ?_
      show dist (b.1 : unitDisc) unitDiscCentre < r
      rw [Subtype.dist_eq, show ((unitDiscCentre : unitDisc) : ℂ) = 0 from rfl, dist_zero_right]
      exact b.2
    have h0 : L.sheafH1Comap ((P.inclusion d).comp (puncturedDiscRestrict r)) c = 0 :=
      sheafH1Comap_eq_zero_of_mapsTo_opens L _ c hV _ hmaps
    have h1 := (sheafH1Comap_comp_eq_zero_iff L (P.inclusion d) (puncturedDiscRestrict r) c).1 h0
    exact (injective_iff_map_eq_zero _).1
      (sheafH1Comap_puncturedDiscRestrict_injective (L.pullback (P.inclusion d)) hr) _ h1
  · by_cases hy : (y : X) ∈ D
    · let d : D := ⟨y, hy⟩
      let V : Opens (TopCat.of X) := ⟨Set.range (P.chart d), (P.isOpenEmbedding d).isOpen_range⟩
      refine ⟨V, ⟨unitDiscCentre, P.chart_centre d⟩, ?_⟩
      obtain ⟨k, hk⟩ := exists_inclusion_section_of_le_range P d
        ((Opens.map (TopCat.ofHom (complementInclusion D))).obj V) fun _ hw ↦ hw
      exact cohomologyPullback_opensInclusion_eq_zero_of_factor L _ c (P.inclusion d) (h d) k hk
    · obtain ⟨W, hyW, hW⟩ :=
        LerayLowDegree.sheafH_one_exists_opens_eq_zero L.toAbSheaf c (⟨y, hy⟩ : ↥(Dᶜ : Set X))
      let V : Opens (TopCat.of X) :=
        ⟨Subtype.val '' (W : Set ↥(Dᶜ : Set X)), hD.isOpen_compl.isOpenMap_subtype_val _ W.isOpen⟩
      refine ⟨V, ⟨⟨y, hy⟩, hyW, rfl⟩, ?_⟩
      let ι : C(↥W, ↥(Dᶜ : Set X)) := ⟨Subtype.val, continuous_subtype_val⟩
      have hι : L.sheafH1Comap ι c = 0 :=
        sheafH1Comap_eq_zero_of_mapsTo_opens L W c hW ι fun b ↦ b.2
      have hsub : ∀ w : ↥((Opens.map (TopCat.ofHom (complementInclusion D))).obj V),
          (w.1 : ↥(Dᶜ : Set X)) ∈ (W : Set ↥(Dᶜ : Set X)) := fun w ↦ by
        obtain ⟨u, hu, hue⟩ := (w.2 : ((w.1 : ↥(Dᶜ : Set X)) : X) ∈ Subtype.val '' (W : Set ↥(Dᶜ : Set X)))
        rwa [← Subtype.ext hue]
      exact cohomologyPullback_opensInclusion_eq_zero_of_factor L _ c ι hι
        ⟨fun w ↦ ⟨w.1, hsub w⟩, continuous_subtype_val.subtype_mk _⟩ fun _ ↦ rfl

/-- Body of `sheafH1_pushforward_equiv_parabolic`, from the injectivity and the range of the
restriction. -/
theorem sheafH1_pushforward_equiv_parabolic_aux {X : Type} [TopologicalSpace X]
    (D : Set X) (hD : IsClosed D) (P : PuncturedDiscs X D) (L : d1_LocalSystem ↥(Dᶜ : Set X)) :
    ∃ e : Sheaf.H.{0} (L.pushforwardAbSheaf (complementInclusion D)) 1 ≃+ L.parabolicH1 P.inclusion,
      ∀ c, (e c : Sheaf.H.{0} L.toAbSheaf 1) =
        pushforwardRestrictH1 (complementInclusion D) L.toAbSheaf c := by
  obtain ⟨hinj, hrange⟩ := sheafH1_pushforward_restrict_injective_range_aux D hD P L
  let r := pushforwardRestrictH1 (complementInclusion D) L.toAbSheaf
  have hmem : ∀ c, r c ∈ L.parabolicH1 P.inclusion := fun c ↦ (hrange (r c)).1 ⟨c, rfl⟩
  refine ⟨AddEquiv.ofBijective (r.codRestrict _ hmem)
    ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), fun y ↦ ?_⟩, fun c ↦ rfl⟩
  obtain ⟨c, hc⟩ := (hrange y).2 y.2
  exact ⟨c, Subtype.ext hc⟩

end HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicProofs
