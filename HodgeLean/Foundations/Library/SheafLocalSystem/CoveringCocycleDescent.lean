module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleEpi

@[expose] public section

/-!
# Deck-invariant sections descend along a quotient covering

For a quotient covering `p : E → B` by `G` and a rational local system `L` on `B`, a section `s`
of `P = p_*(p^*L)` over `U` fixed by every deck translation is the pullback of a flat section of
`L` over `U` (`exists_descent`). Hence `L → P → Z` is exact at `P`
(`coboundarySequence_exact_of_covering`).

Route: the value of the descended section at `b ∈ U` is `s (e)` for any `e` over `b`; two
choices differ by a deck translation (`IsQuotientCoveringMap.apply_eq_iff_mem_orbit`), which
fixes `s` (`descent_value_congr`). Flatness near `b`: on a neighbourhood `N₁` of `e` inside a flat
neighbourhood of `s` and moved off itself by every `g ≠ 1`, the map `p` is an open embedding, so
every path in `p N₁` lifts to `N₁` and transport in `L` is transport of `s` along the lift.

General topology and sheaf theory only; no G34 term.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

open HodgeLean.Foundations.Program

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
  {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E] (p : C(E, B))
  (hp : IsQuotientCoveringMap p G)

section Descent

variable {U : Opens B} (s : (sectionSheaf L p).obj.obj (op U))

/-- A point over a point of `U` lies over `U`.
Source: Mathlib `TopologicalSpace.Opens.map`. -/
theorem descent_mem {b : B} (hb : b ∈ U) {e : E} (he : p e = b) :
    e ∈ (Opens.map (TopCat.ofHom p)).obj U := by
  show p e ∈ U
  rw [he]
  exact hb

/-- The descended values: `σ b = s (e)` for a chosen `e` over `b`.
Source: Mathlib `IsQuotientMap.surjective`. -/
def descent : ∀ b : U, L.fiber b := fun b ↦
  L.fiberEqTransport (Classical.choose_spec (hp.toIsQuotientMap.surjective (b : B)))
    (s.1 ⟨Classical.choose (hp.toIsQuotientMap.surjective (b : B)),
      descent_mem p b.2 (Classical.choose_spec (hp.toIsQuotientMap.surjective (b : B)))⟩)

/-- For a deck-invariant `s`, the value read through any point over `b` is the same.
Source: Mathlib `IsQuotientCoveringMap.apply_eq_iff_mem_orbit`. -/
theorem descent_value_congr
    (hinv : ∀ (k : Gᵐᵒᵖ) (e : E) (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U),
      ((deckHom L p hp k).hom.app (op U) s).1 ⟨e, he⟩ = s.1 ⟨e, he⟩)
    {b : B} {e e' : E} (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U)
    (he' : e' ∈ (Opens.map (TopCat.ofHom p)).obj U) (h : p e = b) (h' : p e' = b) :
    L.fiberEqTransport h (s.1 ⟨e, he⟩) = L.fiberEqTransport h' (s.1 ⟨e', he'⟩) := by
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (h.trans h'.symm)
  subst hg
  rw [← hinv (MulOpposite.op g) e' he']
  exact (fiberEqTransport_trans L (hp.map_smul g (e := e')) h' _).symm

/-- The descended section at `b` is `s (e)` for every `e` over `b`.
Source: `descent_value_congr`. -/
theorem descent_eq
    (hinv : ∀ (k : Gᵐᵒᵖ) (e : E) (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U),
      ((deckHom L p hp k).hom.app (op U) s).1 ⟨e, he⟩ = s.1 ⟨e, he⟩)
    {b : B} (hb : b ∈ U) {e : E} (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U) (h : p e = b) :
    descent L p hp s ⟨b, hb⟩ = L.fiberEqTransport h (s.1 ⟨e, he⟩) :=
  descent_value_congr L p hp s hinv _ he _ h

include hp in
/-- On a set moved off itself by every `g ≠ 1`, `p` is injective.
Source: Mathlib `IsQuotientCoveringMap.apply_eq_iff_mem_orbit`; `sheet_unique`. -/
theorem injOn_of_sheet {N : Set E} (hN : ∀ g : G, ((g • ·) '' N ∩ N).Nonempty → g = 1) :
    Set.InjOn p N := by
  intro n hn n' hn' h
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h.symm
  exact (sheet_unique hN hn hn' (hg.trans (one_smul G n').symm)).2

/-- **The descended section is flat.** Source: Grothendieck, *Sur quelques points d'algèbre
homologique*, Tôhoku Math. J. 9 (1957), §5.1 (citation not checked against the text); Mathlib
`IsOpenEmbedding.of_continuous_injective_isOpenMap`, `Topology.IsEmbedding.toHomeomorph`;
`transport_fiberEqTransport`. -/
theorem isFlatSection_descent
    (hinv : ∀ (k : Gᵐᵒᵖ) (e : E) (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U),
      ((deckHom L p hp k).hom.app (op U) s).1 ⟨e, he⟩ = s.1 ⟨e, he⟩) :
    L.IsFlatSection U (descent L p hp s) := by
  intro b
  obtain ⟨e, he⟩ := hp.toIsQuotientMap.surjective (b : B)
  have heU : e ∈ (Opens.map (TopCat.ofHom p)).obj U := descent_mem p b.2 he
  obtain ⟨W, hWU, heW, hW⟩ := s.2 ⟨e, heU⟩
  obtain ⟨N₀, hN₀, hN₀d⟩ := hp.disjoint e
  let N₁ : Opens E := W ⊓ ⟨interior N₀, isOpen_interior⟩
  have hN₁ : ∀ g : G, ((g • ·) '' (N₁ : Set E) ∩ N₁).Nonempty → g = 1 := by
    rintro g ⟨y, ⟨n, hn, hny⟩, hy⟩
    exact hN₀d g ⟨y, ⟨n, interior_subset hn.2, hny⟩, interior_subset hy.2⟩
  let f : N₁ → B := fun n ↦ p n
  have hemb : Topology.IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (p.continuous.comp continuous_subtype_val)
      (fun n n' h ↦ Subtype.ext (injOn_of_sheet p hp hN₁ n.2 n'.2 h))
      (hp.isOpenQuotientMap.isOpenMap.comp N₁.isOpen.isOpenMap_subtype_val)
  let V : Opens B := ⟨Set.range f, hemb.isOpen_range⟩
  have hVU : V ≤ U := by
    rintro _ ⟨n, rfl⟩
    exact hWU n.2.1
  refine ⟨V, hVU, ⟨⟨e, heW, mem_interior_iff_mem_nhds.2 hN₀⟩, he⟩, ?_⟩
  intro y z hy hz γ hγ
  let Φ := hemb.toIsEmbedding.toHomeomorph
  let lift : unitInterval → N₁ := fun t ↦ Φ.symm ⟨γ t, hγ t⟩
  have hlift : ∀ t, p (lift t) = γ t := fun t ↦
    congrArg Subtype.val (Φ.apply_symm_apply ⟨γ t, hγ t⟩)
  let γ' : Path ((lift 0 : N₁) : E) (lift 1) :=
    { toFun := fun t ↦ lift t
      continuous_toFun := continuous_subtype_val.comp
        (Φ.symm.continuous.comp (γ.continuous.subtype_mk _))
      source' := rfl
      target' := rfl }
  have key := hW (lift 0) (lift 1) (lift 0).2.1 (lift 1).2.1 γ' (fun t ↦ (lift t).2.1)
  have h0 : p (lift 0) = y := (hlift 0).trans γ.source
  have h1 : p (lift 1) = z := (hlift 1).trans γ.target
  rw [descent_eq L p hp s hinv (hVU hy) (hWU (lift 0).2.1) h0,
    descent_eq L p hp s hinv (hVU hz) (hWU (lift 1).2.1) h1]
  exact (transport_fiberEqTransport L h0 h1 γ (γ'.map p.continuous) (fun t ↦ (hlift t).symm)
    _).trans (congrArg (L.fiberEqTransport h1) key)

/-- **Deck-invariant sections descend.** A section of `p_*(p^*L)` over `U` fixed by every deck
translation is the pullback of a flat section of `L` over `U`. Source: Grothendieck, *Sur quelques
points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.1 (`Γ(B, F) = Γ(E, p^*F)^G` for a free
properly discontinuous action; citation not checked against the text); `isFlatSection_descent`. -/
theorem exists_descent
    (hinv : ∀ (k : Gᵐᵒᵖ) (e : E) (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U),
      ((deckHom L p hp k).hom.app (op U) s).1 ⟨e, he⟩ = s.1 ⟨e, he⟩) :
    ∃ σ : L.flatSections U, ∀ (e : E) (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U),
      σ.1 ⟨p e, he⟩ = s.1 ⟨e, he⟩ :=
  ⟨⟨descent L p hp s, isFlatSection_descent L p hp s hinv⟩, fun e he ↦
    (descent_eq L p hp s hinv he he rfl).trans (fiberEqTransport_rfl L _)⟩

end Descent

/-- **The cocycle sequence is exact at `P`.** `L → p_*(p^*L) → Z` is exact.
Source: Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957),
§5.1 (citation not checked against the text); Mathlib `ShortComplex.exact_iff_epi_kernel_lift`,
`TopCat.Sheaf.isLocallySurjective_iff_epi`; `exists_descent`. -/
theorem coboundarySequence_exact_of_covering :
    (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of B) (C := AddCommGrpCat.{0})
    _).1 ?_
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hxU
  let s := (kernel.ι (coboundaryHom L p hp)).hom.app (op U) t
  have hs0 : (coboundaryHom L p hp).hom.app (op U) s = 0 := by
    have h := congrArg (fun φ ↦ φ.hom.app (op U) t) (kernel.condition (coboundaryHom L p hp))
    exact h
  have hinv : ∀ (k : Gᵐᵒᵖ) (e : E) (he : e ∈ (Opens.map (TopCat.ofHom p)).obj U),
      ((deckHom L p hp k).hom.app (op U) s).1 ⟨e, he⟩ = s.1 ⟨e, he⟩ := by
    intro k e he
    have h1 := congrArg ((kernel.ι (cocycleDiff L p hp)).hom.app (op U)) hs0
    rw [map_zero] at h1
    have h2 : (coboundaryHom L p hp ≫ kernel.ι (cocycleDiff L p hp)).hom.app (op U) s = 0 := h1
    rw [coboundaryHom, kernel.lift_ι] at h2
    have h3 := congrArg ((Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k).hom.app (op U)) h2
    rw [map_zero] at h3
    have h4 : (coboundaryCochain L p hp ≫ Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k).hom.app
        (op U) s = 0 := h3
    rw [coboundaryCochain_π] at h4
    have h5 : ((deckHom L p hp k).hom.app (op U) s).1 ⟨e, he⟩ - s.1 ⟨e, he⟩ = 0 :=
      congrArg (fun r : (sectionSheaf L p).obj.obj (op U) ↦ r.1 ⟨e, he⟩) h4
    exact sub_eq_zero.1 h5
  obtain ⟨σ, hσ⟩ := exists_descent L p hp s hinv
  refine ⟨U, le_rfl, ⟨σ, ?_⟩, hxU⟩
  apply app_injective_of_mono (kernel.ι (coboundaryHom L p hp)) U
  change (kernel.lift _ (L.toAbSheafComapHom p) (comap_coboundaryHom L p hp) ≫
      kernel.ι (coboundaryHom L p hp)).hom.app _ _ =
    (kernel.ι (coboundaryHom L p hp)).hom.app _
      ((kernel (coboundaryHom L p hp)).obj.map (homOfLE (le_refl U)).op t)
  rw [kernel.lift_ι, NatTrans.naturality_apply]
  exact Subtype.ext (funext fun e ↦ hσ e e.2)

end HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle
