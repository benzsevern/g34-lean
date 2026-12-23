module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleDefs

@[expose] public section

/-!
# The coboundary map of a quotient covering is an epimorphism of sheaves

For a quotient covering `p : E → B` by `G` and a rational local system `L` on `B`, the coboundary
map `coboundaryHom : P → Z` from `P = p_*(p^*L)` to the cocycle sheaf is locally surjective, hence
an epimorphism of abelian sheaves.

Route: a section `t` of `Z` over `U` is a family `c_k` of sections of `P` over `U` with
`c (a b) = c a + a · c b`. Near `x ∈ U` take `e₀` over `x` and a neighbourhood `N` of `e₀` moved
off itself by every `g ≠ 1` (`IsQuotientCoveringMap.disjoint`); over `V = p (N ∩ p⁻¹ U)` every
point of `p⁻¹ V` is `g • n` for a unique `g` and `n ∈ N` (`sheet_unique`), and
`s (g • n) = c_{gᵒᵖ} (n)` is a flat section of `p^*L` over `p⁻¹ V` (on the sheet `g • N` it is
a deck translate of `c_{gᵒᵖ}`) with `k · s - s = c_k` on `p⁻¹ V` (`localSection_coboundary`).
Equalities of sections of `Z` reduce to equalities in `P` through injectivity of the kernel
inclusion and of the product projections (`app_injective_of_mono`, `pi_section_ext`).

General topology and sheaf theory only; no G34 term.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

open HodgeLean.Foundations.Program

section Sections

variable {X : TopCat.{0}}

/-- Sections over `U`, as a functor on abelian sheaves.
Source: Mathlib `CategoryTheory.sheafToPresheaf`, `CategoryTheory.evaluation`. -/
abbrev sectionsFunctor (U : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)

/-- A monomorphism of abelian sheaves is injective on sections.
Source: Mathlib `CategoryTheory.Functor.map_mono`, `AddCommGrpCat.mono_iff_injective`. -/
theorem app_injective_of_mono {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (f : F ⟶ F') [Mono f] (U : Opens X) : Function.Injective (f.hom.app (op U)) :=
  (AddCommGrpCat.mono_iff_injective _).1 ((sectionsFunctor U).map_mono f)

/-- Sections of a product of abelian sheaves are determined by their projections.
Source: Mathlib `CategoryTheory.Limits.Concrete.isLimit_ext`, `isLimitOfPreserves`. -/
theorem pi_section_ext {ι : Type} (F : ι → Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U : Opens X) (a b : (∏ᶜ F).obj.obj (op U))
    (h : ∀ k, (Pi.π F k).hom.app (op U) a = (Pi.π F k).hom.app (op U) b) : a = b :=
  Concrete.isLimit_ext (Discrete.functor F ⋙ sectionsFunctor U)
    (isLimitOfPreserves (sectionsFunctor U) (limit.isLimit _)) a b (fun ⟨k⟩ ↦ h k)

end Sections

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)

/-- `fiberEqTransport` along `rfl` is the identity.
Source: Mathlib `CategoryTheory.eqToHom_refl`. -/
theorem fiberEqTransport_rfl {x : B} (v : L.fiber x) : L.fiberEqTransport (rfl : x = x) v = v := by
  rw [d1_LocalSystem.fiberEqTransport, eqToHom_refl, L.functor.map_id]
  rfl

/-- A section that agrees near every point with a flat section is flat.
Source: `d1_LocalSystem.IsFlatSection` (a local condition). -/
theorem isFlatSection_of_locally_eq {E : Type} [TopologicalSpace E] (F : d1_LocalSystem E)
    {U : Opens E} {s : ∀ x : U, F.fiber x}
    (h : ∀ x : U, ∃ (W : Opens E) (hWU : W ≤ U), (x : E) ∈ W ∧ ∃ (U' : Opens E)
      (t : F.flatSections U') (hWU' : W ≤ U'), ∀ y (hy : y ∈ W),
        s ⟨y, hWU hy⟩ = t.1 ⟨y, hWU' hy⟩) :
    F.IsFlatSection U s := by
  intro x
  obtain ⟨W, hWU, hxW, U', t, hWU', heq⟩ := h x
  obtain ⟨W₂, hW₂, hxW₂, ht⟩ := t.2 ⟨x, hWU' hxW⟩
  refine ⟨W ⊓ W₂, inf_le_left.trans hWU, ⟨hxW, hxW₂⟩, fun y z hy hz γ hγ ↦ ?_⟩
  rw [heq y hy.1, heq z hz.1]
  exact ht y z hy.2 hz.2 γ (fun τ ↦ (hγ τ).2)

section Covering

variable {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E] (p : C(E, B))
  (hp : IsQuotientCoveringMap p G)

/-- On a set moved off itself by every `g ≠ 1`, `g • n = g' • n'` forces `g = g'` and `n = n'`.
Source: Mathlib `IsQuotientCoveringMap.disjoint`, `smul_left_cancel_iff`. -/
theorem sheet_unique {N : Set E} (hN : ∀ g : G, ((g • ·) '' N ∩ N).Nonempty → g = 1)
    {n n' : E} (hn : n ∈ N) (hn' : n' ∈ N) {g g' : G} (h : g • n = g' • n') :
    g = g' ∧ n = n' := by
  have h1 : g'⁻¹ * g = 1 := hN _ ⟨n', ⟨n, hn, by show (g'⁻¹ * g) • n = n'; rw [mul_smul, h, inv_smul_smul]⟩, hn'⟩
  have hg : g = g' := (inv_mul_eq_one.1 h1).symm
  subst hg
  exact ⟨rfl, (smul_left_cancel_iff g).1 h⟩

include hp in
/-- Every point over `p N` is `g • n` for some `n ∈ N`.
Source: Mathlib `IsQuotientCoveringMap.apply_eq_iff_mem_orbit`. -/
theorem exists_sheet {N : Set E} {e : E} (he : p e ∈ p '' N) :
    ∃ x : E × G, x.1 ∈ N ∧ x.2 • x.1 = e := by
  obtain ⟨n, hn, hpn⟩ := he
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hpn.symm
  exact ⟨(n, g), hn, hg⟩

/-- The open image `p N` of an open set of `E`.
Source: Mathlib `IsQuotientCoveringMap.isOpenQuotientMap`. -/
def sheetImage (N : Opens E) : Opens B :=
  ⟨p '' N, hp.isOpenQuotientMap.isOpenMap _ N.isOpen⟩

include hp in
/-- The base point of a sheet decomposition.
Source: Mathlib `IsQuotientCoveringMap.map_smul`. -/
theorem sheet_p_eq {N : Set E} {e : E} (x : E × G) (hx : x.2 • x.1 = e) : p x.1 = p e :=
  (hp.map_smul x.2).symm.trans (congrArg p hx)

variable {U : Opens B} (ck : Gᵐᵒᵖ → (sectionSheaf L p).obj.obj (op U)) (N : Opens E)
  (hNU : N ≤ (Opens.map (TopCat.ofHom p)).obj U)

/-- The local preimage section: `s (g • n) = c_{gᵒᵖ} (n)` for `n ∈ N`.
Source: `exists_sheet`. -/
def localSection : ∀ e : (Opens.map (TopCat.ofHom p)).obj (sheetImage p hp N),
    (L.pullback p).fiber e := fun e ↦
  L.fiberEqTransport (sheet_p_eq p hp (N := (N : Set E)) _
      (Classical.choose_spec (exists_sheet p hp (N := (N : Set E)) e.2)).2)
    ((ck (MulOpposite.op (Classical.choose (exists_sheet p hp (N := (N : Set E)) e.2)).2)).1
      ⟨(Classical.choose (exists_sheet p hp (N := (N : Set E)) e.2)).1,
        hNU (Classical.choose_spec (exists_sheet p hp (N := (N : Set E)) e.2)).1⟩)

theorem ck_value_congr {g g' : G} {n n' : E} (hg : g = g') (hn : n = n') {c : B} (h₁ : p n = c)
    (h₂ : p n' = c) (m₁ : n ∈ (Opens.map (TopCat.ofHom p)).obj U)
    (m₂ : n' ∈ (Opens.map (TopCat.ofHom p)).obj U) :
    L.fiberEqTransport h₁ ((ck (MulOpposite.op g)).1 ⟨n, m₁⟩) =
      L.fiberEqTransport h₂ ((ck (MulOpposite.op g')).1 ⟨n', m₂⟩) := by
  subst hg hn
  rfl

/-- The value of `localSection` at `g • n`.
Source: `sheet_unique`. -/
theorem localSection_eq (hN : ∀ g : G, ((g • ·) '' (N : Set E) ∩ N).Nonempty → g = 1)
    {n : E} (hn : n ∈ N) (g : G) {e : E} (he : g • n = e)
    (hev : e ∈ (Opens.map (TopCat.ofHom p)).obj (sheetImage p hp N)) :
    localSection L p hp ck N hNU ⟨e, hev⟩ =
      L.fiberEqTransport (sheet_p_eq p hp (N := (N : Set E)) (n, g) he)
        ((ck (MulOpposite.op g)).1 ⟨n, hNU hn⟩) := by
  have hs := Classical.choose_spec (exists_sheet p hp (N := (N : Set E)) hev)
  obtain ⟨hg, hn'⟩ := sheet_unique hN hs.1 hn (hs.2.trans he.symm)
  exact ck_value_congr L p ck hg hn' _ _ _ _

/-- `localSection` is flat: on the sheet `g • N` it is the deck translate of `c_{gᵒᵖ}`.
Source: `isFlatSection_of_locally_eq`, `isFlatSection_translate`. -/
theorem isFlatSection_localSection
    (hN : ∀ g : G, ((g • ·) '' (N : Set E) ∩ N).Nonempty → g = 1) :
    (L.pullback p).IsFlatSection ((Opens.map (TopCat.ofHom p)).obj (sheetImage p hp N))
      (localSection L p hp ck N hNU) := by
  refine isFlatSection_of_locally_eq (L.pullback p) fun e ↦ ?_
  obtain ⟨x, hx1, hx2⟩ := exists_sheet p hp (N := (N : Set E)) e.2
  let Wg : Opens E := ⟨(x.2⁻¹ • ·) ⁻¹' (N : Set E),
    N.isOpen.preimage (hp.toContinuousConstSMul.continuous_const_smul x.2⁻¹)⟩
  have hWV : Wg ≤ (Opens.map (TopCat.ofHom p)).obj (sheetImage p hp N) :=
    fun y hy ↦ ⟨x.2⁻¹ • y, hy, hp.map_smul x.2⁻¹⟩
  have hWU : Wg ≤ (Opens.map (TopCat.ofHom p)).obj U := by
    intro y hy
    show p y ∈ U
    rw [← hp.map_smul x.2⁻¹ (e := y)]
    exact hNU hy
  have hxe : ((e : E) ∈ Wg) := by
    show x.2⁻¹ • (e : E) ∈ (N : Set E)
    rw [← hx2, inv_smul_smul]
    exact hx1
  refine ⟨Wg, hWV, hxe, _,
    (deckHom L p hp (MulOpposite.op x.2⁻¹)).hom.app (op U) (ck (MulOpposite.op x.2)), hWU,
    fun y hy ↦ ?_⟩
  rw [localSection_eq L p hp ck N hNU hN (n := x.2⁻¹ • y) hy x.2 (smul_inv_smul x.2 y)]
  exact fiberEqTransport_section_congr L p (ck (MulOpposite.op x.2)).1 _ _ rfl _ _

/-- The flat section `localSection` of `P` over `p N`.
Source: `isFlatSection_localSection`. -/
def localFlat (hN : ∀ g : G, ((g • ·) '' (N : Set E) ∩ N).Nonempty → g = 1) :
    (sectionSheaf L p).obj.obj (op (sheetImage p hp N)) :=
  ⟨localSection L p hp ck N hNU, isFlatSection_localSection L p hp ck N hNU hN⟩

/-- **The local section is a preimage under the coboundary.** If `c` satisfies the cocycle
identity, then `k · s - s = c_k` at every point of `p⁻¹ (p N)`.
Source: Brown, *Cohomology of Groups*, GTM 87 (1982), §III.5, Prop. 5.2 (Shapiro's lemma for a
coinduced module; citation not checked against the text); `localSection_eq`. -/
theorem localSection_coboundary
    (hN : ∀ g : G, ((g • ·) '' (N : Set E) ∩ N).Nonempty → g = 1)
    (hc : ∀ a b : Gᵐᵒᵖ, ck (a * b) - ck a - (deckHom L p hp a).hom.app (op U) (ck b) = 0)
    (k : Gᵐᵒᵖ) {n : E} (hn : n ∈ N) (g : G) {e : E} (he : g • n = e)
    (hev : e ∈ (Opens.map (TopCat.ofHom p)).obj (sheetImage p hp N))
    (heU : e ∈ (Opens.map (TopCat.ofHom p)).obj U) :
    ((deckHom L p hp k).hom.app (op (sheetImage p hp N)) (localFlat L p hp ck N hNU hN)).1
        ⟨e, hev⟩ - (localFlat L p hp ck N hNU hN).1 ⟨e, hev⟩ =
      (ck k).1 ⟨e, heU⟩ := by
  have hke' : (k.unop * g) • n = k.unop • e := by rw [mul_smul, he]
  have hke : k.unop • e ∈ (Opens.map (TopCat.ofHom p)).obj (sheetImage p hp N) := by
    show p (k.unop • e) ∈ p '' (N : Set E)
    rw [hp.map_smul]
    exact hev
  have hop : MulOpposite.op (k.unop * g) = MulOpposite.op g * k := by
    rw [MulOpposite.op_mul, MulOpposite.op_unop]
  have h1 : ((deckHom L p hp k).hom.app (op (sheetImage p hp N))
      (localFlat L p hp ck N hNU hN)).1 ⟨e, hev⟩ =
        L.fiberEqTransport ((sheet_p_eq p hp (N := (N : Set E)) (n, k.unop * g) hke').trans
          (hp.map_smul k.unop (e := e))) ((ck (MulOpposite.op g * k)).1 ⟨n, hNU hn⟩) := by
    refine (rfl : _ = L.fiberEqTransport (hp.map_smul k.unop (e := e))
      (localSection L p hp ck N hNU ⟨k.unop • e, hke⟩)).trans ?_
    rw [localSection_eq L p hp ck N hNU hN hn _ hke']
    refine (fiberEqTransport_trans L _ _ _).trans ?_
    rw [hop]
  have h2 : (localFlat L p hp ck N hNU hN).1 ⟨e, hev⟩ =
      L.fiberEqTransport (sheet_p_eq p hp (N := (N : Set E)) (n, g) he)
        ((ck (MulOpposite.op g)).1 ⟨n, hNU hn⟩) :=
    localSection_eq L p hp ck N hNU hN hn g he hev
  have hc' : (ck (MulOpposite.op g * k)).1 ⟨n, hNU hn⟩ - (ck (MulOpposite.op g)).1 ⟨n, hNU hn⟩ -
      ((deckHom L p hp (MulOpposite.op g)).hom.app (op U) (ck k)).1 ⟨n, hNU hn⟩ = 0 :=
    congrArg (fun s : (sectionSheaf L p).obj.obj (op U) ↦ s.1 ⟨n, hNU hn⟩)
      (hc (MulOpposite.op g) k)
  have hc'' : (ck (MulOpposite.op g * k)).1 ⟨n, hNU hn⟩ =
      ((deckHom L p hp (MulOpposite.op g)).hom.app (op U) (ck k)).1 ⟨n, hNU hn⟩ +
        (ck (MulOpposite.op g)).1 ⟨n, hNU hn⟩ := by
    rw [← sub_eq_zero, ← sub_sub, sub_right_comm]
    exact hc'
  rw [sub_eq_iff_eq_add, h1, h2, hc'']
  refine (map_add (L.fiberEqTransport _) _ _).trans ?_
  congr 1
  exact (fiberEqTransport_trans L _ _ _).trans
    ((fiberEqTransport_section_congr L p (ck k).1 _ heU he _ rfl).trans
      (fiberEqTransport_rfl L _))

end Covering

/-- **The coboundary map `P → Z` is an epimorphism of abelian sheaves.** Source: Grothendieck, *Sur
quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.2 (citation not checked against
the text); Brown, *Cohomology of Groups*, GTM 87 (1982), §III.5, Prop. 5.2 (citation not checked
against the text); Mathlib `TopCat.Sheaf.isLocallySurjective_iff_epi`; `localSection_coboundary`. -/
theorem coboundaryHom_epi_of_covering {E : Type} [TopologicalSpace E] {G : Type} [Group G]
    [MulAction G E] (p : C(E, B)) (hp : IsQuotientCoveringMap p G) :
    Epi (coboundaryHom L p hp) := by
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of B) (C := AddCommGrpCat.{0})
    (coboundaryHom L p hp)).1 ?_
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hxU
  let c := (kernel.ι (cocycleDiff L p hp)).hom.app (op U) t
  let ck : Gᵐᵒᵖ → (sectionSheaf L p).obj.obj (op U) := fun k ↦
    (Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k).hom.app (op U) c
  have hd : (cocycleDiff L p hp).hom.app (op U) c = 0 := by
    have h := congrArg (fun φ ↦ φ.hom.app (op U) t) (kernel.condition (cocycleDiff L p hp))
    exact h
  have hc : ∀ a b : Gᵐᵒᵖ, ck (a * b) - ck a - (deckHom L p hp a).hom.app (op U) (ck b) = 0 := by
    intro a b
    have h1 := congrArg
      ((Pi.π (fun _ : Gᵐᵒᵖ × Gᵐᵒᵖ ↦ sectionSheaf L p) (a, b)).hom.app (op U)) hd
    rw [map_zero] at h1
    have h2 : (cocycleDiff L p hp ≫ Pi.π (fun _ : Gᵐᵒᵖ × Gᵐᵒᵖ ↦ sectionSheaf L p) (a, b)).hom.app
        (op U) c = 0 := h1
    rw [cocycleDiff_π] at h2
    exact h2
  obtain ⟨e₀, he₀⟩ := hp.toIsQuotientMap.surjective x
  obtain ⟨N₀, hN₀, hN₀d⟩ := hp.disjoint e₀
  let N : Opens E := ⟨interior N₀ ∩ p ⁻¹' U, isOpen_interior.inter (U.isOpen.preimage p.continuous)⟩
  have hNU : N ≤ (Opens.map (TopCat.ofHom p)).obj U := fun _ h ↦ h.2
  have hN : ∀ g : G, ((g • ·) '' (N : Set E) ∩ N).Nonempty → g = 1 := by
    rintro g ⟨y, ⟨n, hn, hny⟩, hy⟩
    exact hN₀d g ⟨y, ⟨n, interior_subset hn.1, hny⟩, interior_subset hy.1⟩
  have hVU : sheetImage p hp N ≤ U := by
    rintro y ⟨n, hn, rfl⟩
    exact hn.2
  have hxV : x ∈ sheetImage p hp N :=
    ⟨e₀, ⟨mem_interior_iff_mem_nhds.2 hN₀, show p e₀ ∈ U from he₀ ▸ hxU⟩, he₀⟩
  refine ⟨sheetImage p hp N, hVU, ⟨localFlat L p hp ck N hNU hN, ?_⟩, hxV⟩
  apply app_injective_of_mono (kernel.ι (cocycleDiff L p hp)) (sheetImage p hp N)
  change (coboundaryHom L p hp ≫ kernel.ι (cocycleDiff L p hp)).hom.app _ _ =
    (kernel.ι (cocycleDiff L p hp)).hom.app _
      ((cocycleSheaf L p hp).obj.map (homOfLE hVU).op t)
  rw [coboundaryHom, kernel.lift_ι, NatTrans.naturality_apply]
  refine pi_section_ext _ _ _ _ fun k ↦ ?_
  change (coboundaryCochain L p hp ≫ Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k).hom.app _ _ =
    (Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k).hom.app _
      ((cochainOne (G := G) L p).obj.map (homOfLE hVU).op c)
  rw [coboundaryCochain_π, NatTrans.naturality_apply]
  refine Subtype.ext (funext fun e ↦ ?_)
  obtain ⟨y, hy1, hy2⟩ := exists_sheet p hp (N := (N : Set E)) e.2
  exact localSection_coboundary L p hp ck N hNU hN hc k hy1 y.2 hy2 e.2 (hVU e.2)

end HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle
