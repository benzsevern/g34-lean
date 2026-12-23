module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayDefs

@[expose] public section

/-!
# Translation of sections along a map over the base (cocycle sheaf of a covering, definitions)

For a rational local system `L` on `B`, a continuous `p : E → B` and a continuous self-map
`h : E → E` over `B` (`p ∘ h = p`), translation `s ↦ (x ↦ s (h x))` (read in `L_{p x}` through
`p (h x) = p x`) is an endomorphism of the abelian sheaf `p_*(p^*L)` on `B`.
For a quotient covering by `G` and `h = (g • ·)` this is the deck action on sections over
`p⁻¹ U`; on global sections it is the coefficient action of `IsDeckSectionCoefficient`.

* `CoveringCocycle.transport_fiberEqTransport`: transport along two pointwise equal paths with
  equal endpoints commutes with `fiberEqTransport`.
* `CoveringCocycle.isFlatSection_translate`: translation preserves flatness.
* `CoveringCocycle.translateHom`: the translation endomorphism of `p_*(p^*L)`.

General topology only; no G34 term.
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

open HodgeLean.Foundations.Program

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)

/-- Transport along two pointwise equal paths with equal endpoints commutes with the
identification of fibres at equal points.
Source: Mathlib `CategoryTheory.eqToHom_refl`, `Path.ext`; Deligne, LNM 163 (1970), ch. I, §1
(local systems as functors on the fundamental groupoid; citation not checked against the text). -/
theorem transport_fiberEqTransport {a a' b b' : B} (ha : a' = a) (hb : b' = b) (α : Path a b)
    (β : Path a' b') (hαβ : ∀ t, α t = β t) (v : L.fiber a') :
    L.transport (Path.Homotopic.Quotient.mk α) (L.fiberEqTransport ha v) =
      L.fiberEqTransport hb (L.transport (Path.Homotopic.Quotient.mk β) v) := by
  subst ha hb
  have hab : α = β := Path.ext (funext hαβ)
  subst hab
  simp only [d1_LocalSystem.fiberEqTransport, eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- Translation along a continuous self-map `h` of `E` over `B` preserves flat sections of
`p^*L` over `p⁻¹ U`.
Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.3 (inverse
image of sections; citation not checked against the text); `d1_LocalSystem.isFlatSection_comap`. -/
theorem isFlatSection_translate {E : Type} [TopologicalSpace E] (p : C(E, B)) (h : C(E, E))
    (hh : ∀ x, p (h x) = p x) (U : Opens B)
    (s : (L.pullback p).flatSections ((Opens.map (TopCat.ofHom p)).obj U)) :
    (L.pullback p).IsFlatSection ((Opens.map (TopCat.ofHom p)).obj U)
      (fun x ↦ L.fiberEqTransport (hh x)
        (s.1 ⟨h x, show p (h x) ∈ U from (hh x).symm ▸ x.2⟩)) := by
  intro x
  obtain ⟨W, hWU, hxW, hW⟩ := s.2 ⟨h x, show p (h x) ∈ U from (hh x).symm ▸ x.2⟩
  refine ⟨⟨h ⁻¹' W, W.isOpen.preimage h.continuous⟩,
    fun y hy ↦ show p y ∈ U from (hh y) ▸ hWU hy, hxW, ?_⟩
  intro y z hy hz γ hγ
  have key := hW (h y) (h z) hy hz (γ.map h.continuous) (fun t ↦ hγ t)
  exact (transport_fiberEqTransport L (hh y) (hh z) (γ.map p.continuous)
    ((γ.map h.continuous).map p.continuous) (fun t ↦ (hh (γ t)).symm) _).trans
      (congrArg (L.fiberEqTransport (hh z)) key)

/-- **Translation of sections along a map over the base.** For `p : E → B` and a continuous
`h : E → E` with `p ∘ h = p`, the endomorphism `s ↦ (x ↦ s (h x))` of the abelian sheaf `p_*(p^*L)`
on `B` (values read in `L_{p x}` through `p (h x) = p x`). Source: Grothendieck, *Sur quelques
points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.2 (the action of the group of a Galois
covering on `p_*(p^*F)`; citation not checked against the text); `isFlatSection_translate`. -/
def translateHom {E : Type} [TopologicalSpace E] (p : C(E, B)) (h : C(E, E))
    (hh : ∀ x, p (h x) = p x) :
    (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom p)).obj (L.pullback p).toAbSheaf ⟶
      (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom p)).obj (L.pullback p).toAbSheaf :=
  ObjectProperty.homMk
    { app := fun U ↦ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).map (ModuleCat.ofHom
        { toFun := fun s ↦ ⟨fun x ↦ L.fiberEqTransport (hh x)
              (s.1 ⟨h x, show p (h x) ∈ U.unop from (hh x).symm ▸ x.2⟩),
            isFlatSection_translate L p h hh U.unop s⟩
          map_add' := fun s t ↦ Subtype.ext (funext fun x ↦ map_add _ _ _)
          map_smul' := fun c s ↦ Subtype.ext (funext fun x ↦ map_smul _ _ _) })
      naturality := fun _ _ _ ↦ rfl }

example {E : Type} [TopologicalSpace E] (p : C(E, B)) (h : C(E, E)) (hh : ∀ x, p (h x) = p x)
    (U : Opens B) (s : (L.pullback p).flatSections ((Opens.map (TopCat.ofHom p)).obj U))
    (x : (Opens.map (TopCat.ofHom p)).obj U) :
    ((translateHom L p h hh).hom.app (Opposite.op U) s).1 x =
      L.fiberEqTransport (hh x) (s.1 ⟨h x, show p (h x) ∈ U from (hh x).symm ▸ x.2⟩) := rfl

/-- Two endomorphisms of `p_*(p^*L)` agree when they agree on every value of every section.
Source: Mathlib `ObjectProperty.hom_ext`, `NatTrans.ext`, `AddCommGrpCat.ext`. -/
theorem pushforward_hom_ext {E : Type} [TopologicalSpace E] (p : C(E, B))
    {f g : (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom p)).obj (L.pullback p).toAbSheaf ⟶
      (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom p)).obj (L.pullback p).toAbSheaf}
    (h : ∀ (U : (Opens B)ᵒᵖ) (s : (L.pullback p).flatSections ((Opens.map (TopCat.ofHom p)).obj U.unop))
      (x : (Opens.map (TopCat.ofHom p)).obj U.unop), (f.hom.app U s).1 x = (g.hom.app U s).1 x) :
    f = g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun s ↦
    Subtype.ext (funext (h U s))))

/-- Values of a section of `p^*L` at two equal points agree after `fiberEqTransport`.
Source: Mathlib `Subtype.ext`; `fiberEqTransport`. -/
theorem fiberEqTransport_section_congr {E : Type} [TopologicalSpace E] (p : C(E, B))
    {V : Opens E} (s : ∀ x : V, (L.pullback p).fiber x) {y y' : E} (hyV : y ∈ V)
    (hy'V : y' ∈ V) (hyy : y = y') {c : B} (hq : p y = c) (hq' : p y' = c) :
    L.fiberEqTransport hq (s ⟨y, hyV⟩) = L.fiberEqTransport hq' (s ⟨y', hy'V⟩) := by
  subst hyy
  rfl

/-- `fiberEqTransport` is compatible with composition.
Source: Mathlib `CategoryTheory.eqToHom_trans`, `Functor.map_comp`. -/
theorem fiberEqTransport_trans {a b c : B} (h₁ : a = b) (h₂ : b = c) (v : L.fiber a) :
    L.fiberEqTransport h₂ (L.fiberEqTransport h₁ v) = L.fiberEqTransport (h₁.trans h₂) v := by
  subst h₁ h₂
  simp only [d1_LocalSystem.fiberEqTransport, eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- Values of a section of `L` at two equal points agree after `fiberEqTransport`.
Source: `fiberEqTransport`; Mathlib `eqToHom_refl`. -/
theorem fiberEqTransport_base_section {U : Opens B} (s : ∀ x : U, L.fiber x) {a b : B}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a = b) :
    L.fiberEqTransport hab (s ⟨a, ha⟩) = s ⟨b, hb⟩ := by
  subst hab
  simp only [d1_LocalSystem.fiberEqTransport, eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- Two morphisms `L → p_*(p^*L)` agree when they agree on every value of every section.
Source: Mathlib `ObjectProperty.hom_ext`, `NatTrans.ext`, `AddCommGrpCat.ext`. -/
theorem comap_hom_ext {E : Type} [TopologicalSpace E] (p : C(E, B))
    {f g : L.toAbSheaf ⟶
      (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom p)).obj (L.pullback p).toAbSheaf}
    (h : ∀ (U : (Opens B)ᵒᵖ) (s : L.flatSections U.unop)
      (x : (Opens.map (TopCat.ofHom p)).obj U.unop), (f.hom.app U s).1 x = (g.hom.app U s).1 x) :
    f = g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun s ↦
    Subtype.ext (funext (h U s))))

section Covering

variable {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E] (p : C(E, B))
  (hp : IsQuotientCoveringMap p G)

/-- The abelian sheaf `P = p_*(p^*L)` on `B` of sections of `p^*L` over preimages.
Source: Mathlib `TopCat.Sheaf.pushforward`; `d1_LocalSystem.toAbSheaf`. -/
abbrev sectionSheaf : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0} :=
  (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom p)).obj (L.pullback p).toAbSheaf

/-- The deck action of `k ∈ Gᵐᵒᵖ` on `P = p_*(p^*L)`: `s ↦ (x ↦ s (k.unop • x))`; on global sections
it is the action of `IsDeckSectionCoefficient`. Source: Grothendieck, Tôhoku Math. J. 9 (1957), §5.2
(citation not checked against the text); `translateHom`. -/
def deckHom (k : Gᵐᵒᵖ) : sectionSheaf L p ⟶ sectionSheaf L p :=
  translateHom L p ⟨(k.unop • ·), hp.toContinuousConstSMul.continuous_const_smul k.unop⟩
    (fun _ ↦ hp.map_smul k.unop)

/-- The deck action is an action of `Gᵐᵒᵖ`: `deckHom (k₁ * k₂) = deckHom k₂ ≫ deckHom k₁`.
Source: Mathlib `mul_smul`; `fiberEqTransport_trans`. -/
theorem deckHom_mul (k₁ k₂ : Gᵐᵒᵖ) :
    deckHom L p hp (k₁ * k₂) = deckHom L p hp k₂ ≫ deckHom L p hp k₁ := by
  refine pushforward_hom_ext L p fun U s x ↦ ?_
  exact (fiberEqTransport_section_congr L p s.1 _ _
    (by simp only [ContinuousMap.coe_mk, MulOpposite.unop_mul, mul_smul]) _ _).trans (fiberEqTransport_trans L _ _ _).symm

/-- The sheaf of `Gᵐᵒᵖ`-cochains of degree one with values in `P`: `∏_{k} P`. Source: Brown,
*Cohomology of Groups*, GTM 87 (1982), §III.1 (inhomogeneous cochains; citation not checked against
the text); Mathlib `CategoryTheory.Limits.piObj`. -/
abbrev cochainOne : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0} :=
  ∏ᶜ fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p

/-- The sheaf of degree-two cochains `∏_{(k₁, k₂)} P`.
Source: Brown, GTM 87 (1982), §III.1 (citation not checked against the text). -/
abbrev cochainTwo : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0} :=
  ∏ᶜ fun _ : Gᵐᵒᵖ × Gᵐᵒᵖ ↦ sectionSheaf L p

/-- The cocycle differential `(d f)(k₁, k₂) = f (k₁ k₂) - f k₁ - k₁ · f k₂` (Mathlib's convention
`f (k₁ * k₂) = ρ k₁ (f k₂) + f k₁` for one-cocycles). Source: Brown, GTM 87 (1982), §III.1 (citation
not checked against the text); Mathlib `groupCohomology.cocycles₁`. -/
def cocycleDiff : cochainOne (G := G) L p ⟶ cochainTwo (G := G) L p :=
  Limits.Pi.lift fun kk ↦ Limits.Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) (kk.1 * kk.2) -
    Limits.Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) kk.1 -
    Limits.Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) kk.2 ≫ deckHom L p hp kk.1

/-- The components of `cocycleDiff`.
Source: Mathlib `CategoryTheory.Limits.Pi.lift_comp_π`. -/
theorem cocycleDiff_π (kk : Gᵐᵒᵖ × Gᵐᵒᵖ) :
    cocycleDiff L p hp ≫ Limits.Pi.π (fun _ : Gᵐᵒᵖ × Gᵐᵒᵖ ↦ sectionSheaf L p) kk =
      Limits.Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) (kk.1 * kk.2) -
        Limits.Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) kk.1 -
        Limits.Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) kk.2 ≫ deckHom L p hp kk.1 :=
  Limits.Pi.lift_comp_π _ _

/-- The coboundary cochain `t ↦ (k ↦ k · t - t)` as a morphism `P → ∏_k P`.
Source: Brown, GTM 87 (1982), §III.1 (citation not checked against the text). -/
def coboundaryCochain : sectionSheaf L p ⟶ cochainOne (G := G) L p :=
  Limits.Pi.lift fun k ↦ deckHom L p hp k - 𝟙 _

/-- The components of `coboundaryCochain`.
Source: Mathlib `CategoryTheory.Limits.Pi.lift_comp_π`. -/
theorem coboundaryCochain_π (k : Gᵐᵒᵖ) :
    coboundaryCochain L p hp ≫ Limits.Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k =
      deckHom L p hp k - 𝟙 _ :=
  Limits.Pi.lift_comp_π _ _

/-- A coboundary is a cocycle.
Source: Brown, GTM 87 (1982), §III.1 (citation not checked against the text); `deckHom_mul`. -/
theorem coboundaryCochain_cocycleDiff :
    coboundaryCochain L p hp ≫ cocycleDiff L p hp = 0 := by
  refine Limits.Pi.hom_ext _ _ fun kk ↦ ?_
  rw [Limits.zero_comp, Category.assoc, cocycleDiff_π, Preadditive.comp_sub,
    Preadditive.comp_sub, coboundaryCochain_π, coboundaryCochain_π, ← Category.assoc,
    coboundaryCochain_π, Preadditive.sub_comp, Category.id_comp, deckHom_mul]
  abel

/-- **The cocycle sheaf of a quotient covering**: the kernel of `cocycleDiff`; its sections over `U`
are the one-cocycles of `Gᵐᵒᵖ` with values in sections of `p^*L` over `p⁻¹ U`. Source: Grothendieck,
Tôhoku Math. J. 9 (1957), §5.2 (citation not checked against the text); Brown, GTM 87 (1982), §III.1
(citation not checked against the text). -/
abbrev cocycleSheaf : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0} :=
  Limits.kernel (cocycleDiff L p hp)

/-- **The coboundary map** `P → Z`, `t ↦ (k ↦ k · t - t)`. Source: Brown, GTM 87 (1982), §III.1
(citation not checked against the text); `coboundaryCochain_cocycleDiff`. -/
def coboundaryHom : sectionSheaf L p ⟶ cocycleSheaf L p hp :=
  Limits.kernel.lift _ (coboundaryCochain L p hp) (coboundaryCochain_cocycleDiff L p hp)

/-- Pulled-back sections are deck invariant: `toAbSheafComapHom p ≫ deckHom k = toAbSheafComapHom p`.
Source: `fiberEqTransport_base_section`. -/
theorem comap_deckHom (k : Gᵐᵒᵖ) :
    L.toAbSheafComapHom p ≫ deckHom L p hp k = L.toAbSheafComapHom p :=
  comap_hom_ext L p fun _ s x ↦
    fiberEqTransport_base_section L s.1 _ _ (hp.map_smul k.unop)

/-- The composite `L → P → Z` vanishes: pulled-back sections are deck invariant.
Source: `comap_deckHom`. -/
theorem comap_coboundaryHom : L.toAbSheafComapHom p ≫ coboundaryHom L p hp = 0 := by
  refine (cancel_mono (Limits.kernel.ι (cocycleDiff L p hp))).1 ?_
  rw [Category.assoc, coboundaryHom, Limits.kernel.lift_ι, Limits.zero_comp]
  refine Limits.Pi.hom_ext _ _ fun k ↦ ?_
  rw [Category.assoc, coboundaryCochain_π, Preadditive.comp_sub, Category.comp_id,
    comap_deckHom, sub_self, Limits.zero_comp]

end Covering

end HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle
