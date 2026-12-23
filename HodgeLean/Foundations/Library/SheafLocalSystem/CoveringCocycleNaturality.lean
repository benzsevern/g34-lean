module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

@[expose] public section

/-!
# Naturality of the inflation map of a quotient covering

For quotient coverings `p : E → B` by `G` and `p' : E' → B'` by `G'`, a map `f : B' → B`, a lift
`fLift : E' → E` over `f` equivariant along `σ : G' →* G`, and coefficient modules related by a
map `τ` that is pullback of sections along `fLift`, the inflation maps of `CoveringCocycle`
commute with `groupCohomology.map σᵒᵖ τ` and `sheafH1Comap f`.

Route: pulling sections back along `fLift` is a morphism `liftHom : P → f_* P'`; its adjoint
`liftAdj : f⁻¹ P → P'` intertwines the deck actions (`liftAdj_deckHom`), so it induces
`cocycleAdj : f⁻¹ Z → Z'` on the cocycle sheaves, and the three maps form a morphism from the
inverse image of `0 → L → P → Z → 0` to `0 → f^*L → P' → Z' → 0`. Mathlib's
`ShortComplex.ShortExact.extClass_naturality` turns this into naturality of the connecting maps,
and on global sections of the cocycle sheaves the composite is the cocycle map
(`pullback_secEquiv_symm_sectionOf`, through `constantSheafIsoPullback_unit`).

* `CoveringCocycle.secEquiv_symm_pullback`: global sections and `ℤ_{X} ≅ f⁻¹ ℤ_Y`.
* `CoveringCocycle.liftHom`, `liftHom_deckHom`, `comap_liftHom`.
* `CoveringCocycle.inflation_naturality_of_lift`: the naturality square.

General topology, sheaf cohomology and group cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Abelian
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

open HodgeLean.Foundations.Program

/-- `secEquiv` through the constant-sheaf adjunction.
Source: Mathlib `CategoryTheory.Sheaf.H.equiv₀`, `Abelian.Ext.addEquiv₀`. -/
theorem secEquiv_apply {B : Type} [TopologicalSpace B]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0})
    (c : constZ B ⟶ F) :
    secEquiv F c = AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0}
        isTerminalTop).homEquiv _ _ c) := by
  change (Sheaf.H.equiv₀ F isTerminalTop) (Ext.addEquiv₀.symm c) = _
  rw [Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, AddEquiv.trans_apply]
  rfl

/-- **Global sections and the inverse image of the constant sheaf.** For `f : X → Y`, an abelian
sheaf `G` on `X` and `t ∈ G(X)`, the morphism `ℤ_X ≅ f⁻¹ ℤ_Y → G` adjoint to the morphism
`ℤ_Y → f_* G` with global section `t` has global section `t`.
Source: F1 `TopCat.SheafCohomology.constantSheafIsoPullback_unit`; Mathlib
`CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem secEquiv_symm_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (G : Sheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0})
    (t : G.obj.obj (Opposite.op ⊤)) :
    (TopCat.SheafCohomology.constantSheafIsoPullback (TopCat.ofHom f)).hom.app
        (AddCommGrpCat.of (ULift ℤ)) ≫
      ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm
        ((secEquiv ((TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).obj G)).symm t) =
      (secEquiv G).symm t := by
  set g := (secEquiv ((TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).obj G)).symm t
  have key : (constantSheafAdj (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}
        isTerminalTop).homEquiv _ _
        ((TopCat.SheafCohomology.constantSheafIsoPullback (TopCat.ofHom f)).hom.app
          (AddCommGrpCat.of (ULift ℤ)) ≫
          ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm g) =
      (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}
        isTerminalTop).homEquiv _ _ g := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
      ← Category.assoc, TopCat.SheafCohomology.constantSheafIsoPullback_unit]
    conv_rhs => rw [← ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _
      ).apply_symm_apply g, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp]
    exact Category.assoc _ _ _
  apply (secEquiv G).injective
  rw [AddEquiv.apply_symm_apply, secEquiv_apply, key]
  have h2 := (secEquiv ((TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).obj G)
    ).apply_symm_apply t
  rw [secEquiv_apply] at h2
  exact h2

section Lift

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)

/-- `fiberEqTransport` of a pulled-back local system.
Source: Mathlib `CategoryTheory.eqToHom_refl`; `d1_LocalSystem.fiberEqTransport`. -/
theorem pullback_fiberEqTransport {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x y : B'}
    (h : x = y) (v : L.fiber (f x)) :
    (L.pullback f).fiberEqTransport h v = L.fiberEqTransport (congrArg f h) v := by
  subst h
  have h1 : (L.pullback f).fiberEqTransport (rfl : x = x) v = v := by
    rw [d1_LocalSystem.fiberEqTransport, eqToHom_refl, (L.pullback f).functor.map_id]
    rfl
  have h2 : L.fiberEqTransport (congrArg f (rfl : x = x)) v = v := by
    rw [d1_LocalSystem.fiberEqTransport, eqToHom_refl, L.functor.map_id]
    rfl
  rw [h1, h2]

variable {E B' E' : Type} [TopologicalSpace E] [TopologicalSpace B'] [TopologicalSpace E']
  (p : C(E, B)) (f : C(B', B)) (p' : C(E', B')) (fLift : C(E', E))
  (hfLift : ∀ y, p (fLift y) = f (p' y))

/-- Pulling back along a lift `fLift : E' → E` of `f` preserves flat sections. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.3 (inverse image of sections;
citation not checked against the text); `CoveringCocycle.isFlatSection_translate`. -/
theorem isFlatSection_lift (U : Opens B)
    (s : (L.pullback p).flatSections ((Opens.map (TopCat.ofHom p)).obj U)) :
    ((L.pullback f).pullback p').IsFlatSection
      ((Opens.map (TopCat.ofHom p')).obj ((Opens.map (TopCat.ofHom f)).obj U))
      (fun y ↦ L.fiberEqTransport (hfLift y)
        (s.1 ⟨fLift y, show p (fLift y) ∈ U from (hfLift y).symm ▸ y.2⟩)) := by
  intro x
  obtain ⟨W, hWU, hxW, hW⟩ := s.2 ⟨fLift x, show p (fLift x) ∈ U from (hfLift x).symm ▸ x.2⟩
  refine ⟨⟨fLift ⁻¹' W, W.isOpen.preimage fLift.continuous⟩,
    fun y hy ↦ show f (p' y) ∈ U from (hfLift y) ▸ hWU hy, hxW, ?_⟩
  intro y z hy hz γ hγ
  have key := hW (fLift y) (fLift z) hy hz (γ.map fLift.continuous) (fun t ↦ hγ t)
  exact (transport_fiberEqTransport L (hfLift y) (hfLift z)
    ((γ.map p'.continuous).map f.continuous) ((γ.map fLift.continuous).map p.continuous)
    (fun t ↦ (hfLift (γ t)).symm) _).trans (congrArg (L.fiberEqTransport (hfLift z)) key)

/-- **Pullback of sections along a lift.** For `fLift : E' → E` over `f : B' → B`, the morphism
`P = p_*(p^*L) → f_* P'`, `P' = p'_*(p'^*(f^*L))`, sending `s` to `y ↦ s (fLift y)` (read in
`L_{f (p' y)}`). Source: Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J.
9 (1957), §5.2 (functoriality in equivariant maps; citation not checked against the text);
`isFlatSection_lift`. -/
def liftHom : sectionSheaf L p ⟶
    (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).obj
      (sectionSheaf (L.pullback f) p') :=
  ObjectProperty.homMk
    { app := fun U ↦ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).map (ModuleCat.ofHom
        { toFun := fun s ↦ ⟨fun y ↦ L.fiberEqTransport (hfLift y)
              (s.1 ⟨fLift y, show p (fLift y) ∈ U.unop from (hfLift y).symm ▸ y.2⟩),
            isFlatSection_lift L p f p' fLift hfLift U.unop s⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _) })
      naturality := fun _ _ _ ↦ rfl }

/-- Pulled-back sections pull back: `L → P → f_* P'` is `L → f_*(f^*L) → f_* P'`.
Source: `fiberEqTransport_base_section`. -/
theorem comap_liftHom :
    L.toAbSheafComapHom p ≫ liftHom L p f p' fLift hfLift =
      L.toAbSheafComapHom f ≫ (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).map
        ((L.pullback f).toAbSheafComapHom p') :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.ext fun s ↦
    Subtype.ext (funext fun y ↦ fiberEqTransport_base_section L s.1 _ _ (hfLift y))))

/-- The adjoint `f⁻¹ P → P'` of `liftHom`.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction`; `liftHom`. -/
def liftAdj : (sheafPullback (TopCat.ofHom f)).obj (sectionSheaf L p) ⟶
    sectionSheaf (L.pullback f) p' :=
  ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm
    (liftHom L p f p' fLift hfLift)

/-- The adjoint of `comap_liftHom`.
Source: Mathlib `CategoryTheory.Adjunction.homEquiv_naturality_left_symm`,
`homEquiv_naturality_right_symm`; `comap_liftHom`. -/
theorem comap_liftAdj :
    (sheafPullback (TopCat.ofHom f)).map (L.toAbSheafComapHom p) ≫ liftAdj L p f p' fLift hfLift =
      ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm
        (L.toAbSheafComapHom f) ≫ (L.pullback f).toAbSheafComapHom p' := by
  rw [liftAdj, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm, comap_liftHom]

section Deck

variable {G G' : Type} [Group G] [MulAction G E] [Group G'] [MulAction G' E']
  (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G') (σ : G' →* G)

/-- Pullback of sections along an equivariant lift intertwines the deck actions.
Source: `fiberEqTransport_section_congr`, `fiberEqTransport_trans`. -/
theorem liftHom_deckHom (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y)
    (k : G'ᵐᵒᵖ) :
    liftHom L p f p' fLift hfLift ≫
        (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).map
          (deckHom (L.pullback f) p' hp' k) =
      deckHom L p hp (MonoidHom.op σ k) ≫ liftHom L p f p' fLift hfLift :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.ext fun s ↦
    Subtype.ext (funext fun y ↦
      ((pullback_fiberEqTransport L f _ _).trans (fiberEqTransport_trans L _ _ _)).trans
        ((fiberEqTransport_section_congr L p s.1 _ _ (hσ k.unop y.1) _ _).trans
          (fiberEqTransport_trans L _ _ _).symm))))

/-- The adjoint of `liftHom_deckHom`.
Source: Mathlib `CategoryTheory.Adjunction.homEquiv_naturality_left_symm`,
`homEquiv_naturality_right_symm`; `liftHom_deckHom`. -/
theorem liftAdj_deckHom (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y)
    (k : G'ᵐᵒᵖ) :
    (sheafPullback (TopCat.ofHom f)).map (deckHom L p hp (MonoidHom.op σ k)) ≫
        liftAdj L p f p' fLift hfLift =
      liftAdj L p f p' fLift hfLift ≫ deckHom (L.pullback f) p' hp' k := by
  rw [liftAdj, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm, liftHom_deckHom L p f p' fLift hfLift hp hp' σ hσ]

/-- The components of the cocycle sheaf satisfy the cocycle identity.
Source: Mathlib `CategoryTheory.Limits.kernel.condition`; `cocycleDiff_π`. -/
theorem kernel_ι_cocycle (a b : Gᵐᵒᵖ) :
    kernel.ι (cocycleDiff L p hp) ≫ Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) (a * b) -
        kernel.ι (cocycleDiff L p hp) ≫ Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) a -
        (kernel.ι (cocycleDiff L p hp) ≫ Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) b) ≫
          deckHom L p hp a = 0 := by
  have := congrArg (· ≫ Pi.π (fun _ : Gᵐᵒᵖ × Gᵐᵒᵖ ↦ sectionSheaf L p) (a, b))
    (kernel.condition (cocycleDiff L p hp))
  beta_reduce at this
  rw [Category.assoc, cocycleDiff_π, Preadditive.comp_sub, Preadditive.comp_sub,
    Limits.zero_comp] at this
  simpa only [Category.assoc] using this

/-- The cochain `f⁻¹ Z → ∏_{k'} P'`, `k' ↦ liftAdj ∘ f⁻¹(component at σ k')`.
Source: `liftAdj`. -/
def cocycleLift : (sheafPullback (TopCat.ofHom f)).obj (cocycleSheaf L p hp) ⟶
    cochainOne (G := G') (L.pullback f) p' :=
  Pi.lift fun k : G'ᵐᵒᵖ ↦ (sheafPullback (TopCat.ofHom f)).map (kernel.ι (cocycleDiff L p hp) ≫
    Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) (MonoidHom.op σ k)) ≫ liftAdj L p f p' fLift hfLift

/-- `cocycleLift` lands in the cocycle sheaf.
Source: `liftAdj_deckHom`, `kernel_ι_cocycle`; Mathlib `map_mul`. -/
theorem cocycleLift_cocycleDiff (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) :
    cocycleLift L p f p' fLift hfLift hp σ ≫ cocycleDiff (L.pullback f) p' hp' = 0 := by
  have : (sheafPullback (TopCat.ofHom f)).Additive :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_additive _
  refine Pi.hom_ext _ _ fun kk ↦ ?_
  have e3 : cocycleLift L p f p' fLift hfLift hp σ ≫
      Pi.π (fun _ : G'ᵐᵒᵖ ↦ sectionSheaf (L.pullback f) p') kk.2 ≫
        deckHom (L.pullback f) p' hp' kk.1 =
      (sheafPullback (TopCat.ofHom f)).map (kernel.ι (cocycleDiff L p hp) ≫
        Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) (MonoidHom.op σ kk.2)) ≫
        (sheafPullback (TopCat.ofHom f)).map (deckHom L p hp (MonoidHom.op σ kk.1)) ≫
          liftAdj L p f p' fLift hfLift := by
    rw [liftAdj_deckHom L p f p' fLift hfLift hp hp' σ hσ]
    simp only [cocycleLift, ← Category.assoc, Pi.lift_comp_π]
  have e1 : ∀ k : G'ᵐᵒᵖ, cocycleLift L p f p' fLift hfLift hp σ ≫
      Pi.π (fun _ : G'ᵐᵒᵖ ↦ sectionSheaf (L.pullback f) p') k =
      (sheafPullback (TopCat.ofHom f)).map (kernel.ι (cocycleDiff L p hp) ≫
        Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) (MonoidHom.op σ k)) ≫
        liftAdj L p f p' fLift hfLift := fun k ↦ Pi.lift_comp_π _ _
  rw [Category.assoc, cocycleDiff_π, Limits.zero_comp, Preadditive.comp_sub,
    Preadditive.comp_sub, e3, e1, e1,
    ← Category.assoc ((sheafPullback (TopCat.ofHom f)).map _), ← CategoryTheory.Functor.map_comp,
    ← Preadditive.sub_comp, ← Preadditive.sub_comp, ← CategoryTheory.Functor.map_sub,
    ← CategoryTheory.Functor.map_sub, map_mul, kernel_ι_cocycle L p hp,
    CategoryTheory.Functor.map_zero, Limits.zero_comp]

/-- **The map of cocycle sheaves** `f⁻¹ Z → Z'` induced by an equivariant lift. Source:
Grothendieck, Tôhoku Math. J. 9 (1957), §5.2 (citation not checked against the text);
`cocycleLift_cocycleDiff`. -/
def cocycleAdj (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) :
    (sheafPullback (TopCat.ofHom f)).obj (cocycleSheaf L p hp) ⟶
      cocycleSheaf (L.pullback f) p' hp' :=
  kernel.lift _ _ (cocycleLift_cocycleDiff L p f p' fLift hfLift hp hp' σ hσ)

/-- `cocycleAdj` followed by the kernel inclusion is `cocycleLift`.
Source: Mathlib `CategoryTheory.Limits.kernel.lift_ι`. -/
theorem cocycleAdj_ι (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) :
    cocycleAdj L p f p' fLift hfLift hp hp' σ hσ ≫ kernel.ι (cocycleDiff (L.pullback f) p' hp') =
      cocycleLift L p f p' fLift hfLift hp σ :=
  kernel.lift_ι _ _ _

/-- `coboundaryHom` followed by the kernel inclusion is `coboundaryCochain`.
Source: Mathlib `CategoryTheory.Limits.kernel.lift_ι`. -/
theorem coboundaryHom_ι :
    coboundaryHom L p hp ≫ kernel.ι (cocycleDiff L p hp) = coboundaryCochain L p hp :=
  kernel.lift_ι _ _ _

/-- The coboundary maps commute with `liftAdj` and `cocycleAdj`.
Source: `liftAdj_deckHom`, `coboundaryCochain_π`. -/
theorem coboundaryHom_cocycleAdj (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) :
    (sheafPullback (TopCat.ofHom f)).map (coboundaryHom L p hp) ≫
        cocycleAdj L p f p' fLift hfLift hp hp' σ hσ =
      liftAdj L p f p' fLift hfLift ≫ coboundaryHom (L.pullback f) p' hp' := by
  have : (sheafPullback (TopCat.ofHom f)).Additive :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_additive _
  refine (cancel_mono (kernel.ι (cocycleDiff (L.pullback f) p' hp'))).1 ?_
  rw [Category.assoc, cocycleAdj_ι, Category.assoc, coboundaryHom_ι]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [Category.assoc, cocycleLift, Pi.lift_comp_π, Category.assoc, coboundaryCochain_π,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Category.assoc, coboundaryHom_ι,
    coboundaryCochain_π, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id,
    Preadditive.sub_comp,
    Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    liftAdj_deckHom L p f p' fLift hfLift hp hp' σ hσ]

end Deck

section Inflation

variable {G G' : Type} [Group G] [MulAction G E] [Group G'] [MulAction G' E']
  {hp : IsQuotientCoveringMap p G} {hp' : IsQuotientCoveringMap p' G'}
  {W W' : Type} [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']
  {φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W}
  {φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W'} {τ : W →ₗ[ℚ] W'} (σ : G' →* G)

/-- On global sections, `ℤ_{B'} ≅ f⁻¹ ℤ_B → f⁻¹ P → P'` takes the section with coefficient `w`
to the section with coefficient `τ w`.
Source: `secEquiv_symm_pullback`, `IsSectionPullbackCoefficient`. -/
theorem pullback_secEquiv_symm_sectionOf
    (hτs : L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ) (w : W) :
    (TopCat.SheafCohomology.constantSheafIsoPullback (TopCat.ofHom f)).hom.app
        (AddCommGrpCat.of (ULift ℤ)) ≫
      (sheafPullback (TopCat.ofHom f)).map
        ((secEquiv (sectionSheaf L p)).symm (sectionOf L p φ w)) ≫
        liftAdj L p f p' fLift hfLift =
      (secEquiv (sectionSheaf (L.pullback f) p')).symm
        (sectionOf (L.pullback f) p' φ' (τ w)) := by
  rw [liftAdj, ← Adjunction.homEquiv_naturality_left_symm, secEquiv_symm_comp]
  refine (secEquiv_symm_pullback f (sectionSheaf (L.pullback f) p') _).trans ?_
  refine congrArg (secEquiv (sectionSheaf (L.pullback f) p')).symm
    (Subtype.ext (funext fun y ↦ ?_))
  have h := hτs (φ.symm w) y.1
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The morphism from the inverse image of `0 → L → P → Z → 0` to `0 → f^*L → P' → Z' → 0`.
Source: `comap_liftAdj`, `coboundaryHom_cocycleAdj`. -/
def cocycleSeqHom [(sheafPullback (TopCat.ofHom f)).PreservesZeroMorphisms]
    (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) :
    (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).map (sheafPullback (TopCat.ofHom f)) ⟶
      ShortComplex.mk ((L.pullback f).toAbSheafComapHom p')
        (coboundaryHom (L.pullback f) p' hp') (comap_coboundaryHom (L.pullback f) p' hp') where
  τ₁ := ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm
    (L.toAbSheafComapHom f)
  τ₂ := liftAdj L p f p' fLift hfLift
  τ₃ := cocycleAdj L p f p' fLift hfLift hp hp' σ hσ
  comm₁₂ := (comap_liftAdj L p f p' fLift hfLift).symm
  comm₂₃ := (coboundaryHom_cocycleAdj L p f p' fLift hfLift hp hp' σ hσ).symm

theorem cocycleSeqHom_τ₁ [(sheafPullback (TopCat.ofHom f)).PreservesZeroMorphisms]
    (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) :
    (cocycleSeqHom (hp := hp) (hp' := hp') L p f p' fLift hfLift σ hσ).τ₁ =
      ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm
        (L.toAbSheafComapHom f) := rfl

theorem cocycleSeqHom_τ₃ [(sheafPullback (TopCat.ofHom f)).PreservesZeroMorphisms]
    (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) :
    (cocycleSeqHom (hp := hp) (hp' := hp') L p f p' fLift hfLift σ hσ).τ₃ =
      cocycleAdj L p f p' fLift hfLift hp hp' σ hσ := rfl

/-- **Pullback of a connecting-map class.** For a morphism `m : ℤ_B → Z`, the pullback along `f`
of `δ m ∈ H¹(B, L)` is `δ' (ℤ_{B'} ≅ f⁻¹ ℤ_B → f⁻¹ Z → Z')`.
Source: Mathlib `ShortComplex.ShortExact.extClass_naturality`,
`Abelian.Ext.mapExactFunctor_extClass`; F1 `TopCat.SheafCohomology.cohomologyPullback_apply`. -/
theorem sheafH1Comap_comp_extClass
    (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact)
    (hS' : (ShortComplex.mk ((L.pullback f).toAbSheafComapHom p')
      (coboundaryHom (L.pullback f) p' hp') (comap_coboundaryHom (L.pullback f) p' hp')).ShortExact)
    (m : constZ B ⟶ cocycleSheaf L p hp) :
    L.sheafH1Comap f ((Ext.mk₀ m).comp hS.extClass (zero_add 1)) =
      (Ext.mk₀ ((TopCat.SheafCohomology.constantSheafIsoPullback (TopCat.ofHom f)).hom.app
          (AddCommGrpCat.of (ULift ℤ)) ≫ (sheafPullback (TopCat.ofHom f)).map m ≫
            cocycleAdj L p f p' fLift hfLift hp hp' σ hσ)).comp hS'.extClass (zero_add 1) := by
  have : (sheafPullback (TopCat.ofHom f)).PreservesZeroMorphisms :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesZeroMorphisms _
  have : PreservesFiniteLimits (sheafPullback (TopCat.ofHom f)) :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits _
  have : PreservesFiniteColimits (sheafPullback (TopCat.ofHom f)) :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits _
  have : (sheafPullback (TopCat.ofHom f)).Additive :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_additive _
  have hnat := (hS.map_of_exact (sheafPullback (TopCat.ofHom f))).extClass_naturality hS'
    (cocycleSeqHom L p f p' fLift hfLift σ hσ)
  rw [cocycleSeqHom_τ₁, cocycleSeqHom_τ₃] at hnat
  rw [d1_LocalSystem.sheafH1Comap, AddMonoidHom.comp_apply,
    TopCat.SheafCohomology.cohomologyPullback_apply, Sheaf.H.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass,
    Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero, hnat, Ext.mk₀_comp_mk₀_assoc,
    Category.assoc]

/-- **The cocycle class pulls back to the cocycle class.** If `y'` is the cocycle
`k' ↦ τ (y (σ k'))`, then `ℤ_{B'} ≅ f⁻¹ ℤ_B → f⁻¹ Z → Z'` applied to the class of `y` is the class
of `y'`.
Source: `pullback_secEquiv_symm_sectionOf`, `cocycleClass_ι`. -/
theorem cocycleClass_pullback
    (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y)
    {ρ : Representation ℚ Gᵐᵒᵖ W} {ρ' : Representation ℚ G'ᵐᵒᵖ W'}
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (hφ' : (L.pullback f).IsDeckSectionCoefficient p' (fun g _ ↦ hp'.map_smul g) ρ' φ')
    (hτs : L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ)
    (y : groupCohomology.cocycles₁ (Rep.of ρ)) (y' : groupCohomology.cocycles₁ (Rep.of ρ'))
    (hy : ∀ k, y' k = τ (y (MonoidHom.op σ k))) :
    Ext.addEquiv₀ (cocycleClass (hp := hp') hφ' y') =
      (TopCat.SheafCohomology.constantSheafIsoPullback (TopCat.ofHom f)).hom.app
          (AddCommGrpCat.of (ULift ℤ)) ≫
        (sheafPullback (TopCat.ofHom f)).map (Ext.addEquiv₀ (cocycleClass (hp := hp) hφ y)) ≫
          cocycleAdj L p f p' fLift hfLift hp hp' σ hσ := by
  refine (cancel_mono (kernel.ι (cocycleDiff (L.pullback f) p' hp'))).1 ?_
  rw [cocycleClass_ι, Category.assoc, Category.assoc, cocycleAdj_ι]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [cochainOf_π, hy]
  simp only [cocycleLift, Category.assoc, Pi.lift_comp_π]
  rw [← CategoryTheory.Functor.map_comp_assoc, ← Category.assoc (Ext.addEquiv₀ _), cocycleClass_ι,
    cochainOf_π]
  exact (pullback_secEquiv_symm_sectionOf L p f p' fLift hfLift hτs _).symm

end Inflation

end Lift

/-- The connecting map is composition with the extension class.
Source: Mathlib `CategoryTheory.Sheaf.H.δ`. -/
theorem δ_eq_comp {B : Type} [TopologicalSpace B]
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (x : Sheaf.H.{0} S.X₃ 0) :
    Sheaf.H.δ hS 0 1 rfl x = x.comp hS.extClass (zero_add 1) := rfl

/-- `groupCohomology.map` on the class of a cocycle.
Source: Mathlib `groupCohomology.H1π_comp_map`. -/
theorem map_H1πAdd {G G' W W' : Type} [Group G] [Group G'] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup W'] [Module ℚ W'] {ρ : Representation ℚ Gᵐᵒᵖ W}
    {ρ' : Representation ℚ G'ᵐᵒᵖ W'} (σ : G' →* G) (τ : W →ₗ[ℚ] W')
    (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ)
    (y : groupCohomology.cocycles₁ (Rep.of ρ)) :
    (groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩) 1).hom (H1πAdd ρ y) =
      H1πAdd ρ' ((groupCohomology.mapCocycles₁ (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩)).hom y) := by
  have h := congrArg (fun g ↦ g.hom y)
    (groupCohomology.H1π_comp_map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- The values of `groupCohomology.mapCocycles₁`.
Source: Mathlib `groupCohomology.coe_mapCocycles₁`. -/
theorem mapCocycles₁_apply_op {G G' W W' : Type} [Group G] [Group G'] [AddCommGroup W]
    [Module ℚ W] [AddCommGroup W'] [Module ℚ W'] {ρ : Representation ℚ Gᵐᵒᵖ W}
    {ρ' : Representation ℚ G'ᵐᵒᵖ W'} (σ : G' →* G) (τ : W →ₗ[ℚ] W')
    (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ)
    (y : groupCohomology.cocycles₁ (Rep.of ρ)) (k : G'ᵐᵒᵖ) :
    ((groupCohomology.mapCocycles₁ (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩)).hom y) k =
      τ (y (MonoidHom.op σ k)) := rfl

/-- **Naturality of the inflation map.** For quotient coverings `p` by `G` over `B` and `p'` by `G'`
over `B'`, `f : B' → B`, a lift `fLift` of `f` equivariant along `σ : G' →* G` and a coefficient map
`τ` that is pullback of sections along `fLift`:
`inflation' ∘ map σᵒᵖ τ = sheafH1Comap f ∘ inflation` on `H¹(Gᵐᵒᵖ, W)`. Source: Grothendieck, *Sur
quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §5.2 (functoriality of the
Cartan–Leray spectral sequence; citation not checked against the text); Mathlib
`ShortComplex.ShortExact.extClass_naturality`, `groupCohomology.H1π_comp_map`;
`sheafH1Comap_comp_extClass`, `cocycleClass_pullback`. -/
theorem inflation_naturality_of_lift {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact)
    {B' E' G' W' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [Group G']
    [MulAction G' E'] [AddCommGroup W'] [Module ℚ W'] (f : C(B', B)) (p' : C(E', B'))
    (hp' : IsQuotientCoveringMap p' G') (ρ' : Representation ℚ G'ᵐᵒᵖ W')
    (φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W')
    (hφ' : (L.pullback f).IsDeckSectionCoefficient p' (fun g _ ↦ hp'.map_smul g) ρ' φ')
    (hS' : (ShortComplex.mk ((L.pullback f).toAbSheafComapHom p')
      (coboundaryHom (L.pullback f) p' hp') (comap_coboundaryHom (L.pullback f) p' hp')).ShortExact)
    (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : G' →* G)
    (hσ : ∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y)
    (τ : W →ₗ[ℚ] W') (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ)
    (hτs : L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ)
    (z : groupCohomology.H1 (Rep.of ρ)) :
    inflation hφ' hS' ((groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩) 1).hom z) =
      L.sheafH1Comap f (inflation hφ hS z) := by
  obtain ⟨y, rfl⟩ := H1πAdd_surjective ρ z
  rw [map_H1πAdd, inflation_H1π, inflation_H1π, δ_eq_comp, δ_eq_comp,
    ← Ext.mk₀_addEquiv₀_apply (cocycleClass (hp := hp) hφ y),
    sheafH1Comap_comp_extClass L p f p' fLift hfLift σ hσ hS hS',
    ← cocycleClass_pullback L p f p' fLift hfLift σ hσ hφ hφ' hτs y _
      (mapCocycles₁_apply_op σ τ hτ y), Ext.mk₀_addEquiv₀_apply]

end HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle
