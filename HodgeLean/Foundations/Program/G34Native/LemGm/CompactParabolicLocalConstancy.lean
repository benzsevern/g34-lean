module

public import HodgeLean.Foundations.Program.G34Native.LemGm.CompactParabolicBridge
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicPrymStalks
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicStalk

@[expose] public section

/-!
# Local constancy of the σ-multiplicities of `𝓡`

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm` (i), l.467 (the local system `Hom_{K[G]}(V_σ, R¹a_*K)` on `B` is
`R¹π̄_*(j_*L′)`), proof l.472 (taking the σ-multiplicity is exact). The paper reads both sides as local systems
without argument; standard sources: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, p. 7 (local triviality makes
`R¹a_*ℚ` a local system; as cited in C11), and The Stacks Project, Tag 00HA (`Hom_R(V, –)` commutes with the filtered
colimits defining stalks for a finitely presented `V`; citation not checked against the text).

For `𝓡 = R¹π̄_*(p_*ℚ)` with the deck `ℚ[G]`-structure of unit C8b and the rational σ-module `V` of C17
(`RationalSigmaModule`):

* `d1_LocalSystem.IsLocallyConstantSheaf.of_iso`: local constancy (with finite stalks) passes along an isomorphism of
  sheaves of `ℚ`-modules;
* `isotypicR1_isLocallyConstant`: every `ℚ`-form `𝓐` of `Hom_{ℚ[G]}(V, 𝓡)` is locally constant with finite stalks
  (W3's binder `hF`);
* `gmR1_isLocallyConstant`: every `ℚ`-form `𝓑` of `R¹π̄_*(j_*L′)`, for `L′` with `j^* Hom_{ℚ[G]}(V, 𝓡) ≅ L′`, is
  locally constant with finite stalks (W3's binder `hG`, through C8's `gmSheafIsoDeck`).

The germ maps come from unit G2a (`actualDeckR1_germ_bijective`) and `Hom_R(V, –)` commuting with stalks
(`IsotypicStalk.isColimit_mapCocone`); finiteness of the stalks from C11's rational form of `R¹a_*ℚ` at the hinge
(`parabolicRationalForm actualCompactFamily`), carried to `𝓡` by `actualCompactR1Iso`. Neither uses the flat
clause of (G) nor (R).

The scope is the implication from a rational σ-module and an admissible rational sheaf presentation on the actual
compact family to local constancy with finite stalks. For `hF`, admissibility identifies the underlying sheaf of `𝓐`
with the deck σ-multiplicity. For `hG`, the presentation `𝓑` is of the branch-extension higher direct image and
`eL` identifies `L′` with the restricted σ-multiplicity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Program

/-- **Local constancy is invariant under isomorphism.** A sheaf of `ℚ`-modules isomorphic to a locally constant one
with finite stalks is locally constant with finite stalks.
Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7, Def. 2.7.1 (locally constant
sheaves; citation not checked against the text); `LemGm.CompactParabolicBridge.germ_bijective_iff_forget₂`,
`HigherDirectImageOpen.germ_bijective_of_iso`; Mathlib `Module.Finite.equiv`. -/
theorem d1_LocalSystem.IsLocallyConstantSheaf.of_iso {B : Type} [TopologicalSpace B]
    {A A' : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)} (e : A ≅ A')
    (h : d1_LocalSystem.IsLocallyConstantSheaf A) : d1_LocalSystem.IsLocallyConstantSheaf A' where
  germ_bijective x := by
    have hx := h.germ_bijective x
    obtain ⟨U, hxU, hU⟩ := hx
    refine ⟨U, hxU, fun y hy ↦ ?_⟩
    have h₁ := (G34Native.LemGm.CompactParabolicBridge.germ_bijective_iff_forget₂ A U y hy).1 (hU y hy)
    have h₂ := Library.SheafLocalSystem.HigherDirectImageOpen.germ_bijective_of_iso
      ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).mapIso e) U y hy h₁
    exact (G34Native.LemGm.CompactParabolicBridge.germ_bijective_iff_forget₂ A' U y hy).2 h₂
  finite x := by
    have := h.finite x
    let i : A.presheaf.stalk x ≅ A'.presheaf.stalk x :=
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) (X := TopCat.of B) x).mapIso ((sheafToPresheaf _ _).mapIso e)
    exact Module.Finite.equiv i.toLinearEquiv

end HodgeLean.Foundations.Program

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage

namespace HodgeLean.Foundations.Program.G34Native.LemGm

set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf

namespace CompactParabolicLocalConstancy

/-- **Germs of `Hom_R(V, 𝓜)`.** For a finitely presented `R`-module `V`, the germ map of the abelian sheaf
`U ↦ Hom_R(V, 𝓜(U))` over `U` at `y` is bijective where the germ map of `𝓜` is: through the stalk comparison of
`IsotypicStalk.isColimit_mapCocone`, it is composition with the germ map of `𝓜`. Source: The Stacks Project,
Tag 00HA (citation not checked against the text); `IsotypicStalk.isColimit_mapCocone`; Mathlib
`CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom`. -/
theorem isotypicHom_germ_bijective {R : Type} [Ring R] {X : TopCat.{0}}
    (V : Type) [AddCommGroup V] [Module R V] [Module.FinitePresentation R V]
    (𝓜 : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Opens X) (y : X) (hy : y ∈ U)
    (h : Function.Bijective (𝓜.presheaf.germ U y hy)) :
    Function.Bijective (TopCat.Presheaf.germ ((isotypicHomSheaf R V X).obj 𝓜).obj U y hy) := by
  have hc := IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (IsotypicStalk.isColimit_mapCocone 𝓜.presheaf y V) (op ⟨U, hy⟩)
  have hiso : IsIso (𝓜.presheaf.germ U y hy) := (ConcreteCategory.isIso_iff_bijective _).2 h
  have hmap : Function.Bijective ((isotypicHom R V).map (𝓜.presheaf.germ U y hy)) :=
    ConcreteCategory.bijective_of_isIso _
  have hb : Function.Bijective (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (IsotypicStalk.isColimit_mapCocone 𝓜.presheaf y V)).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hfun : ⇑(IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (IsotypicStalk.isColimit_mapCocone 𝓜.presheaf y V)).hom ∘
        ⇑(TopCat.Presheaf.germ ((isotypicHomSheaf R V X).obj 𝓜).obj U y hy) =
      ⇑((isotypicHom R V).map (𝓜.presheaf.germ U y hy)) :=
    funext fun f ↦ ConcreteCategory.congr_hom hc f
  rw [← hfun] at hmap
  exact (Function.Bijective.of_comp_iff' hb _).1 hmap

/-- **Local constancy of `Hom_R(V, 𝓜)` in a `ℚ`-form.** Let `𝓜` be a sheaf of `R`-modules whose germ maps are
bijective near every point and whose stalks embed additively in some `ℚⁿ`, and `V` a finitely presented `R`-module.
Then every sheaf of `ℚ`-modules `𝓒` whose underlying abelian sheaf is `Hom_R(V, 𝓜)` is locally constant with
finite stalks: its germs are those of `Hom_R(V, 𝓜)` (`isotypicHom_germ_bijective`), and its stalk at `x` embeds in
`Hom_R(V, 𝓜_x)`, hence (evaluation on finitely many generators of `V`) in a finite power of `ℚⁿ`.
Source: The Stacks Project, Tag 00HA (citation not checked against the text); `isotypicHom_germ_bijective`; Mathlib
`AddMonoidHom.toRatLinearMap`, `Module.Finite.of_injective`, `LinearMap.ext_on`. -/
theorem isLocallyConstantSheaf_of_isotypicHom {R : Type} [Ring R] {B : Type} [TopologicalSpace B]
    (V : Type) [AddCommGroup V] [Module R V] [Module.FinitePresentation R V]
    (𝓜 : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of B))
    (hloc : ∀ x : B, ∃ U : Opens B, x ∈ U ∧ ∀ (y : B) (hy : y ∈ U),
      Function.Bijective (𝓜.presheaf.germ U y hy))
    (hfin : ∀ x : B, ∃ (n : ℕ) (f : ToType (𝓜.presheaf.stalk x) →+ (Fin n → ℚ)), Function.Injective f)
    (𝓒 : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (e : (sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj 𝓒 ≅
      (isotypicHomSheaf R V (TopCat.of B)).obj 𝓜) :
    d1_LocalSystem.IsLocallyConstantSheaf 𝓒 where
  germ_bijective x := by
    have hx := hloc x
    obtain ⟨U, hxU, hU⟩ := hx
    refine ⟨U, hxU, fun y hy ↦ ?_⟩
    have h₁ := isotypicHom_germ_bijective V 𝓜 U y hy (hU y hy)
    have h₂ := HigherDirectImageOpen.germ_bijective_of_iso e.symm U y hy h₁
    exact (CompactParabolicBridge.germ_bijective_iff_forget₂ 𝓒 U y hy).2 h₂
  finite x := by
    have hx := hfin x
    obtain ⟨n, f, hf⟩ := hx
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
    let e₁ := CompactParabolicBridge.stalkForget₂AddEquiv 𝓒 x
    let e₂ := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of B) x).mapIso
      ((sheafToPresheaf _ _).mapIso e)).addCommGroupIsoToAddEquiv
    let e₃ := (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (IsotypicStalk.isColimit_mapCocone 𝓜.presheaf x V)).addCommGroupIsoToAddEquiv
    let ev : (ModuleCat.of R V ⟶ 𝓜.presheaf.stalk x) →+ (s → Fin n → ℚ) :=
      { toFun := fun g v ↦ f (g.hom v.1)
        map_zero' := funext fun v ↦ by
          simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, Pi.zero_apply]
        map_add' := fun g g' ↦ funext fun v ↦ by
          simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add, Pi.add_apply] }
    let φ : ToType (𝓒.presheaf.stalk x) →+ (s → Fin n → ℚ) :=
      ev.comp (e₁.trans (e₂.trans e₃)).toAddMonoidHom
    have hev : Function.Injective ev := fun g g' hgg' ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext_on hs fun v hv ↦ hf ?_)
      exact congrFun hgg' ⟨v, hv⟩
    have hφ : Function.Injective φ := hev.comp (e₁.trans (e₂.trans e₃)).injective
    exact Module.Finite.of_injective φ.toRatLinearMap hφ

/-- **The stalks of `𝓡` embed in some `ℚⁿ`.** Through `actualCompactR1Iso` the underlying abelian sheaf of `𝓡` is
`R¹a_*ℚ` of the hinge, whose rational form `parabolicRationalForm actualCompactFamily` (C11) has finite stalks.
Source: C11 `parabolicRationalForm`, `LocallyConstantHigherDirectImage.iso`; `actualCompactR1Iso`,
`CompactParabolicBridge.stalkForget₂AddEquiv`; Mathlib `Module.finBasis`. -/
theorem deckR1_stalk_embedding (x : boundary_punctured 17) :
    ∃ (n : ℕ) (f : ToType ((𝓡).presheaf.stalk x) →+ (Fin n → ℚ)), Function.Injective f := by
  have : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  have hfin := (parabolicRationalForm actualCompactFamily).isLocallyConstant.finite x
  let e : (sheafCompose _ (forget₂ (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup)) AddCommGrpCat.{0})).obj
      𝓡 ≅ (sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj
        (parabolicRationalForm actualCompactFamily).sheaf :=
    ((parabolicRationalForm actualCompactFamily).iso ≪≫ actualCompactR1Iso ≪≫
      isotypicHomSheafSelfIso (MonoidAlgebra ℚ PrintedReflectionGroup) _ _).symm
  let e₁ := CompactParabolicBridge.stalkForget₂AddEquiv 𝓡 x
  let e₂ := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of (boundary_punctured 17)) x).mapIso
    ((sheafToPresheaf _ _).mapIso e)).addCommGroupIsoToAddEquiv
  let e₃ := (CompactParabolicBridge.stalkForget₂AddEquiv (parabolicRationalForm actualCompactFamily).sheaf x).symm
  let b := Module.finBasis ℚ ((parabolicRationalForm actualCompactFamily).sheaf.presheaf.stalk x)
  exact ⟨_, b.equivFun.toAddEquiv.toAddMonoidHom.comp (e₁.trans (e₂.trans e₃)).toAddMonoidHom,
    b.equivFun.toAddEquiv.injective.comp (e₁.trans (e₂.trans e₃)).injective⟩

end CompactParabolicLocalConstancy

/-- **W3's binder `hF`** (unit G2b). For the rational σ-module `V`, every `ℚ`-form `𝓐` of the σ-multiplicity
`Hom_{ℚ[G]}(V, 𝓡)` of `𝓡 = R¹π̄_*(p_*ℚ)` (deck structure of unit C8b) is a locally constant sheaf of finite
`ℚ`-modules on `B`. Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm` (i), TeX l.467
(`Hom_{K[G]}(V_σ, R¹a_*K)` is a local system on `B`; checked against source); The Stacks Project, Tag 00HA
(citation not checked against the text); `actualDeckR1_germ_bijective`,
`CompactParabolicLocalConstancy.isLocallyConstantSheaf_of_isotypicHom`,
`IsotypicPrymStalks.finitePresentation_of_rationalSigmaModule`. -/
theorem isotypicR1_isLocallyConstant (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V (TopCat.of (boundary_punctured 17))).obj 𝓡)) :
    d1_LocalSystem.IsLocallyConstantSheaf 𝓐.sheaf := by
  have := IsotypicPrymStalks.finitePresentation_of_rationalSigmaModule V hV
  exact CompactParabolicLocalConstancy.isLocallyConstantSheaf_of_isotypicHom V 𝓡 actualDeckR1_germ_bijective
    CompactParabolicLocalConstancy.deckR1_stalk_embedding 𝓐.sheaf
    ((isotypicHomSheafSelfIso ℚ _ 𝓐.sheaf).symm ≪≫ 𝓐.underlyingIso)

/-- **W3's binder `hG`** (unit G2b). For the rational σ-module `V` (finitely generated over `ℚ[G]`), an abelian sheaf
`L′` on the branch-free open `𝒰` with `j^* Hom_{ℚ[G]}(V, 𝓡) ≅ L′`, every `ℚ`-form `𝓑` of `R¹π̄_*(j_*L′)` is a
locally constant sheaf of finite `ℚ`-modules on `B`: by C8's `gmSheafIsoDeck` its underlying abelian sheaf is
`Hom_{ℚ[G]}(V, 𝓡)`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm` (i), TeX l.467 (the local system
`Hom_{K[G]}(V_σ, R¹a_*K)` is `R¹π̄_*(j_*L′)`; checked against source); `gmSheafIsoDeck`,
`CompactParabolicLocalConstancy.isLocallyConstantSheaf_of_isotypicHom`. -/
theorem gmR1_isLocallyConstant (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((TopologicalSpace.Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj
        ConnectedPuncturedActual.actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0} ConnectedPuncturedActual.actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V _).obj (actualDeckStructure ℚ).sheaf) ≅ L')
    (𝓑 : SheafModuleStructure ℚ
      (((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived 1).obj
        ((Stacks.Topology.pushforwardSheafFunctor ConnectedPuncturedActual.actualBranchFree.inclusion').obj L'))) :
    d1_LocalSystem.IsLocallyConstantSheaf 𝓑.sheaf := by
  have : NeZero (Nat.card PrintedReflectionGroup : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have := IsotypicPrymStalks.finitePresentation_of_rationalSigmaModule V hV
  exact CompactParabolicLocalConstancy.isLocallyConstantSheaf_of_isotypicHom V 𝓡 actualDeckR1_germ_bijective
    CompactParabolicLocalConstancy.deckR1_stalk_embedding 𝓑.sheaf
    ((isotypicHomSheafSelfIso ℚ _ 𝓑.sheaf).symm ≪≫ 𝓑.underlyingIso ≪≫ (gmSheafIsoDeck V L' eL 1).symm)

end HodgeLean.Foundations.Program.G34Native.LemGm
#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.isotypicR1_isLocallyConstant
