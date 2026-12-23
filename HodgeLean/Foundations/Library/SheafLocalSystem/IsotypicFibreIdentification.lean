module

public import HodgeLean.Foundations.Library.SheafLocalSystem.FibreIdentificationDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicStalk
public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureDefs

@[expose] public section

/-!
# Fibre identifications through the σ-multiplicity of stalks (unit C17, assembly step)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the σ-part of `R¹a_*K` is a local system on `B`
whose fibre at `b` is the σ-part of the cohomology of the curve `C_b`; proof l.472: "taking the
σ-multiplicity is exact"). Paper silent on the stalkwise reading; standard source: Stacks Project,
Tag 00HA (`Hom_R(V, –)` commutes with filtered colimits for a finitely presented `V`), citation not
checked against the text, in `IsotypicStalk`.

An `IsotypicStalkIdentification R V 𝓡 L` identifies the σ-multiplicities `Hom_R(V, 𝓡_b)` of the
stalks of a sheaf `𝓡` of `R`-modules with the fibres of a rational local system `L`, sending the
germs of every section of `Hom_R(V, 𝓡)` to flat sections of `L`. Such a datum gives a fibre
identification of every sheaf `F` of `ℚ`-modules whose underlying abelian sheaf `Hom_ℚ(ℚ, F)` is
the sheaf `Hom_R(V, 𝓡)` (`IsotypicStalkIdentification.toFibreIdentification`): the stalk of `F` is
the stalk of `Hom_ℚ(ℚ, F)` (`IsotypicStalk` at `V = ℚ`), which is the stalk of `Hom_R(V, 𝓡)`,
which is `Hom_R(V, 𝓡_b)` (`IsotypicStalk` at `V`), and every step sends germs to germs
(`IsotypicFibreIdentification.stalkHomEquiv_germ`).

This is the part of C17's assembly `isotypicR1_fibreIdentification_aux` that does not depend on the
family: the σ-projection and the `ℚ`-structure. General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.HigherDirectImage

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- A stalkwise identification of the σ-multiplicities of a sheaf `𝓡` of `R`-modules on `B` with a
rational local system `L` on `B`: additive bijections `e_b : Hom_R(V, 𝓡_b) → L_b` such that, for
every open `U` and every `R`-linear `t : V → 𝓡(U)`, the family `x ↦ e_x(germ_x ∘ t)` is a flat
section of `L` over `U`. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990),
§2.7 (a morphism of locally constant sheaves is determined by its stalk maps; citation not checked
against the text); Stacks Project, Tag 00HA (`Hom_R(V, –)` and filtered colimits; citation not
checked against the text). PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.468 and proof l.472 (the
σ-multiplicity `Hom_{K[G]}(V_σ, R¹π̄_*(p_*K))` and its stalks). -/
structure IsotypicStalkIdentification {B : Type} [TopologicalSpace B] (R : Type) [Ring R]
    (V : Type) [AddCommGroup V] [Module R V]
    (𝓡 : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of B)) (L : d1_LocalSystem B) where
  /-- The maps from the σ-multiplicities of the stalks to the fibres. -/
  e : ∀ b : B, (ModuleCat.of R V ⟶ 𝓡.presheaf.stalk b) →+ L.fiber b
  /-- Each of them is bijective. -/
  bijective : ∀ b : B, Function.Bijective (e b)
  /-- The images of the germs of a section of `Hom_R(V, 𝓡)` form a flat section. -/
  flat : ∀ (U : Opens B) (t : ModuleCat.of R V ⟶ 𝓡.presheaf.obj (op U)),
    L.IsFlatSection U (fun x ↦ e x (t ≫ 𝓡.presheaf.germ U x x.2))

namespace IsotypicFibreIdentification

variable {X : TopCat.{0}} {R : Type} [Ring R] (V : Type) [AddCommGroup V] [Module R V]
  [Module.FinitePresentation R V]

/-- The stalk of `U ↦ Hom_R(V, 𝓜(U))` at `x` is `Hom_R(V, 𝓜_x)`, as data: the isomorphism of
`IsotypicStalk.stalk_iso`. Source: `IsotypicStalk.isColimit_mapCocone` (Stacks Project, Tag 00HA,
citation not checked against the text). -/
def stalkIso (𝓜 : TopCat.Sheaf (ModuleCat.{0} R) X) (x : X) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
        ((isotypicHomSheaf R V X).obj 𝓜).presheaf ≅
      (isotypicHom R V).obj ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).obj 𝓜.presheaf) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (IsotypicStalk.isColimit_mapCocone 𝓜.presheaf x V)

/-- `stalkIso` sends the germ of a section `t : V → 𝓜(U)` of `Hom_R(V, 𝓜)` to `germ_x ∘ t`.
Source: Mathlib `IsColimit.comp_coconePointUniqueUpToIso_hom`. -/
theorem stalkIso_hom_germ (𝓜 : TopCat.Sheaf (ModuleCat.{0} R) X) (x : X) (U : Opens X)
    (hx : x ∈ U) (t : ModuleCat.of R V ⟶ 𝓜.presheaf.obj (op U)) :
    (stalkIso V 𝓜 x).hom (((isotypicHomSheaf R V X).obj 𝓜).presheaf.germ U x hx t) =
      t ≫ 𝓜.presheaf.germ U x hx := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (IsotypicStalk.isColimit_mapCocone 𝓜.presheaf x V) (op ⟨U, hx⟩)
  exact ConcreteCategory.congr_hom h t

variable {B : Type} [TopologicalSpace B]

/-- The stalk at `b` of a sheaf `F` of `ℚ`-modules whose underlying abelian sheaf is `Hom_R(V, 𝓡)`
is `Hom_R(V, 𝓡_b)`: evaluation at `1`, `IsotypicStalk` at `V = ℚ`, the stalk of the given
isomorphism, and `IsotypicStalk` at `V`.
Source: `selfHomAddEquiv`, `stalkIso`; Mathlib `TopCat.Presheaf.stalkFunctor`. -/
def stalkHomEquiv (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (𝓡 : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of B))
    (φ : (isotypicHomSheaf ℚ ℚ (TopCat.of B)).obj F ≅ (isotypicHomSheaf R V (TopCat.of B)).obj 𝓡)
    (b : B) :
    ToType (F.presheaf.stalk b) ≃+ (ModuleCat.of R V ⟶ 𝓡.presheaf.stalk b) :=
  ((selfHomAddEquiv ℚ (F.presheaf.stalk b)).symm.trans
      (stalkIso ℚ F b).addCommGroupIsoToAddEquiv.symm).trans
    ((((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} b).mapIso
        ((sheafToPresheaf _ _).mapIso φ)).addCommGroupIsoToAddEquiv).trans
      (stalkIso V 𝓡 b).addCommGroupIsoToAddEquiv)

/-- `stalkHomEquiv` sends the germ of a section `s` of `F` to `germ_x ∘ t`, where `t` is the
section of `Hom_R(V, 𝓡)` that the given isomorphism attaches to `s`.
Source: `stalkIso_hom_germ`; Mathlib `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
theorem stalkHomEquiv_germ (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (𝓡 : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of B))
    (φ : (isotypicHomSheaf ℚ ℚ (TopCat.of B)).obj F ≅ (isotypicHomSheaf R V (TopCat.of B)).obj 𝓡)
    (U : Opens B) (x : B) (hx : x ∈ U) (s : ToType (F.presheaf.obj (op U))) :
    stalkHomEquiv V F 𝓡 φ x (F.presheaf.germ U x hx s) =
      φ.hom.hom.app (op U) ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s) ≫
        𝓡.presheaf.germ U x hx := by
  have h₁ : (selfHomAddEquiv ℚ (F.presheaf.stalk x)).symm (F.presheaf.germ U x hx s) =
      (selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s ≫ F.presheaf.germ U x hx :=
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      show (1 : ℚ) • F.presheaf.germ U x hx s = F.presheaf.germ U x hx ((1 : ℚ) • s)
      rw [one_smul, one_smul]))
  have h₂ : (stalkIso ℚ F x).inv
      ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s ≫ F.presheaf.germ U x hx) =
      ((isotypicHomSheaf ℚ ℚ (TopCat.of B)).obj F).presheaf.germ U x hx
        ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s) :=
    (congrArg (fun y ↦ (stalkIso ℚ F x).inv y)
      (stalkIso_hom_germ ℚ F x U hx ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s))).symm.trans
      (Iso.hom_inv_id_apply (stalkIso ℚ F x) _)
  have h₃ := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ.hom.hom
    ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s)
  have h₄ := stalkIso_hom_germ V 𝓡 x U hx
    (φ.hom.hom.app (op U) ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s))
  show (stalkIso V 𝓡 x).hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom.hom
      ((stalkIso ℚ F x).inv ((selfHomAddEquiv ℚ (F.presheaf.stalk x)).symm
        (F.presheaf.germ U x hx s)))) = _
  rw [h₁]
  refine (congrArg (fun y ↦ (stalkIso V 𝓡 x).hom
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom.hom y)) h₂).trans ?_
  exact (congrArg (fun y ↦ (stalkIso V 𝓡 x).hom y) h₃).trans h₄

end IsotypicFibreIdentification

namespace IsotypicStalkIdentification

variable {B : Type} [TopologicalSpace B] {R : Type} [Ring R] {V : Type} [AddCommGroup V]
  [Module R V] [Module.FinitePresentation R V] {𝓡 : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of B)}
  {L : d1_LocalSystem B}

/-- **The fibre identification of a `ℚ`-form of `Hom_R(V, 𝓡)`.** A stalkwise identification of the
σ-multiplicities of `𝓡` with `L` gives a fibre identification of every sheaf `F` of `ℚ`-modules
with an isomorphism `Hom_ℚ(ℚ, F) ≅ Hom_R(V, 𝓡)` of abelian sheaves: at `b`, the stalk map is
`e_b ∘ stalkHomEquiv`, read `ℚ`-linearly (an additive map of `ℚ`-vector spaces is `ℚ`-linear).
Source: `IsotypicFibreIdentification.stalkHomEquiv_germ`; Mathlib
`AddMonoidHom.toRatLinearMap`; Stacks Project, Tag 00HA (citation not checked against the text).
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm proof l.472 (the σ-multiplicity, taken stalkwise). -/
def toFibreIdentification (E : IsotypicStalkIdentification R V 𝓡 L)
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (φ : (isotypicHomSheaf ℚ ℚ (TopCat.of B)).obj F ≅
      (isotypicHomSheaf R V (TopCat.of B)).obj 𝓡) :
    FibreIdentification F L where
  e b := ((E.e b).comp (IsotypicFibreIdentification.stalkHomEquiv V F 𝓡 φ b).toAddMonoidHom
    ).toRatLinearMap
  bijective b :=
    (E.bijective b).comp (IsotypicFibreIdentification.stalkHomEquiv V F 𝓡 φ b).bijective
  flat U s := by
    have hs : (fun x : U ↦ ((E.e x).comp
          (IsotypicFibreIdentification.stalkHomEquiv V F 𝓡 φ x).toAddMonoidHom).toRatLinearMap
            (F.presheaf.germ U x x.2 s)) =
        fun x : U ↦ E.e x (φ.hom.hom.app (op U)
          ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s) ≫ 𝓡.presheaf.germ U x x.2) :=
      funext fun x ↦ congrArg (E.e x)
        (IsotypicFibreIdentification.stalkHomEquiv_germ V F 𝓡 φ U x x.2 s)
    exact (congrArg (L.IsFlatSection U) hs).mpr (E.flat U (φ.hom.hom.app (op U)
      ((selfHomAddEquiv ℚ (F.presheaf.obj (op U))).symm s)))

/-- The stalk maps of `toFibreIdentification` are `e_b ∘ stalkHomEquiv`.
Source: `toFibreIdentification` (definition). -/
theorem toFibreIdentification_e (E : IsotypicStalkIdentification R V 𝓡 L)
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (φ : (isotypicHomSheaf ℚ ℚ (TopCat.of B)).obj F ≅
      (isotypicHomSheaf R V (TopCat.of B)).obj 𝓡) (b : B) (v : ToType (F.presheaf.stalk b)) :
    (E.toFibreIdentification F φ).e b v =
      E.e b (IsotypicFibreIdentification.stalkHomEquiv V F 𝓡 φ b v) :=
  rfl

end IsotypicStalkIdentification

end HodgeLean.Foundations.Library.SheafLocalSystem
