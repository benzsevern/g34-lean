module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.LemGm.SheafIso
public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructure
public import HodgeLean.Foundations.Library.HigherDirectImage.RationalLift
import all HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

/-! Unit C8b of the Leray chain C: the deck-transformation `K[G]`-module structure on `p_* K` for
the actual printed family, `lem:gm` (i) at it, and the `ℚ`-lift in `SheafModuleStructure` form.

PAPER: weil-qsqrt3-v1.5.tex, §8.1, TeX l. 465 ("`𝒞 → B × ℙ¹` the pulled-back family of
`G`-covers") + Lemma `lem:gm`, TeX l. 466–470 (the `K[G]`-structure of `R¹a_*K` is the `G`-cover
deck action).
The paper is silent on the `ℚ`-lift; standard source: an additive map of `ℚ`-vector
spaces is `ℚ`-linear (Mathlib `AddMonoidHom.toRatLinearMap`), so
`forget₂ (ModuleCat ℚ) AddCommGrpCat` is fully faithful (`RationalLift`).

For the actual printed family `F = printedCommonWindowFamily actualCover actualMonodromy`, with
`G = PrintedReflectionGroup`, `p = (a, sphere) : 𝒞 → B × ℙ¹`:

* `coverFamily_deck_mul`, `coverFamily_deck_one`, `coverFamily_sphereProd_deck`: the deck maps of
  any `TopologicalCoverFamily` form a group action over `p` (read off the fibres, where `deck g`
  is the action of `g` on the curve, `deck_fibre`);
* `actualDeckRingHom K : K[G] →+* End (p_* K)` (`g` acts by `s ↦ s ∘ (deck g)⁻¹`, `K` on the
  coefficients) and `actualDeckStructure K : SheafModuleStructure K[G] (p_* K)`, the structure
  unit C8 reads (built from the family's `deck` field by canonical maps; no choice);
* `gm_underlying_iso_deck`, `gm_sheaf_iso_deck`: unit C8's `gm_underlying_iso` and
  `gm_sheaf_iso` at `actualDeckStructure K` (instances, not restated);
* `SheafModuleStructure.ratIsoOfIso`: two `ℚ`-structures on isomorphic abelian sheaves give
  isomorphic sheaves of `ℚ`-vector spaces, over the given isomorphism
  (`SheafModuleStructure.ratIsoOfIso_underlying`).

Not claimed: that `R^qπ̄_*` of the deck structure is locally constant (unit C11), the comparison
with the Prym local system (units C17, C19), the monodromy statements (C12–C16). -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

/-- The deck maps of a family of `G`-covers compose as the group: `deck (g h) = deck g ∘ deck h`.
Read on the fibre through `y`, where `deck g` is the action of `g` on the curve (`deck_fibre`).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, TeX l. 465 (the pulled-back family of
`G`-covers; checked against source); `TopologicalCoverFamily.deck_fibre`, `mul_smul`. -/
theorem coverFamily_deck_mul {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) (g h : G)
    (y : T.Total) : T.deck (g * h) y = T.deck g (T.deck h y) := by
  obtain ⟨x, hx⟩ : ∃ x, (T.fibre (T.projection y) x).val = y :=
    ⟨(T.fibre _).symm ⟨y, rfl⟩, congrArg Subtype.val ((T.fibre _).apply_symm_apply _)⟩
  rw [← hx, T.deck_fibre, T.deck_fibre, T.deck_fibre, mul_smul]

/-- The deck map of the unit is the identity.
Source: weil-qsqrt3 v1.5, §8.1, TeX l. 465 (checked against source);
`TopologicalCoverFamily.deck_fibre`, `one_smul`. -/
theorem coverFamily_deck_one {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) (y : T.Total) :
    T.deck 1 y = y := by
  obtain ⟨x, hx⟩ : ∃ x, (T.fibre (T.projection y) x).val = y :=
    ⟨(T.fibre _).symm ⟨y, rfl⟩, congrArg Subtype.val ((T.fibre _).apply_symm_apply _)⟩
  rw [← hx, T.deck_fibre, one_smul]

/-- The deck maps lie over `p = (a, sphere) : 𝒞 → B × ℙ¹`: they preserve the base point (they act
fibrewise) and the sphere coordinate (the cover map is `G`-invariant, `GaloisCurveCover.galois`).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, TeX l. 465 and proof of Lemma `lem:gm`,
TeX l. 472 (the finite map `p`; checked against source); `b4_IsGaloisCover`. -/
theorem coverFamily_sphereProd_deck {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) (g : G)
    (y : T.Total) : T.sphereProd (T.deck g y) = T.sphereProd y := by
  obtain ⟨x, hx⟩ : ∃ x, (T.fibre (T.projection y) x).val = y :=
    ⟨(T.fibre _).symm ⟨y, rfl⟩, congrArg Subtype.val ((T.fibre _).apply_symm_apply _)⟩
  rw [← hx, T.deck_fibre]
  show (T.projection _, T.sphere _) = (T.projection _, T.sphere _)
  refine Prod.ext ?_ ?_
  · exact (T.fibre _ (g • x)).property.trans (T.fibre _ x).property.symm
  · exact (T.sphere_fibre _ _).trans
      (((cover _).galois.1 g x).trans (T.sphere_fibre _ _).symm)

/-- The map `p = (a, sphere)` as a morphism of `TopCat` evaluates to the family's `sphereProd`.
Source: `ConnectedPuncturedActual.actualSphereProdHom` (definition). -/
theorem actualSphereProdHom_apply (y : (F).Total) : actualSphereProdHom y = (F).sphereProd y := by
  rfl

/-- The deck maps of the actual family lie over `actualSphereProdHom`.
Source: `coverFamily_sphereProd_deck`, `actualSphereProdHom_apply`. -/
theorem actualSphereProdHom_deck (g : PrintedReflectionGroup) (y : (F).Total) :
    actualSphereProdHom ((F).deck g y) = actualSphereProdHom y :=
  (actualSphereProdHom_apply _).trans
    ((coverFamily_sphereProd_deck (F) g y).trans (actualSphereProdHom_apply y).symm)

/-- **The deck-transformation `K[G]`-action on `p_* K`** for the actual printed family:
`g ∈ G = PrintedReflectionGroup` acts by `s ↦ s ∘ (deck g)⁻¹` on locally constant sections and
`K` acts on the coefficients.
PAPER: l.465 ("the pulled-back family of G-covers") + lem:gm l.466–470.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, TeX l. 465 and Lemma `lem:gm`,
TeX l. 466–470 (checked against source); `pushforwardConstDeckRingHom`. -/
def actualDeckRingHom (K : Type) [Field K] :
    MonoidAlgebra K PrintedReflectionGroup →+*
      End ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of K))) :=
  pushforwardConstDeckRingHom actualSphereProdHom K (F).deck
    actualSphereProdHom_deck (coverFamily_deck_mul (F))
    (coverFamily_deck_one (F))

/-- **The deck `K[G]`-module structure on `p_* K`** for the actual printed family: the sheaf of
`K[G]`-modules with the sections of `p_* K`, `K[G]` acting through `actualDeckRingHom K`, with
its underlying abelian sheaf identified with `p_* K` (`endModuleSheafIso`). This is the structure
`𝓜` that unit C8's statements take.
PAPER: l.465 + lem:gm l.466–470 (the `K[G]`-structure of `R¹a_*K` is the deck action).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, TeX l. 465–472 (checked against source);
`endModuleSheaf`, `endModuleSheafIso`. -/
def actualDeckStructure (K : Type) [Field K] :
    SheafModuleStructure (MonoidAlgebra K PrintedReflectionGroup)
      ((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of K))) where
  sheaf := endModuleSheaf _ _ (actualDeckRingHom K)
  underlyingIso := endModuleSheafIso _ _ (actualDeckRingHom K)

/-- **`lem:gm` steps S3–S4 at the deck structure.** `gm_underlying_iso` (unit C8) at
`𝓜 = actualDeckStructure K`, `R = K[G]`, `M = K`: the underlying abelian sheaf of
`R^q π̄_*(p_* K)` with its deck `K[G]`-structure is `R^q a_* K`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, proof, TeX l. 472
(checked against source); `gm_underlying_iso`. -/
theorem gm_underlying_iso_deck (K : Type) [Field K] (q : ℕ) :
    Nonempty ((isotypicHomSheaf (MonoidAlgebra K PrintedReflectionGroup)
        (MonoidAlgebra K PrintedReflectionGroup) (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra K PrintedReflectionGroup))
          actualBaseProjHom).rightDerived q).obj (actualDeckStructure K).sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualProjectionHom).rightDerived q).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of K))) :=
  gm_underlying_iso (MonoidAlgebra K PrintedReflectionGroup) (AddCommGrpCat.of K)
    (actualDeckStructure K) q

/-- **`lem:gm` (i) at the deck structure, as data.** `gmSheafIso` (unit C8) at
`𝓜 = actualDeckStructure K`, the isomorphism behind `gm_sheaf_iso_deck`. -/
def gmSheafIsoDeck {K : Type} [Field K] [NeZero (Nat.card PrintedReflectionGroup : K)]
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra K PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra K PrintedReflectionGroup) V]
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0} actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra K PrintedReflectionGroup) V _).obj
          (actualDeckStructure K).sheaf) ≅ L')
    (q : ℕ) :
    (isotypicHomSheaf (MonoidAlgebra K PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra K PrintedReflectionGroup))
          actualBaseProjHom).rightDerived q).obj (actualDeckStructure K).sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).obj
        ((Stacks.Topology.pushforwardSheafFunctor actualBranchFree.inclusion').obj L') :=
  gmSheafIso V (AddCommGrpCat.of K) (actualDeckStructure K) L' eL q

/-- **`lem:gm` (i) at the deck structure.** `gm_sheaf_iso` (unit C8) at
`𝓜 = actualDeckStructure K`: for a field `K` in which `|G|` is invertible, a finitely generated
`K[G]`-module `V` and `L'` on `𝒰` with `j^* Hom_{K[G]}(V, 𝓜) ≅ L'`, the σ-multiplicity of
`R^q π̄_*` of the deck structure is `R^q π̄_*(j_* L')`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm` (i), TeX l. 468, and its
proof, TeX l. 472 (checked against source); `gm_sheaf_iso`. -/
theorem gm_sheaf_iso_deck {K : Type} [Field K] [NeZero (Nat.card PrintedReflectionGroup : K)]
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra K PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra K PrintedReflectionGroup) V]
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0} actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra K PrintedReflectionGroup) V _).obj
          (actualDeckStructure K).sheaf) ≅ L')
    (q : ℕ) :
    Nonempty ((isotypicHomSheaf (MonoidAlgebra K PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra K PrintedReflectionGroup))
          actualBaseProjHom).rightDerived q).obj (actualDeckStructure K).sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).obj
        ((Stacks.Topology.pushforwardSheafFunctor actualBranchFree.inclusion').obj L')) :=
  ⟨gmSheafIsoDeck V L' eL q⟩

/-- **The `ℚ`-lift in `SheafModuleStructure` form.** Two `ℚ`-vector-space structures `𝓐`, `𝓑` on
abelian sheaves `A`, `B` and an isomorphism `A ≅ B` of abelian sheaves give an isomorphism
`𝓐.sheaf ≅ 𝓑.sheaf` of sheaves of `ℚ`-vector spaces (the input of `sheafIsoFlatIso`).
Paper silent; standard source: Mathlib `AddMonoidHom.toRatLinearMap` (`RationalLift`).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm` (i), TeX l. 468 (the
statement read over `ℚ`; checked against source); `ratSheafIsoOfIsotypicHomIso`. -/
def SheafModuleStructure.ratIsoOfIso {Y : TopCat.{0}} {A B : TopCat.Sheaf AddCommGrpCat.{0} Y}
    (𝓐 : SheafModuleStructure ℚ A) (𝓑 : SheafModuleStructure ℚ B) (φ : A ≅ B) :
    𝓐.sheaf ≅ 𝓑.sheaf :=
  ratSheafIsoOfIsotypicHomIso (𝓐.underlyingIso ≪≫ φ ≪≫ 𝓑.underlyingIso.symm)

/-- `SheafModuleStructure.ratIsoOfIso` lies over the given isomorphism of abelian sheaves.
Source: `isotypicHomSheaf_mapIso_ratSheafIsoOfIsotypicHomIso`. -/
theorem SheafModuleStructure.ratIsoOfIso_underlying {Y : TopCat.{0}}
    {A B : TopCat.Sheaf AddCommGrpCat.{0} Y} (𝓐 : SheafModuleStructure ℚ A)
    (𝓑 : SheafModuleStructure ℚ B) (φ : A ≅ B) :
    𝓐.underlyingIso.symm ≪≫ (isotypicHomSheaf ℚ ℚ Y).mapIso (𝓐.ratIsoOfIso 𝓑 φ) ≪≫
      𝓑.underlyingIso = φ := by
  rw [SheafModuleStructure.ratIsoOfIso, isotypicHomSheaf_mapIso_ratSheafIsoOfIsotypicHomIso]
  ext1
  simp

end HodgeLean.Foundations.Program.G34Native.LemGm
