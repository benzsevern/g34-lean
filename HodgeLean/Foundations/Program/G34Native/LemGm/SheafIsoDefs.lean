module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual
public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHomDefs

/-! Definitions for unit C8 of the Leray chain C (`gm_sheaf_iso`, `lem:gm` (i) in sheaf form,
weil-qsqrt3 v1.5 TeX l. 465–474): the two projections `a : 𝒞 → B` and `π̄ : B × ℙ¹ → B` of the
actual printed family as morphisms of `TopCat` (TeX l. 465), and the datum of a sheaf of
`R`-modules whose underlying abelian sheaf is a given abelian sheaf
(`SheafModuleStructure`), the form in which the `K[G]`-module structure of `p_* K` enters
(TeX l. 472). The underlying abelian sheaf of a sheaf `𝓜` of `R`-modules is read as
`Hom_R(R, 𝓜)` (`isotypicHomSheaf R R`), the σ-multiplicity functor of unit C7 at the free module
of rank one, which is the forgetful functor up to evaluation at `1`. -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.HigherDirectImage

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

/-- The projection `π̄ : B × ℙ¹ → B` onto the base `B = boundary_punctured 17`, as a morphism of
`TopCat`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, paragraph before Lemma `lem:gm`, TeX
l. 465 ("`a : 𝒞 → B` and `π̄ : B × ℙ¹ → B` the projections"; checked against source). -/
def actualBaseProjHom :
    TopCat.of (boundary_punctured 17 × OnePoint ℂ) ⟶ TopCat.of (boundary_punctured 17) :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The projection `a : 𝒞 → B` of the total space of the actual printed family
`printedCommonWindowFamily actualCover actualMonodromy` onto its base, as a morphism of `TopCat`,
defined as the composite `p ≫ π̄` of `p = (a, sphere) = actualSphereProdHom` and `π̄`, the
factorization the Leray step of `lem:gm` uses; its underlying map is the family's `projection`
(see the Checks module).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, paragraph before Lemma `lem:gm`, TeX
l. 465, and proof, TeX l. 472 ("Leray for `a = π̄ ∘ p`"; checked against source). -/
def actualProjectionHom : TopCat.of (F).Total ⟶ TopCat.of (boundary_punctured 17) :=
  ConnectedPuncturedActual.actualSphereProdHom ≫ actualBaseProjHom

/-- `π̄_*` on abelian sheaves is additive (the instance `pushforwardSheafFunctor_additive` of the
ported Stacks layer, named at `π̄`, where instance search does not find it).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive` (sections over `π̄⁻¹ U` add
pointwise). -/
instance actualBaseProjHom_additive :
    (Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

/-- `a_*` on abelian sheaves is additive (as for `π̄`).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
instance actualProjectionHom_additive :
    (Stacks.Topology.pushforwardSheafFunctor actualProjectionHom).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

/-- `π̄_*` on sheaves of `R`-modules is additive (unit C7's `pushforward_moduleCat_additive`,
named at `π̄`, where instance search does not find it).
Source: `HodgeLean.Foundations.Library.HigherDirectImage.pushforward_moduleCat_additive`. -/
instance actualBaseProjHom_moduleCat_additive (R : Type) [Ring R] :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) actualBaseProjHom).Additive :=
  pushforward_moduleCat_additive R _

/-- An `R`-module structure on an abelian sheaf `A` on `Y`: a sheaf `sheaf` of `R`-modules on `Y`
with an isomorphism of its underlying abelian sheaf `Hom_R(R, sheaf)` onto `A`. In `lem:gm` the
abelian sheaf is `p_* K` and `R = K[G]`, acting through the deck transformations of the cover; the
statements of unit C8 hold for every such structure. Source: weil-qsqrt3 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.1, proof of Lemma `lem:gm`, TeX l. 472 (the σ-multiplicity
`Hom_{K[G]}(V_σ, –)` of `R¹a_*K`, which needs the `K[G]`-module structure; checked against source);
M. Kashiwara, P. Schapira, Sheaves on Manifolds, Grundlehren 292 (1990), §2.2, Definition 2.2.1
(sheaves with values in a category; citation not checked against the text). -/
structure SheafModuleStructure (R : Type) [Ring R] {Y : TopCat.{0}}
    (A : TopCat.Sheaf AddCommGrpCat.{0} Y) where
  /-- The sheaf of `R`-modules. -/
  sheaf : TopCat.Sheaf (ModuleCat.{0} R) Y
  /-- Its underlying abelian sheaf is `A`. -/
  underlyingIso : (isotypicHomSheaf R R Y).obj sheaf ≅ A

end HodgeLean.Foundations.Program.G34Native.LemGm
