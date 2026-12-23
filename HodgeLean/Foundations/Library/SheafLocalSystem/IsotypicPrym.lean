module

public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicPrymProofs

@[expose] public section

/-!
# Unit C17: the σ-part of `R¹a_*ℚ` as a local system is flatly isomorphic to `prymCohomology`

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the σ-isotypic part of `R¹a_*K` is a local
system on `B`, the Prym local system of the family).
Paper silent on the comparison steps; standard sources: proper base change (Iversen,
Cohomology of Sheaves, VII.1) and sheaf ≅ singular cohomology on manifolds (Bredon, Sheaf Theory
III), citation not checked against the text.

Unit C17 of the Leray chain C. Statements, one per step:

* `fibreIdentification_transport` (flatness; filled, in the open-body-free module
  `FibreIdentification`): the stalk-to-fibre maps of a `FibreIdentification F L` intertwine the
  transport of `ofLocallyConstant F hF` with that of `L`, so a fibre identification is a flat
  isomorphism (`FibreIdentification.flatIso`);
* `higherDirectImage_constants_stalk_singular` (fibre identification by proper base change): for a
  proper separated map `f` whose fibre over `y` is a Hausdorff manifold modelled on a
  finite-dimensional real normed space, the stalk of `R^q f_* ℚ` at `y` is the rational singular
  cohomology of the fibre (proper base change, then unit C18 `sheafH_constant_equiv_singular`);
* `isotypicHomSheaf_stalk` (the σ-projection commutes with it): `Hom_R(V, –)` commutes with stalks
  for a finitely presented `V`;
* `isotypicR1_fibreIdentification` (assembly at the actual printed family): the `ℚ`-form of the
  σ-multiplicity `Hom_{ℚ[G]}(V, R¹π̄_*(p_*ℚ))` of the deck structure (unit C8b; by unit C8's
  `gm_underlying_iso` its underlying sheaf is the σ-part of `R¹a_*ℚ`), for the rational σ-module
  `V`, has a fibre identification with `prymCohomology`;
* `isotypicR1_flatIso_prymCohomology`: the flat isomorphism C19 composes with
  `(sheafIsoFlatIso gm_sheaf_iso).symm`.

Not claimed: local constancy of the σ-part (unit C11 supplies it, here the binder `hF`); the
monodromy statements of lem:gm (ii), (iii) (units C12–C16); anything about the `K`-structure
beyond `ℚ`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Foundations.Library.SheafLocalSystem

open MarkedCompactTotal (printedCommonWindowFamily)

/-- **Proper base change at a point, read in singular cohomology.** For a proper separated map
`f : X → Y` whose fibre over `y` is a Hausdorff space with an atlas modelled on a finite-dimensional
real normed space, the stalk at `y` of `R^q f_* ℚ` is additively isomorphic to the rational singular
cohomology `H^q(f⁻¹(y); ℚ)` of the fibre. Source: Iversen, *Cohomology of Sheaves*, Universitext
(1986), §VII.1, proper base change (`(R^q f_* F)_y ≅ H^q(f⁻¹(y), F)`; citation not checked against
the text), in F1's port `TopologicalSpace.ProperBaseChange.higherDirectImageStalkIsoSheafH` (The
Stacks Project, Tag 09V5); Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1, Theorem III.1.1
(citation not checked against the text), in unit C18's
`SheafSingular.sheafH_constant_equiv_singular`. Paper silent; standard sources: Iversen VII.1 and
Bredon III.1 (citation not checked against the text). PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.467
(`R¹a_*K` at `b` is `H¹(C_b; K)`). -/
theorem higherDirectImage_constants_stalk_singular {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y)) (y : Y)
    [ChartedSpace E ↥(TopologicalSpace.ProperBaseChange.fiber f y)]
    [T2Space ↥(TopologicalSpace.ProperBaseChange.fiber f y)] (q : ℕ) :
    Nonempty (ToType (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q ⋙
        Stacks.Topology.sheafStalkFunctor y).obj
          (HodgeLean.Topology.RationalSheafComparison.constants X)) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ
        (TopCat.of ↥(TopologicalSpace.ProperBaseChange.fiber f y)) q) :=
  IsotypicPrymProofs.higherDirectImage_constants_stalk_singular_aux (E := E) f hf hsep y q

/-- **`Hom_R(V, –)` commutes with stalks.** For a finitely presented `R`-module `V` and a sheaf `𝓜`
of `R`-modules, the stalk at `x` of the abelian sheaf `U ↦ Hom_R(V, 𝓜(U))` is `Hom_R(V, 𝓜_x)`.
Source: Bourbaki, *Algèbre commutative*, ch. I, §2, no. 10, Prop. 11 (citation not checked against
the text: `Hom_R(V, –)` commutes with filtered colimits for a finitely presented `V`);
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.2 (stalks as filtered
colimits; citation not checked against the text). PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm proof
l.472 ("taking the σ-multiplicity is exact"). -/
theorem isotypicHomSheaf_stalk {R : Type} [Ring R] (V : Type) [AddCommGroup V] [Module R V]
    [Module.FinitePresentation R V] {X : TopCat.{0}} (𝓜 : TopCat.Sheaf (ModuleCat.{0} R) X)
    (x : X) :
    Nonempty ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
        ((isotypicHomSheaf R V X).obj 𝓜).presheaf ≅
      (isotypicHom R V).obj ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).obj 𝓜.presheaf)) :=
  IsotypicPrymProofs.isotypicHomSheaf_stalk_aux V 𝓜 x

/-- **The σ-part of `R¹a_*ℚ` is fibrewise `prymCohomology` (assembly).** For the actual printed
family and the rational σ-module `V`, any `ℚ`-form `𝓐` of the σ-multiplicity
`Hom_{ℚ[G]}(V, R¹π̄_*(p_*ℚ))` of the deck structure has a fibre identification with
`prymCohomology`: at `b`, proper base change and unit C18 identify the stalk of `R¹a_*ℚ` with
`H¹(C_b; ℚ)` (`higherDirectImage_constants_stalk_singular`), the σ-multiplicity commutes with the
stalk (`isotypicHomSheaf_stalk`), and the σ-part of `H¹(C_b; ℚ)` maps isomorphically onto the
quotient of `H¹(C_b; ℚ)` by the functionals vanishing on the Prym periods.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm`, l.466–473 (the σ-part of
`R¹a_*K` is the Prym local system; checked against source), and §4, l.202 (the σ-isotypic part of
`H_1(J(C), ℚ)` is `V_σ ⊗_K M` with `H_1(A_σ, ℚ) ≅ M`; checked against source).
Paper silent on the comparison steps; standard sources: proper base change (Iversen,
Cohomology of Sheaves, VII.1) and sheaf ≅ singular cohomology on manifolds (Bredon, Sheaf Theory
III), citation not checked against the text. -/
theorem isotypicR1_fibreIdentification
    (walks : HasWalks (compactDeck (printedCommonWindowFamily
      MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)))
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    (hV : RationalSigmaModule V)
    (𝓐 : LemGm.SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          LemGm.actualBaseProjHom).rightDerived 1).obj (LemGm.actualDeckStructure ℚ).sheaf))) :
    Nonempty (FibreIdentification 𝓐.sheaf
      (PrymCohomology.prymCohomology MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual walks)) :=
  IsotypicPrymProofs.isotypicR1_fibreIdentification_aux walks V hV 𝓐

/-- **`isotypicR1_flatIso_prymCohomology` (unit C17).** The σ-part of `R¹a_*ℚ` of the actual
printed family, read as the local system of the locally constant sheaf `𝓐.sheaf`, is flatly
isomorphic to `prymCohomology`, through a fibre identification chosen from
`isotypicR1_fibreIdentification` (any two choices differ by a flat automorphism).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm`, l.466–473 (checked against
source); `FibreIdentification.flatIso`.
Paper silent on the comparison steps; standard sources: proper base change (Iversen,
Cohomology of Sheaves, VII.1) and sheaf ≅ singular cohomology on manifolds (Bredon, Sheaf Theory
III), citation not checked against the text. -/
-- choice-def: `isotypicR1_fibreIdentification` is an existence statement
def isotypicR1_flatIso_prymCohomology
    (walks : HasWalks (compactDeck (printedCommonWindowFamily
      MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)))
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    (hV : RationalSigmaModule V)
    (𝓐 : LemGm.SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          LemGm.actualBaseProjHom).rightDerived 1).obj (LemGm.actualDeckStructure ℚ).sheaf)))
    (hF : d1_LocalSystem.IsLocallyConstantSheaf 𝓐.sheaf) :
    (d1_LocalSystem.ofLocallyConstant 𝓐.sheaf hF).FlatIso
      (PrymCohomology.prymCohomology MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual walks) :=
  (Classical.choice (isotypicR1_fibreIdentification walks V hV 𝓐)).flatIso hF

end HodgeLean.Foundations.Library.SheafLocalSystem
