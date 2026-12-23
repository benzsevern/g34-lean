module
-- shake: keep-all

public import HodgeLean.Foundations.Library.HigherDirectImage.RestrictBijectiveProofs

/-! Two one-step statements on restriction maps of sheaves to an open `O`, used in `gm_sheaf_iso`
(G34 v1.5, `lem:gm` (i)) between the pushforward comparison at the actual family
(`actual_pushforward_iso_extension`: the unit `p_*K ⟶ j_*j^*p_*K` is an isomorphism) and
`isIso_unit_of_restrict_bijective`:

* `restrict_bijective_of_isIso_unit`: if the unit `G ⟶ j_* j^* G` of an abelian sheaf `G` is an
  isomorphism, every restriction `G(U) → G(U ∩ V)` is bijective (the converse of C4's
  `isIso_unit_of_restrict_bijective`);
* `isotypicHomSheaf_restrict_bijective`: if the underlying abelian sheaf `Hom_R(R, 𝓜)` of a sheaf
  `𝓜` of `R`-modules is isomorphic to an abelian sheaf whose restrictions to `U ∩ O` are bijective,
  then the restrictions of `Hom_R(V, 𝓜)` to `U ∩ O` are bijective, for every `R`-module `V`.

Scope: general sheaf theory on topological spaces (no G34 term), abelian-group and `R`-module
coefficients. Not claimed: any statement on higher direct images. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.HigherDirectImage

/-- **Unit isomorphism gives bijective restrictions.** For an open `V ⊆ Y` with inclusion `j` and an
abelian sheaf `G` on `Y` whose unit `G ⟶ j_* j^* G` of `j^* ⊣ j_*` is an isomorphism, every
restriction `G(U) → G(U ∩ V)` is bijective: on sections over `U` the unit is that restriction,
read through `j^* G (j⁻¹ U) ≅ G(U ∩ V)` (`Topology.IsOpenEmbedding.sheafPullbackIso`).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, proof of Lemma `lem:gm`, TeX l. 472
(`p_*K = j_*p°_*K`, used on sections; checked against source); M. Kashiwara, P. Schapira, Sheaves
on Manifolds, Grundlehren 292 (1990), §2.3, Proposition 2.3.5 (pullback to an open subset is
restriction; citation not checked against the text). PAPER: lem:gm proof l.472 (step S2). -/
theorem restrict_bijective_of_isIso_unit {Y : TopCat.{u}} (V : Opens Y)
    (G : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (hG : IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      V.inclusion').unit.app G))
    (U : Opens Y) :
    Function.Bijective ((TopCat.Sheaf.presheaf G).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) :=
  restrict_bijective_of_isIso_unit_aux V G hG U

/-- **Bijective restrictions pass through the underlying sheaf and `Hom_R(V, –)`.** Let `𝓜` be a
sheaf of `R`-modules on `Y` whose underlying abelian sheaf `Hom_R(R, 𝓜)` is isomorphic to an
abelian sheaf `A` (by `e`), and `O ⊆ Y` open. If every restriction `A(U) → A(U ∩ O)` is bijective,
so is every restriction of `Hom_R(V, 𝓜)`, for every `R`-module `V`: `e` is natural, so the
`R`-linear restrictions of `𝓜` are bijective, and `Hom_R(V, –)` sends an isomorphism to an
isomorphism.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, proof of Lemma `lem:gm`, TeX l. 472
(`p_*K = j_*p°_*K`, then "taking the σ-multiplicity"; checked against source); S. Mac Lane,
Categories for the Working Mathematician, GTM 5, 2nd ed. (1998), Ch. I, §3 (functors preserve
isomorphisms; citation not checked against the text). PAPER: lem:gm proof l.472 (steps S2, S5). -/
theorem isotypicHomSheaf_restrict_bijective {Y : TopCat.{u}} (R : Type u) [Ring R]
    (V : Type u) [AddCommGroup V] [Module R V] (O : Opens Y)
    (𝓜 : TopCat.Sheaf (ModuleCat.{u} R) Y) (A : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (e : (isotypicHomSheaf R R Y).obj 𝓜 ≅ A)
    (hA : ∀ U : Opens Y,
      Function.Bijective ((TopCat.Sheaf.presheaf A).map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op))
    (U : Opens Y) :
    Function.Bijective ((TopCat.Sheaf.presheaf ((isotypicHomSheaf R V Y).obj 𝓜)).map
      (homOfLE (inf_le_left : U ⊓ O ≤ U)).op) :=
  isotypicHomSheaf_restrict_bijective_aux R V O 𝓜 A e hA U

/-- The two statements and C4's `isIso_unit_of_restrict_bijective` in a row: a unit isomorphism at
the underlying sheaf gives one at `Hom_R(V, 𝓜)`. -/
example {Y : TopCat.{u}} (R : Type u) [Ring R] (V : Type u) [AddCommGroup V] [Module R V]
    (O : Opens Y) (𝓜 : TopCat.Sheaf (ModuleCat.{u} R) Y) (A : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (e : (isotypicHomSheaf R R Y).obj 𝓜 ≅ A)
    (hA : IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      O.inclusion').unit.app A)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} O.inclusion').unit.app
      ((isotypicHomSheaf R V Y).obj 𝓜)) :=
  isIso_unit_of_restrict_bijective O _
    (isotypicHomSheaf_restrict_bijective R V O 𝓜 A e (restrict_bijective_of_isIso_unit O A hA))

end HodgeLean.Foundations.Library.HigherDirectImage
