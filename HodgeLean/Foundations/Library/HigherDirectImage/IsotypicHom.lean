module

public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHomProofs

/-!
# The σ-multiplicity is exact and commutes with `R^q f_*` and `f_*` (unit C7 of the Leray chain C)

Step S5 of the proof of `lem:gm` (G34 v1.5, l.472): taking the σ-multiplicity
`Hom_{K[G]}(V_σ, –)` is exact, so it may be taken before or after the higher direct images of
the Leray step S4. Three statements:

* `isotypicHom_exact` (Maschke): for a finite group `G` whose order is invertible in the field
  `K`, the functor `Hom_{K[G]}(V, –)` sends exact short complexes of `K[G]`-modules to exact short
  complexes of abelian groups, for every `K[G]`-module `V`.
* `isotypicHom_pushforward`: for every continuous map `f : X ⟶ Y`, the sectionwise
  `Hom_R(V, –)` commutes with `f_*` (a functor isomorphism; `j_*` is the case `f = j`, an open
  inclusion).
* `isotypicHom_higherDirectImage`: for a finitely generated projective `R`-module `V`, the
  sectionwise `Hom_R(V, –)` commutes with `R^q f_*`, the right derived functors of the
  pushforward of sheaves of `R`-modules and of abelian sheaves (F1's `pushforwardSheafFunctor`).
  For `R = K[G]` with `|G|` invertible in `K` and `V` finite-dimensional, Maschke gives the
  projectivity (`isotypicHom_exact`'s input), see the Checks module.

Scope: general homological algebra and sheaves on topological spaces; no G34 term. Used in `gm_sheaf_iso` and
`isotypicR1_flatIso_prymCohomology`. The coefficient target is `AddCommGrpCat`, the coefficients of the ported Stacks
layer; the `K`-linear structure of `Hom_{K[G]}(V, –)` is not carried. Not claimed: any statement about a particular
family, local system or representation. The statement `isotypicHom_higherDirectImage` rests on the two inputs
`isotypicHomSheaf_preservesHomology` (exactness on sheaves) and `isotypicHomSheaf_isZero_higherDirectImage` (acyclicity
on injectives, reduced to its free case `isotypicHomSheaf_isZero_higherDirectImage_free`), stated here with their own
`Source:` lines; its assembly from them uses the ported F1 statements
`Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso` and
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

universe u

/-- **Maschke: the σ-multiplicity is exact.** If `G` is finite and `|G|` is invertible in the field
`K`, then for every `K[G]`-module `V` the functor `Hom_{K[G]}(V, –)` sends exact short complexes of
`K[G]`-modules to exact short complexes. PAPER: lem:gm proof, weil-qsqrt3-v1.5.tex l.472 ("taking
σ-multiplicity `Hom_{K[G]}(V_σ, –)` is exact"); feeds lem:gm (i), l.468. Source: J.-P. Serre, Linear
Representations of Finite Groups, GTM 42 (1977), §1.3, Theorem 1 and the remark after it (fields of
characteristic prime to g); citation not checked against the text; Mathlib
`MonoidAlgebra.Submodule.exists_isCompl` (Maschke) and `Module.projective_of_isSemisimpleRing`. -/
theorem isotypicHom_exact {K G : Type u} [Field K] [Group G] [Finite G]
    [NeZero (Nat.card G : K)] (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    (S : ShortComplex (ModuleCat.{u} (MonoidAlgebra K G))) (hS : S.Exact) :
    (S.map (isotypicHom (MonoidAlgebra K G) V)).Exact :=
  isotypicHom_exact_aux V S hS

example (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) V]
    (S : ShortComplex (ModuleCat.{0} (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))))
    (hS : S.Exact) :
    (S.map (isotypicHom (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) V)).Exact :=
  haveI : NeZero (Nat.card (Multiplicative (ZMod 2)) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  isotypicHom_exact V S hS

/-- **The σ-multiplicity commutes with pushforward.** For a continuous map `f : X ⟶ Y`, taking
`Hom_R(V, –)` section by section commutes with `f_*`: both send `F` to `U ↦ Hom_R(V, F(f⁻¹ U))`. For
an open inclusion `j` this is the commutation with `j_*`. PAPER: lem:gm proof, weil-qsqrt3-v1.5.tex
l.472 (`p_*K = j_*p°_*K`, then σ-multiplicity); feeds lem:gm (i), l.468. Source: M. Kashiwara, P.
Schapira, Sheaves on Manifolds, Grundlehren 292 (1990), §2.3, Definition 2.3.1 (the direct image
`f_*`, sections over `f⁻¹ U`; citation not checked against the text). -/
def isotypicHom_pushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [Ring R]
    (V : Type u) [AddCommGroup V] [Module R V] :
    TopCat.Sheaf.pushforward (ModuleCat.{u} R) f ⋙ isotypicHomSheaf R V Y ≅
      isotypicHomSheaf R V X ⋙ Stacks.Topology.pushforwardSheafFunctor f :=
  isotypicHom_pushforward_aux f R V

example {X : TopCat.{0}} (U : Opens X) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} ℤ) U.inclusion' ⋙ isotypicHomSheaf ℤ ℤ X ≅
      isotypicHomSheaf ℤ ℤ ((Opens.toTopCat X).obj U) ⋙
        Stacks.Topology.pushforwardSheafFunctor U.inclusion' :=
  isotypicHom_pushforward U.inclusion' ℤ ℤ

/-- **Exactness on sheaves.** For a finitely generated projective `R`-module `V`, the sectionwise
functor `Hom_R(V, –)` from sheaves of `R`-modules to abelian sheaves preserves homology. PAPER:
lem:gm proof, weil-qsqrt3-v1.5.tex l.472 (σ-multiplicity exact, applied to sheaves); feeds lem:gm
(i), l.468. Source: R. Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II, §1, Exercise 1.2 and
Ch. III, §2 (kernels and images of sheaves; citation not checked against the text): `Hom_R(V, –)` is
a direct summand of `(–)^n` when `V ⊕ W ≅ R^n`. -/
theorem isotypicHomSheaf_preservesHomology (R : Type u) [Ring R] (V : Type u)
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V] (X : TopCat.{u}) :
    (isotypicHomSheaf R V X).PreservesHomology :=
  isotypicHomSheaf_preservesHomology_aux R V X

example (X : TopCat.{0}) : (isotypicHomSheaf ℤ ℤ X).PreservesHomology :=
  isotypicHomSheaf_preservesHomology ℤ ℤ X

/-- **Acyclicity on injectives, free case.** For `n : ℕ` and an injective sheaf `I` of `R`-modules on `X`, the abelian
sheaf `Hom_R(R^n, I)` (the underlying abelian sheaf of `I^n`) has no higher direct images under any continuous map `f`.
PAPER: lem:gm proof, weil-qsqrt3-v1.5.tex l.472 (σ-multiplicity taken through `R¹a_*`); feeds lem:gm (i), l.468. Source:
R. Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, Lemma 2.4 (injective sheaves of modules are flasque),
Proposition 2.5 (flasque sheaves are acyclic) and Proposition 8.1 (`R^p f_*` is the sheaf of `H^p(f⁻¹ U, –)`); citation
not checked against the text. The Stacks Project (2024), Tag 03FD (the underlying abelian sheaf of an injective module
sheaf is acyclic; ported for sheaves of modules over a sheaf of rings as
`Stacks.Cohomology.ModuleComparison.rightAcyclic_toSheaf_obj_of_injective`). -/
theorem isotypicHomSheaf_isZero_higherDirectImage_free {X Y : TopCat.{u}} (f : X ⟶ Y)
    (R : Type u) [Ring R] (n : ℕ) (I : TopCat.Sheaf (ModuleCat.{u} R) X) [Injective I] (p : ℕ)
    (hp : 0 < p) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived p).obj
      ((isotypicHomSheaf R (Fin n → R) X).obj I)) :=
  isotypicHomSheaf_isZero_higherDirectImage_free_aux f R n I p hp

example {X Y : TopCat.{0}} (f : X ⟶ Y) (I : TopCat.Sheaf (ModuleCat.{0} ℤ) X) [Injective I] :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived 2).obj
      ((isotypicHomSheaf ℤ (Fin 3 → ℤ) X).obj I)) :=
  isotypicHomSheaf_isZero_higherDirectImage_free f ℤ 3 I 2 two_pos

/-- **Acyclicity on injectives.** For a finitely generated projective `R`-module `V` and an injective
sheaf `I` of `R`-modules on `X`, the abelian sheaf `Hom_R(V, I)` has no higher direct images under any
continuous map `f`. PAPER: lem:gm proof, weil-qsqrt3-v1.5.tex l.472 (σ-multiplicity taken through
`R¹a_*`); feeds lem:gm (i), l.468. Source: R. Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III,
Lemma 2.4 and Proposition 2.5 (citation not checked against the text), reduced to the free case
`isotypicHomSheaf_isZero_higherDirectImage_free`: `V` is a direct summand of `R^n` (finitely generated
projective), so `Hom_R(V, I)` is a retract of `Hom_R(R^n, I)`. -/
theorem isotypicHomSheaf_isZero_higherDirectImage {X Y : TopCat.{u}} (f : X ⟶ Y)
    (R : Type u) [Ring R] (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Module.Projective R V] (I : TopCat.Sheaf (ModuleCat.{u} R) X) [Injective I] (p : ℕ)
    (hp : 0 < p) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived p).obj
      ((isotypicHomSheaf R V X).obj I)) :=
  isotypicHomSheaf_isZero_higherDirectImage_aux f R V I p hp

example {X Y : TopCat.{0}} (f : X ⟶ Y) (I : TopCat.Sheaf (ModuleCat.{0} ℤ) X) [Injective I] :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived 1).obj
      ((isotypicHomSheaf ℤ ℤ X).obj I)) :=
  isotypicHomSheaf_isZero_higherDirectImage f ℤ ℤ I 1 Nat.one_pos

/-- **The σ-multiplicity commutes with higher direct images.** For a finitely generated
projective `R`-module `V`, a continuous map `f : X ⟶ Y`, a sheaf `F` of `R`-modules on `X` and
`q : ℕ`, `Hom_R(V, R^q f_* F) ≅ R^q f_* Hom_R(V, F)`, with `R^q f_*` the right derived functors of
pushforward of sheaves of `R`-modules on the left and of abelian sheaves on the right.
PAPER: lem:gm proof, weil-qsqrt3-v1.5.tex l.472 (Leray for `a = π̄ ∘ p`, then the exact
σ-multiplicity); feeds lem:gm (i), l.468.
Source: The Stacks Project (2024), Tag 015M (right derived functors of a composite; ported at
Stacks commit c496df0 as `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`, checked
against the ported source), with an exact outer functor
(`Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso`, same port). -/
theorem isotypicHom_higherDirectImage {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [Ring R]
    (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (q : ℕ) :
    Nonempty ((isotypicHomSheaf R V Y).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).rightDerived q).obj F) ≅
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj
        ((isotypicHomSheaf R V X).obj F)) :=
  ⟨isotypicHomHigherDirectImageIso f R V F q⟩

example {X Y : TopCat.{0}} (f : X ⟶ Y) (F : TopCat.Sheaf (ModuleCat.{0} ℤ) X) :
    Nonempty ((isotypicHomSheaf ℤ ℤ Y).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℤ) f).rightDerived 1).obj F) ≅
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived 1).obj
        ((isotypicHomSheaf ℤ ℤ X).obj F)) :=
  isotypicHom_higherDirectImage f ℤ ℤ F 1

end HodgeLean.Foundations.Library.HigherDirectImage
