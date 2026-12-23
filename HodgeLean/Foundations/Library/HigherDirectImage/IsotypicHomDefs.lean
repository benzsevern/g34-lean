module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.HigherDirectImageStalk

/-!
# The σ-multiplicity functor `Hom_R(V, –)` (unit C7 of the Leray chain C, definitions)

`isotypicHom R V` is the functor `M ↦ Hom_R(V, M)` from left `R`-modules to abelian groups, and
`isotypicHomSheaf R V X` applies it section by section to sheaves of `R`-modules on a
topological space `X`, giving abelian sheaves on `X`, the coefficient category of the ported
Stacks layer (`HodgeLean.Ported.Stacks`, F1). For `R = K[G]` and `V = V_σ` this is the
σ-multiplicity `Hom_{K[G]}(V_σ, –)` of `lem:gm` (G34 v1.5, l.472).

The target is `AddCommGrpCat`, the coefficients of F1's `pushforwardSheafFunctor` and its
right derived functors; the `K`-structure is not carried.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

universe u

/-- The σ-multiplicity functor `Hom_R(V, –)` from left `R`-modules to abelian groups: the
preadditive co-Yoneda functor of the module `V`, with values in abelian groups. PAPER: lem:gm proof,
weil-qsqrt3-v1.5.tex l.472 ("taking σ-multiplicity `Hom_{K[G]}(V_σ, –)`"). Source: J.-P. Serre,
Linear Representations of Finite Groups, GTM 42 (1977), §2.6, Theorem 8 (the isotypic decomposition;
citation not checked against the text); Mathlib `preadditiveCoyoneda`. -/
abbrev isotypicHom (R : Type u) [Ring R] (V : Type u) [AddCommGroup V] [Module R V] :
    ModuleCat.{u} R ⥤ AddCommGrpCat.{u} :=
  preadditiveCoyoneda.obj (op (ModuleCat.of R V))

/-- `Hom_R(V, –)` preserves limits, so it sends sheaves to sheaves.
Source: Mathlib `preservesLimits_preadditiveCoyoneda_obj` and
`hasSheafCompose_of_preservesLimitsOfSize`. -/
instance isotypicHom_hasSheafCompose (R : Type u) [Ring R] (V : Type u) [AddCommGroup V]
    [Module R V] (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).HasSheafCompose (isotypicHom R V) :=
  hasSheafCompose_of_preservesLimitsOfSize _

/-- The σ-multiplicity functor applied section by section: a sheaf `F` of `R`-modules on `X` goes to
the abelian sheaf `U ↦ Hom_R(V, F(U))`. PAPER: lem:gm proof, weil-qsqrt3-v1.5.tex l.472
(σ-multiplicity of the sheaf `R¹a_*K`). Source: M. Kashiwara, P. Schapira, Sheaves on Manifolds,
Grundlehren 292 (1990), §2.2, Definition 2.2.1 (sheaves with values in a category, here applied
after `Hom_R(V, –)`; citation not checked against the text); Mathlib `sheafCompose`. -/
abbrev isotypicHomSheaf (R : Type u) [Ring R] (V : Type u) [AddCommGroup V] [Module R V]
    (X : TopCat.{u}) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  sheafCompose (Opens.grothendieckTopology X) (isotypicHom R V)

/-- The sectionwise σ-multiplicity functor is additive.
Source: Mathlib `Functor.Additive` of `preadditiveCoyonedaObj`, applied on sections. -/
instance isotypicHomSheaf_additive (R : Type u) [Ring R] (V : Type u) [AddCommGroup V]
    [Module R V] (X : TopCat.{u}) : (isotypicHomSheaf R V X).Additive where
  map_add {P Q f g} := by
    apply ObjectProperty.hom_ext
    ext U : 2
    exact (isotypicHom R V).map_add

/-- Pushforward of sheaves of `R`-modules is additive (sections over `f⁻¹ U` add pointwise).
Source: Mathlib `TopCat.Sheaf.pushforward`; the same instance for abelian sheaves is
`Stacks.Topology.pushforwardSheafFunctor_additive` in the ported Stacks layer. -/
instance pushforward_moduleCat_additive (R : Type u) [Ring R] {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).Additive where
  map_add := rfl

example (R : Type u) [Ring R] (X : TopCat.{u}) : Abelian (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  inferInstance

example (R : Type u) [Ring R] (X : TopCat.{u}) :
    HasInjectiveResolutions (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  inferInstance

end HodgeLean.Foundations.Library.HigherDirectImage
