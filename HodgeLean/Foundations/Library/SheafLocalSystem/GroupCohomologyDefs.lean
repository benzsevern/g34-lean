module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ToSheaf
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalSystemPullback
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.PullbackMap

@[expose] public section

/-!
# Sheaf cohomology of a local system and its monodromy representation: definitions

Unit C9 of the Leray chain C. Two pieces of data that the comparison
`sheafH1_localSystem_equiv_groupCohomology` (in
`HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomology`) relates:

* `d1_LocalSystem.toAbSheaf`: the sheaf of flat sections of unit C1 (`d1_LocalSystem.toSheaf`, a
  sheaf of `ℚ`-modules) read as a sheaf of abelian groups, which is where Mathlib's sheaf
  cohomology `CategoryTheory.Sheaf.H` (and the ported Stacks layer F1) lives;
* `d1_LocalSystem.monodromy`: the action of the fundamental group `π₁(B, x₀)` on the fibre
  `L_{x₀}` by transport along loops, a `ℚ`-linear representation; `Rep.of` of it is the
  coefficient module of Mathlib's group cohomology `groupCohomology.H1`.

For the naturality of that comparison, the pullback data along a
continuous map `f : B' → B`:

* `d1_LocalSystem.pullback` (main, `Foundations/Program/PeriodBoundary/BoundaryLocalSystemPullback`):
  the pulled-back local system `f^*L` (precompose with `FundamentalGroupoid.map f`);
* `d1_LocalSystem.sheafH1Comap`: `H¹(B, L) → H¹(B', f^*L)`, F1's pullback on sheaf cohomology
  `TopCat.SheafCohomology.cohomologyPullback` followed by the map induced by the morphism
  `f⁻¹(L.toAbSheaf) ⟶ (f^*L).toAbSheaf` adjoint to pulling back flat sections;
* `d1_LocalSystem.monodromyH1Comap`: `H¹(π₁(B, x₀), L_{x₀}) → H¹(π₁(B', x'), L_{f x'})`,
  `groupCohomology.map` along `π₁(B', x') → π₁(B, f x') → π₁(B, x₀)` (the second arrow is
  conjugation by a path `γ` from `x₀` to `f x'`), with coefficient map transport along `γ`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)

/-- The sheaf of flat sections of `L` as a sheaf of abelian groups: the sheaf of `ℚ`-modules
`L.toSheaf` composed with the forgetful functor `ModuleCat ℚ ⥤ AddCommGrpCat`, which preserves
limits.
Source: Mathlib `CategoryTheory.sheafCompose`; Kashiwara–Schapira, *Sheaves on Manifolds*,
Grundlehren 292 (1990), §2.7 (the sheaf of a local system; citation not checked against the text).
PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the monodromy is
[DW1, Lemma 2.2 and Theorem 2.5]"), read through DW1 §1.3 Prop. 1.1 (i). -/
def toAbSheaf : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0} :=
  (sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj L.toSheaf

example (U : Opens B) :
    L.toAbSheaf.obj.obj (op U) =
      (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).obj (L.toSheaf.obj.obj (op U)) := rfl

/-- The monodromy representation of `L` at `x₀`: a loop class `γ ∈ π₁(B, x₀)` acts on the fibre
`L_{x₀}` by transport along `γ`. Multiplication in `FundamentalGroup` is composition in the order of
`Function.comp` (`(γ * δ).asHom = δ.asHom ≫ γ.asHom`), so this is a left action. Source:
Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.1, p. 3 (*Variation of local systems and parabolic
cohomology*; a local system corresponds to a representation `ρ : π₁(U, x₀) → GL(V)`; checked against
source, DW1 v2 p. 3–4, which writes the action on the right); Mathlib `FundamentalGroup`,
`Representation`. PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description
of the monodromy is [DW1, Lemma 2.2 and Theorem 2.5]"). -/
def monodromy (x₀ : B) : Representation ℚ (FundamentalGroup B x₀) (L.fiber x₀) where
  toFun γ := (L.functor.map γ.asHom).hom
  map_one' := by
    change (L.functor.map (𝟙 _)).hom = LinearMap.id
    rw [L.functor.map_id]
    rfl
  map_mul' γ δ := by
    change (L.functor.map (δ.asHom ≫ γ.asHom)).hom =
      (L.functor.map γ.asHom).hom ∘ₗ (L.functor.map δ.asHom).hom
    rw [L.functor.map_comp]
    rfl

example (x₀ : B) (γ : FundamentalGroup B x₀) (v : L.fiber x₀) :
    L.monodromy x₀ γ v = (L.functor.map γ.asHom).hom v := rfl

/-- The monodromy action is transport along the loop class.
Source: `d1_LocalSystem.transport` (the same functor applied to the class). -/
theorem monodromy_apply (x₀ : B) (γ : FundamentalGroup B x₀) (v : L.fiber x₀) :
    L.monodromy x₀ γ v = L.transport γ.asHom v := rfl

example (x₀ : B) (v : L.fiber x₀) : L.monodromy x₀ 1 v = v := by
  rw [map_one]
  rfl

end d1_LocalSystem

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs

/-- For a functor `F` to `ℚ`-modules and an isomorphism `α : b ≅ a`, `F α.inv` intertwines
`F (α.inv ≫ m ≫ α.hom)` with `F m`.
Source: `CategoryTheory.Functor.map_comp`, `CategoryTheory.Iso.hom_inv_id`. -/
theorem functor_map_conj_intertwine {C : Type*} [CategoryTheory.Category C]
    (F : CategoryTheory.Functor C (ModuleCat.{0} ℚ)) {a b : C} (α : b ≅ a) (m : b ⟶ b) :
    (F.map α.inv).hom ∘ₗ (F.map (α.inv ≫ m ≫ α.hom)).hom = (F.map m).hom ∘ₗ (F.map α.inv).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← F.map_comp, ← F.map_comp,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, CategoryTheory.Iso.hom_inv_id,
    CategoryTheory.Category.comp_id]

end HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)

/-- Pulling back a flat section of `L` over `U` along `f` gives a flat section of `f^*L` over
`f⁻¹(U)`.
Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.3 (inverse
images; citation not checked against the text); `d1_LocalSystem.pullback_transport`. -/
theorem isFlatSection_comap {B' : Type} [TopologicalSpace B'] (f : C(B', B)) (U : Opens B)
    {s : ∀ x : U, L.fiber x} (hs : L.IsFlatSection U s) :
    (L.pullback f).IsFlatSection ((Opens.map (TopCat.ofHom f)).obj U)
      (fun x ↦ s ⟨f x, x.2⟩) := by
  intro x
  obtain ⟨W, hWU, hxW, h⟩ := hs ⟨f x, x.2⟩
  refine ⟨⟨f ⁻¹' W, W.isOpen.preimage f.continuous⟩, fun y hy ↦ hWU hy, hxW, ?_⟩
  intro y z hy hz γ hγ
  rw [L.pullback_transport f]
  exact h (f y) (f z) hy hz (γ.map f.continuous) (fun t ↦ hγ t)

/-- The morphism of abelian sheaves `L.toAbSheaf ⟶ f_*((f^*L).toAbSheaf)` that pulls back flat
sections along `f`. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.3
(citation not checked against the text); `isFlatSection_comap`. -/
def toAbSheafComapHom {B' : Type} [TopologicalSpace B'] (f : C(B', B)) :
    L.toAbSheaf ⟶ (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).obj
      (L.pullback f).toAbSheaf :=
  ObjectProperty.homMk
    { app := fun U ↦ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).map (ModuleCat.ofHom
        { toFun := fun s ↦ ⟨fun x ↦ s.1 ⟨f x, x.2⟩, L.isFlatSection_comap f U.unop s.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
      naturality := fun _ _ _ ↦ rfl }

/-- The pullback on first sheaf cohomology `H¹(B, L) → H¹(B', f^*L)`: F1's `cohomologyPullback` to
`H¹(B', f⁻¹ L)`, then the map induced by the adjoint `f⁻¹(L.toAbSheaf) ⟶ (f^*L).toAbSheaf` of
`toAbSheafComapHom`. Source: Iversen, *Cohomology of Sheaves* (1986), ch. II, §5 (inverse image on
cohomology; citation not checked against the text); F1 `TopCat.SheafCohomology.cohomologyPullback`
(`HodgeLean/Ported/Stacks/Weil/Topology/Sheaves/Cohomology/PullbackMap.lean`). PAPER: lem:gm
(weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the monodromy is [DW1,
Lemma 2.2 and Theorem 2.5]"). -/
def sheafH1Comap {B' : Type} [TopologicalSpace B'] (f : C(B', B)) :
    Sheaf.H.{0} L.toAbSheaf 1 →+ Sheaf.H.{0} (L.pullback f).toAbSheaf 1 :=
  (Sheaf.H.map
      (((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm
        (L.toAbSheafComapHom f)) 1).comp
    (TopCat.SheafCohomology.cohomologyPullback (TopCat.ofHom f) L.toAbSheaf 1)

example {B' : Type} [TopologicalSpace B'] (f : C(B', B)) :
    L.sheafH1Comap f 0 = 0 := map_zero _

/-- The isomorphism `mk (f x') ≅ mk x₀` of the fundamental groupoid given by the reversed path
`γ` from `x₀` to `f x'`; conjugation by it moves loops at `f x'` to loops at `x₀`.
Source: Mathlib `asIso`, `Iso.conj`; Hatcher, *Algebraic Topology* (2002), §1.1, Prop. 1.5
(change of base point; citation not checked against the text). -/
def basePointIso {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x₀ : B} (x' : B')
    (γ : Path x₀ (f x')) : FundamentalGroupoid.mk (f x') ≅ FundamentalGroupoid.mk x₀ :=
  (asIso (show FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (f x') from
    Path.Homotopic.Quotient.mk γ)).symm

/-- The group homomorphism `π₁(B', x') → π₁(B, x₀)`: push a loop forward along `f`, then conjugate
by the path `γ` from `x₀` to `f x'`.
Source: Hatcher, *Algebraic Topology* (2002), §1.1, Prop. 1.5 and §1.1 (induced homomorphisms;
citation not checked against the text); Mathlib `FundamentalGroup.map`, `Iso.conj`. -/
def fundamentalGroupComap {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x₀ : B} (x' : B')
    (γ : Path x₀ (f x')) : FundamentalGroup B' x' →* FundamentalGroup B x₀ :=
  (basePointIso f x' γ).conj.toMonoidHom.comp (FundamentalGroup.map f x')

example {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x₀ : B} (x' : B')
    (γ : Path x₀ (f x')) : fundamentalGroupComap f x' γ 1 = 1 := map_one _

/-- Transport along `γ`, `L_{x₀} → L_{f x'}`, intertwines the monodromy of `L` restricted along
`fundamentalGroupComap f x' γ` with the monodromy of `f^*L` at `x'`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.1, p. 3 (local systems as
representations; checked against source). -/
def monodromyComapHom {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x₀ : B} (x' : B')
    (γ : Path x₀ (f x')) :
    Rep.res (fundamentalGroupComap f x' γ) (Rep.of (L.monodromy x₀)) ⟶
      Rep.of ((L.pullback f).monodromy x') :=
  Rep.ofHom
    { toLinearMap := (L.functor.map (basePointIso f x' γ).inv).hom
      isIntertwining' := fun h ↦
        HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs.functor_map_conj_intertwine L.functor (basePointIso f x' γ)
          (show FundamentalGroupoid.mk (f x') ⟶ FundamentalGroupoid.mk (f x') from
            (FundamentalGroupoid.map f).map h.asHom) }

/-- The map on first group cohomology `H¹(π₁(B, x₀), L_{x₀}) → H¹(π₁(B', x'), L_{f x'})` along
`fundamentalGroupComap f x' γ`, with coefficient map transport along `γ`.
Source: Mathlib `groupCohomology.map`; Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3,
Prop. 1.1 (i), p. 4 (the comparison is canonical; checked against source).
PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the
monodromy is [DW1, Lemma 2.2 and Theorem 2.5]"). -/
def monodromyH1Comap {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x₀ : B} (x' : B')
    (γ : Path x₀ (f x')) :
    groupCohomology.H1 (Rep.of (L.monodromy x₀)) →+
      groupCohomology.H1 (Rep.of ((L.pullback f).monodromy x')) :=
  (groupCohomology.map (fundamentalGroupComap f x' γ) (L.monodromyComapHom f x' γ) 1).hom
    |>.toAddMonoidHom

example {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x₀ : B} (x' : B')
    (γ : Path x₀ (f x')) : L.monodromyH1Comap f x' γ 0 = 0 := map_zero _

end d1_LocalSystem

end HodgeLean.Foundations.Program
