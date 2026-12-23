module

public import HodgeLean.Foundations.Program.VariationHodgePeriod
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Sheaves.Forget
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

@[expose] public section

/-!
# The sheaf of flat sections of a rational local system: definitions

Unit C1 of the Leray chain C. A `d1_LocalSystem` is a representation of the
fundamental groupoid; this file attaches to it the sheaf of `ℚ`-modules of its flat sections.

A section over an open `U` is a function `s x ∈ L_x` for `x ∈ U` that is *flat*: every point of
`U` has an open neighbourhood `W ⊆ U` such that for every path `γ` inside `W` from `y` to `z`,
transport along `γ` sends `s y` to `s z`. Flatness is a local predicate (Mathlib
`TopCat.LocalPredicate`), so the flat sections form a sheaf of types; they are a `ℚ`-submodule
of all sections because transport is linear, and the sheaf condition for `ℚ`-modules follows
because the forgetful functor of `ModuleCat ℚ` preserves limits and reflects isomorphisms.

`stalkToFiber` evaluates a germ at its point. That it is a bijection under local path
connectedness and semilocal simple connectedness is the statement `stalkToFiber_bijective` of
`HodgeLean.Foundations.Library.SheafLocalSystem.ToSheaf`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)

/-- A section `s x ∈ L_x` over an open `U` is flat when every point of `U` has an open neighbourhood
`W ⊆ U` on which transport along every path inside `W` carries the value of `s` at the start to its
value at the end. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7
(locally constant sheaves; citation not checked against the text); Deligne, LNM 163 (1970), ch. I,
§1, Prop. 1.2 (local systems as representations of the fundamental groupoid; citation not checked
against the text). Paper silent (lem:gm treats local systems as locally constant sheaves); standard
source: Iversen, Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here:
Kashiwara–Schapira §2.7, the sheaf of sections of a locally constant sheaf, citation not checked
against the text). -/
def IsFlatSection (U : Opens B) (s : ∀ x : U, L.fiber x) : Prop :=
  ∀ x : U, ∃ (W : Opens B) (hWU : W ≤ U), (x : B) ∈ W ∧
    ∀ (y z : B) (hy : y ∈ W) (hz : z ∈ W) (γ : Path y z), (∀ t, γ t ∈ W) →
      L.transport (Path.Homotopic.Quotient.mk γ) (s ⟨y, hWU hy⟩) = s ⟨z, hWU hz⟩

/-- The zero section is flat. -/
example (U : Opens B) : L.IsFlatSection U 0 :=
  fun x ↦ ⟨U, le_rfl, x.2, fun _ _ _ _ _ _ ↦ map_zero _⟩

/-- Flat sections over `U` form a `ℚ`-submodule of all sections, since transport is linear. Source:
Kashiwara–Schapira, *Sheaves on Manifolds* (1990), §2.7 (citation not checked against the text);
Mathlib `LinearEquiv.map_add`, `LinearEquiv.map_smul`. -/
def flatSections (U : Opens B) : Submodule ℚ (∀ x : U, L.fiber x) where
  carrier := {s | L.IsFlatSection U s}
  zero_mem' := fun x ↦ ⟨U, le_rfl, x.2, fun _ _ _ _ _ _ ↦ map_zero _⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨W₁, hW₁, hx₁, h₁⟩ := hs x
    obtain ⟨W₂, hW₂, hx₂, h₂⟩ := ht x
    refine ⟨W₁ ⊓ W₂, inf_le_left.trans hW₁, ⟨hx₁, hx₂⟩, ?_⟩
    intro y z hy hz γ hγ
    simp only [Pi.add_apply, map_add]
    rw [h₁ y z hy.1 hz.1 γ (fun t ↦ (hγ t).1), h₂ y z hy.2 hz.2 γ (fun t ↦ (hγ t).2)]
  smul_mem' := by
    intro c s hs x
    obtain ⟨W, hW, hx, h⟩ := hs x
    refine ⟨W, hW, hx, ?_⟩
    intro y z hy hz γ hγ
    simp only [Pi.smul_apply, map_smul]
    rw [h y z hy hz γ hγ]

example (U : Opens B) : (0 : ∀ x : U, L.fiber x) ∈ L.flatSections U :=
  (L.flatSections U).zero_mem

/-- Flatness restricts to smaller opens. Source: Kashiwara–Schapira, *Sheaves on Manifolds* (1990),
§2.7 (citation not checked against the text). -/
theorem isFlatSection_restrict {U V : Opens B} (hVU : V ≤ U) {s : ∀ x : U, L.fiber x}
    (hs : L.IsFlatSection U s) :
    L.IsFlatSection V (fun x ↦ s ⟨x, hVU x.2⟩) := by
  intro x
  obtain ⟨W, hW, hx, h⟩ := hs ⟨x, hVU x.2⟩
  refine ⟨W ⊓ V, inf_le_right, ⟨hx, x.2⟩, ?_⟩
  intro y z hy hz γ hγ
  exact h y z hy.1 hz.1 γ (fun t ↦ (hγ t).1)

/-- Flatness as a local predicate on dependent functions `x ↦ L_x`.
Source: Mathlib `TopCat.LocalPredicate`; Kashiwara–Schapira, *Sheaves on Manifolds* (1990),
§2.7 (citation not checked against the text). -/
def flatLocalPredicate : TopCat.LocalPredicate (X := TopCat.of B) (fun x ↦ L.fiber x) where
  pred {U} s := L.IsFlatSection U s
  res {U V} i s hs := L.isFlatSection_restrict (leOfHom i) hs
  locality {U} s hloc := by
    intro x
    obtain ⟨V, hxV, i, hV⟩ := hloc x
    obtain ⟨W, hWV, hxW, h⟩ := hV ⟨x, hxV⟩
    exact ⟨W, hWV.trans (leOfHom i), hxW, fun y z hy hz γ hγ ↦ h y z hy hz γ hγ⟩

example : L.flatLocalPredicate.pred (U := ⊤) (0 : ∀ x : (⊤ : Opens B), L.fiber x) :=
  (L.flatSections ⊤).zero_mem

/-- The presheaf of `ℚ`-modules of flat sections, with restriction of functions. Source:
Kashiwara–Schapira, *Sheaves on Manifolds* (1990), §2.7 (citation not checked against the text). -/
def flatPresheaf : TopCat.Presheaf (ModuleCat.{0} ℚ) (TopCat.of B) where
  obj U := ModuleCat.of ℚ (L.flatSections U.unop)
  map {_ _} i := ModuleCat.ofHom
    { toFun := fun s ↦ ⟨fun x ↦ s.1 ⟨x, leOfHom i.unop x.2⟩,
        L.isFlatSection_restrict (leOfHom i.unop) s.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

example (U : Opens B) : L.flatPresheaf.obj (op U) = ModuleCat.of ℚ (L.flatSections U) := rfl

/-- The underlying presheaf of types of `flatPresheaf` is the subpresheaf of the local predicate
`flatLocalPredicate`.
Source: Mathlib `TopCat.subpresheafToTypes`. -/
def flatPresheafTypesIso :
    TopCat.subpresheafToTypes L.flatLocalPredicate.toPrelocalPredicate ≅
      L.flatPresheaf ⋙ forget (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents
    (fun U ↦ Equiv.toIso
      { toFun := fun s ↦ (⟨s.1, s.2⟩ : L.flatSections U.unop)
        invFun := fun s ↦ ⟨s.1, s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    (fun _ ↦ rfl)

/-- The sheaf of flat sections of a rational local system: sections over `U` are the flat sections
`x ↦ s x ∈ L_x` on `U`, a `ℚ`-module. Source: Kashiwara–Schapira, *Sheaves on Manifolds*,
Grundlehren 292 (1990), §2.7 (locally constant sheaves; citation not checked against the text);
Iversen, *Cohomology of Sheaves* (1986), ch. I, §8 (citation not checked against the text); Mathlib
`TopCat.Presheaf.isSheaf_iff_isSheaf_comp`, `TopCat.subpresheafToTypes.isSheaf`. Paper silent
(lem:gm treats local systems as locally constant sheaves); standard source: Iversen, Cohomology of
Sheaves, I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira §2.7,
citation not checked against the text). -/
def toSheaf : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B) :=
  ⟨L.flatPresheaf,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} ℚ)) L.flatPresheaf).mpr
      (TopCat.Presheaf.isSheaf_of_iso L.flatPresheafTypesIso
        (TopCat.subpresheafToTypes.isSheaf L.flatLocalPredicate))⟩

example : L.toSheaf.presheaf = L.flatPresheaf := rfl

/-- Evaluation at `x` of sections over neighbourhoods of `x`, as a cocone over the diagram whose
colimit is the stalk.
Source: Mathlib `TopCat.LocalPredicate.cocone` (the same cocone for sheaves of types). -/
def stalkCocone (x : B) :
    Limits.Cocone ((OpenNhds.inclusion (X := TopCat.of B) x).op ⋙ L.toSheaf.presheaf) where
  pt := ModuleCat.of ℚ (L.fiber x)
  ι :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun s ↦ s.1 ⟨x, U.unop.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }

example (x : B) : (L.stalkCocone x).pt = ModuleCat.of ℚ (L.fiber x) := rfl

/-- The map from the stalk of the sheaf of flat sections at `x` to the fibre `L_x`: evaluate a
germ at `x`.
Source: Mathlib `TopCat.stalkToFiber` (the same map for sheaves of types). -/
def stalkToFiber (x : B) :
    L.toSheaf.presheaf.stalk x ⟶ ModuleCat.of ℚ (L.fiber x) :=
  Limits.colimit.desc _ (L.stalkCocone x)

example (x : B) : L.toSheaf.presheaf.stalk x ⟶ ModuleCat.of ℚ (L.fiber x) := L.stalkToFiber x

end d1_LocalSystem

end HodgeLean.Foundations.Program
