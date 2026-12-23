module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Connected.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Basic.Complex.Basic

/-! # M1, M1b: connected components of a Noetherian space are open; a scheme finite over one of finite type over `ℂ`
is a Noetherian space

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 ("ℳ = Γ(ℓ)\ℋₙ is a smooth connected quasi-projective variety";
checked against source) and thm:transfer l.371 ("since ℳ is irreducible"; checked against source). ℳ is a chosen
connected component of the Weil-type moduli `MK`, not all of it.

- `isOpen_connectedComponent_of_noetherianSpace` (M1): in a Noetherian topological space every connected component
  is open. Consumer: M2's `componentOpens`, the open subscheme of `MK` on the component through the classifying point
  of `origin`.
- `noetherianSpace_of_isFinite` (M1b): if `M` is quasi-compact and locally of finite presentation over `Spec ℂ` and
  `φ : MK ⟶ M` is finite, then the underlying space of `MK` is Noetherian. Consumer: M2's instance binder
  `[TopologicalSpace.NoetherianSpace MK]`, with `φ` the finite forget map of W3 to FLT's theta-type moduli `M`.

Scope: general topology and Mathlib's Noetherian schemes only; nothing about FLT's moduli or the paper's ℳ is used.
FLT's theta-type moduli `M` is not the paper's ℳ.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- **M1: connected components of a Noetherian space are open.** A Noetherian space has finitely many irreducible
components; each is closed and connected, so it lies in one connected component, and the complement of the component
of `x` is the finite union of the irreducible components disjoint from it.
Source: Hartshorne, *Algebraic Geometry* (1977), Prop. I.1.5 (finitely many irreducible components) and Ex. I.1.7
(citation not checked against the text); Mathlib `TopologicalSpace.NoetherianSpace.finite_irreducibleComponents` and
`irreducibleComponent_subset_connectedComponent`. -/
theorem isOpen_connectedComponent_of_noetherianSpace {X : Type} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] (x : X) : IsOpen (connectedComponent x) := by
  have hcompl : (connectedComponent x)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents X | Disjoint Z (connectedComponent x)}, Z := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
        mem_irreducibleComponent⟩
      have hne : connectedComponent y ≠ connectedComponent x := fun h ↦ by
        apply hy
        rw [← h]
        exact mem_connectedComponent
      exact Set.disjoint_of_subset_left irreducibleComponent_subset_connectedComponent
        (connectedComponent_disjoint hne)
    · rintro ⟨Z, ⟨-, hZ⟩, hyZ⟩ hy
      exact Set.disjoint_left.mp hZ hyZ hy
  rw [← isClosed_compl_iff, hcompl]
  refine (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset
    (Set.sep_subset _ _)).isClosed_biUnion fun Z hZ ↦ ?_
  exact isClosed_of_mem_irreducibleComponents Z (Set.sep_subset _ _ hZ)

/-- **M1b: a scheme finite over a scheme of finite type over `ℂ` has a Noetherian underlying space.** `M` is
locally Noetherian (locally of finite type over the Noetherian `Spec ℂ`) and quasi-compact, so Noetherian; a finite
`φ` is of finite type and quasi-compact, so `MK` is a Noetherian scheme, and a Noetherian scheme has a Noetherian
underlying space. Source: Hartshorne, *Algebraic Geometry* (1977), Ex. II.3.13(g) and Prop. II.3.2 (citation not
checked against the text); Mathlib `AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian` and
`AlgebraicGeometry.IsNoetherian.noetherianSpace` (Stacks, Tag 01OZ). -/
theorem noetherianSpace_of_isFinite {MK M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    [QuasiCompact πM] [LocallyOfFinitePresentation πM] (φ : MK ⟶ M) [IsFinite φ] :
    TopologicalSpace.NoetherianSpace MK := by
  have : IsNoetherianRing (CommRingCat.of ℂ) := inferInstanceAs (IsNoetherianRing ℂ)
  have : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian πM
  have : CompactSpace M := QuasiCompact.compactSpace_of_compactSpace πM
  have : IsLocallyNoetherian MK := LocallyOfFiniteType.isLocallyNoetherian φ
  have : CompactSpace MK := QuasiCompact.compactSpace_of_compactSpace φ
  have : IsNoetherian MK :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  infer_instance

end HodgeLean.Foundations.Library.Families.WeilModuli

end
