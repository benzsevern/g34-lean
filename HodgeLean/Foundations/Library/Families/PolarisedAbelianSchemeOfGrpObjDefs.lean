/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: GeneralizedJacobianVarieties, https://github.com/n-yamaguchi-0729/GeneralizedJacobianVarieties
Commit: 98c61fdaefe49cdc87d8b3fb86fb9329a43b4999
File: Nyll/AlgebraicCurves/Geometry/Picard/Theta/PolarisedAbelianScheme.lean
  Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Licence: Apache License, Version 2.0 (see the file LICENSE).

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Definitions/Def_AlgebraicGeometry_PolarisedAbelianScheme.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_RelativeGroupLawGrpObj.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_JacJ1Iface.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame

/-! # A2-W, U3a: FLT polarised abelian schemes from a commutative group object over a field (definitions)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (the moduli `ℳ` of the polarized fibres) and lem:locus
l.354-360.

FLT's `PolarisedAbelianScheme g d n K` asks for a commutative relative group law, the abelian-scheme bundle, the
fibre dimension, a level-`n` basis `P` and a very ample invertible `pol` with `h⁰ = d` on geometric fibres. Over a
field `K`, for `f : A ⟶ Spec K` with a commutative group object on `Over.mk f`, `A` irreducible and `f` smooth and
proper, this module supplies the first three from the group object (bodies) and assembles the structure from the
rest (`polarisedAbelianSchemeOfGrpObj`):
- `IsLevelBasis L g n P`: the three level-basis fields of `PolarisedAbelianScheme`, as one predicate;
- `abelianSchemePropertyBundle_of_field` (body): the bundle, from `relativeGroupLawOfGrpObj`;
- `topologicalKrullDim_preimage_eq` (body): the fibre-dimension field from `topologicalKrullDim A = g`;
- `topologicalKrullDim_eq_of_dim` (body): `TopologicalSpace.dim A = g ≠ 0` gives `topologicalKrullDim A = g`;
- `exists_levelBasis_complex_target` (target U3a-L, body in `PolarisedAbelianSchemeOfGrpObjLevel`): a level-`n`
  basis, `0 < n`, on a complex abelian variety;
- `IsAmpleBySections L f`: some positive tensor power of `L` embeds by its sections;
- three target statements on the cube `L³` of a principal polarization `L` (ample, `h⁰(L) = 1`) of a complex abelian
  variety: it embeds by its sections (`closedImmersionBySections_tensorPow_three_target`, U3a-V, Lefschetz), it has
  `h⁰ = 3^g` on geometric fibres (`geomFibreH0Finrank_tensorPow_three_target`, U3a-R, Riemann–Roch), and with every
  level basis the FLT structure is of theta type `(3, …, 3)` (`thetaTypeLocally_tensorPow_three_target`, U3a-Θ).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj

/-- **A level-`n` basis** of a relative group law over `S`: the fields `P_torsion`, `P_indep` and `P_span` of FLT's
`PolarisedAbelianScheme`, for `2g` sections `P` of `f`. On every geometric fibre the base changes of the `P i`
are `n`-torsion, `ℤ/n`-independent and span the `n`-torsion.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `Def_AlgebraicGeometry_PolarisedAbelianScheme.lean`,
fields `P_torsion`, `P_indep`, `P_span` of `PolarisedAbelianScheme` (text copied, checked against source). -/
structure IsLevelBasis {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (g n : ℕ)
    (P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) : Prop where
  /-- Each section is `n`-torsion. -/
  torsion : ∀ i, L.nsmul (𝟙 (Spec (CommRingCat.of S))) n (P i) = L.one (𝟙 (Spec (CommRingCat.of S)))
  /-- On geometric fibres the sections are `ℤ/n`-independent. -/
  indep : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k) (c c' : Fin (2 * g) → Fin n),
    L.finComb (Spec.map (CommRingCat.ofHom sk))
        (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i))
        (fun i => (c i : ℕ)) =
      L.finComb (Spec.map (CommRingCat.ofHom sk))
        (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i))
        (fun i => (c' i : ℕ)) →
      c = c'
  /-- On geometric fibres the sections span the `n`-torsion. -/
  span : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k)
    (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) f),
    L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
      ∃ c : Fin (2 * g) → Fin n,
        L.finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i))
          (fun i => (c i : ℕ)) = Q

/-- Over a field every fibre of `f : A ⟶ Spec K` is all of `A`.
Source: Mathlib `AlgebraicGeometry.Spec` of a field is `Unique` (`Mathlib/AlgebraicGeometry/Scheme.lean`, checked
against source). -/
theorem preimage_singleton_eq_univ {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) (s : Spec (CommRingCat.of K)) : f.base ⁻¹' {s} = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ (Subsingleton.elim (f.base x) s : f.base x = s)

/-- **The abelian-scheme bundle of a group object over a field (body).** For `f : A ⟶ Spec K` smooth and proper with
`A` irreducible and a group object on `Over.mk f`, FLT's `AbelianSchemePropertyBundle K f` holds: the fibre is `A`,
which is connected, and the group law is `relativeGroupLawOfGrpObj`.
Source: FLT port at 6e837e75, `Def_JacJ1Iface.lean` (`AbelianSchemePropertyBundle`) and
`Def_AlgebraicGeometry_RelativeGroupLawGrpObj.lean` (`relativeGroupLawOfGrpObj`), checked against source; Mathlib
`IsIrreducible.isConnected`. -/
theorem abelianSchemePropertyBundle_of_field {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) [GrpObj (Over.mk f)] [IrreducibleSpace A] [Smooth f] [IsProper f] :
    AbelianSchemePropertyBundle K f where
  smooth := inferInstance
  proper := inferInstance
  connectedFibres s := by
    rw [preimage_singleton_eq_univ f s]
    exact (IrreducibleSpace.isIrreducible_univ A).isConnected
  hasGroupLaw := ⟨relativeGroupLawOfGrpObj K f⟩

/-- **The fibre-dimension field over a field (body).** If `A` has topological Krull dimension `g`, so does every
fibre of `f : A ⟶ Spec K`.
Source: Mathlib `IsHomeomorph.topologicalKrullDim_eq` (`Mathlib/Topology/KrullDimension.lean`, checked against
source); FLT port at 6e837e75, field `dim_fibre` of `PolarisedAbelianScheme`. -/
theorem topologicalKrullDim_preimage_eq {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) {g : ℕ} (hdim : topologicalKrullDim A = g)
    (s : Spec (CommRingCat.of K)) : topologicalKrullDim ↥(f.base ⁻¹' {s}) = g := by
  rw [preimage_singleton_eq_univ f s, ← hdim]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ A).isHomeomorph

/-- **`dim` and the topological Krull dimension (body).** For an irreducible space, `TopologicalSpace.dim X = g`
with `g ≠ 0` gives `topologicalKrullDim X = g` (`dim` truncates `⊥` and `⊤` to `0`).
Source: definition of `TopologicalSpace.dim` (`HodgeConjecture/Definitions/Topology/Dimension/Basic.lean`, checked
against source); Mathlib `ENat.toNat_eq_iff`. -/
theorem topologicalKrullDim_eq_of_dim {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {g : ℕ}
    (hg : g ≠ 0) (h : TopologicalSpace.dim X = g) : topologicalKrullDim X = g := by
  have h' : ((topologicalKrullDim X).unbotD 0).toNat = g := h
  cases hX : topologicalKrullDim X with
  | bot =>
    rw [hX] at h'
    simp only [WithBot.unbotD_bot, ENat.toNat_zero] at h'
    exact absurd h'.symm hg
  | coe e =>
    rw [hX, WithBot.unbotD_coe] at h'
    rw [(ENat.toNat_eq_iff hg).mp h']
    rfl

/-- **The FLT polarised abelian scheme of a commutative group object over a field.** For `f : A ⟶ Spec K` smooth
and proper with `A` irreducible of topological Krull dimension `g` and a commutative group object on `Over.mk f`,
the structure with group law `relativeGroupLawOfGrpObj K f`, a level-`n` basis `P` and a very ample invertible
`pol` with `h⁰ = d` on geometric fibres.
Source: FLT port at 6e837e75, `Def_AlgebraicGeometry_PolarisedAbelianScheme.lean` (`PolarisedAbelianScheme`) and
`relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj`, checked against source. -/
def polarisedAbelianSchemeOfGrpObj {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)]
    [IrreducibleSpace A] [Smooth f] [IsProper f] {g : ℕ} (hdim : topologicalKrullDim A = g) (d n : ℕ)
    (P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (hP : IsLevelBasis (relativeGroupLawOfGrpObj K f) g n P) (pol : A.Modules)
    (hinv : Scheme.Modules.IsInvertible pol) (hva : Scheme.Modules.ClosedImmersionBySections pol f)
    (hfin : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : K →+* k),
      Scheme.Modules.geomFibreH0Finrank f pol k sk = d) :
    PolarisedAbelianScheme g d n K where
  A := A
  f := f
  L := relativeGroupLawOfGrpObj K f
  comm := fun t x y ↦ relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj inferInstance t x y
  bundle := abelianSchemePropertyBundle_of_field f
  dim_fibre := topologicalKrullDim_preimage_eq f hdim
  P := P
  P_torsion := hP.torsion
  P_indep := hP.indep
  P_span := hP.span
  pol := pol
  pol_isInvertible := hinv
  pol_veryAmple := hva
  pol_finrank := hfin

/-- **U3a-L target (generic).** On a complex abelian variety (`f : A ⟶ Spec ℂ` smooth and proper, `A` integral of
topological Krull dimension `g`, a commutative group object on `Over.mk f`), every level `n > 0` has a level basis:
`2g` complex points that are `n`-torsion and form a `ℤ/n`-basis of the `n`-torsion on every geometric fibre
`Spec k → Spec ℂ`. Body: `PolarisedAbelianSchemeOfGrpObjLevel.exists_isLevelBasis_complex`.
Source: Mumford, *Abelian Varieties*, 2nd ed. (1974), §1 (`X(ℂ) = ℂ^g/Λ`, so `X[n](ℂ) ≅ (ℤ/n)^{2g}`) and §6,
Application 2 (`X[n]` is finite étale of order `n^{2g}` in characteristic `0`, so its points over an algebraically
closed `k ⊇ ℂ` are the complex ones), citation not checked against the text. -/
def exists_levelBasis_complex_target : Prop :=
  ∀ {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of ℂ)) [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)]
    [IsIntegral A] [Smooth f] [IsProper f] {g : ℕ}, topologicalKrullDim A = g → ∀ n : ℕ, 0 < n →
    ∃ P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f,
      IsLevelBasis (relativeGroupLawOfGrpObj ℂ f) g n P

/-- **Ample by sections.** Some positive tensor power of `L` embeds `A` over `Spec K` by its global sections (FLT's
`ClosedImmersionBySections`). For `A` proper over a field this is ampleness of `L`. Source: Hartshorne, *Algebraic
Geometry* (1977), II, Thm. 7.6 (`L` ample iff some power is very ample; citation not checked against the text); NYLL
port at 21896ca9, `Scheme.Modules.tensorPow` and `ClosedImmersionBySections` (checked against source). -/
def IsAmpleBySections {K : Type u} [CommRing K] {A : Scheme.{u}} (L : A.Modules)
    (f : A ⟶ Spec (CommRingCat.of K)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ Scheme.Modules.ClosedImmersionBySections (L.tensorPow k) f

/-- **U3a-V target (Lefschetz).** On a complex abelian variety the cube of an ample invertible sheaf embeds by its
sections. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 4.5.1 (Lefschetz; citation not
checked against the text); Mumford, *Abelian Varieties*, 2nd ed. (1974), §17, Thm. on `L³` (citation not checked
against the text). -/
def closedImmersionBySections_tensorPow_three_target : Prop :=
  ∀ {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of ℂ)) [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)]
    [IsIntegral A] [Smooth f] [IsProper f] (L : A.Modules), Scheme.Modules.IsInvertible L →
    IsAmpleBySections L f → Scheme.Modules.ClosedImmersionBySections (L.tensorPow 3) f

/-- **U3a-R target (Riemann–Roch).** On a complex abelian variety of dimension `g`, the cube of a principal
polarization (an ample invertible `L` with `h⁰(L) = 1` on geometric fibres) has `h⁰ = 3^g` on every geometric
fibre. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 3.6.1 and Cor. 3.6.2
(Riemann–Roch, `h⁰(L) = ∏ dᵢ` for ample `L`; citation not checked against the text); Mumford, *Abelian
Varieties*, 2nd ed. (1974), §16 (`χ(Lⁿ) = nᵍ χ(L)`, vanishing of `Hⁱ(L)`, `i > 0`, for ample `L`; citation not
checked against the text). -/
def geomFibreH0Finrank_tensorPow_three_target : Prop :=
  ∀ {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of ℂ)) [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)]
    [IsIntegral A] [Smooth f] [IsProper f] {g : ℕ}, topologicalKrullDim A = g → ∀ L : A.Modules,
    Scheme.Modules.IsInvertible L → IsAmpleBySections L f →
    (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k), Scheme.Modules.geomFibreH0Finrank f L k sk = 1) →
    ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k),
      Scheme.Modules.geomFibreH0Finrank f (L.tensorPow 3) k sk = 3 ^ g

/-- **U3a-Θ target (theta type of the cube).** On a complex abelian variety of dimension `g`, with `3^g = N + 1`,
for the cube of a principal polarization `L` and every level-`n` basis `P`, the FLT structure
`polarisedAbelianSchemeOfGrpObj` with `pol = L³` is of theta type `(3, …, 3)`: `K(L³)` is the `3`-torsion, its theta
group is the Heisenberg group of type `(3, …, 3)`, and over every `ℂ`-algebra with a root of unity `ζ` as in FLT's
definition it has theta-adapted frames étale-locally. Source: Mumford, "On the equations defining abelian varieties
I", Invent. Math. 1 (1966), §1-§2 (theta groups and their Schrödinger representation; citation not checked against
the text); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §6.4 and §6.7 (citation not checked
against the text); FLT port at 6e837e75, `PolarisedAbelianScheme.ThetaTypeLocally` (checked against source). -/
def thetaTypeLocally_tensorPow_three_target : Prop :=
  ∀ {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of ℂ)) [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)]
    [IsIntegral A] [Smooth f] [IsProper f] {g N : ℕ} (hdim : topologicalKrullDim A = g), 3 ^ g = N + 1 →
    ∀ L : A.Modules, Scheme.Modules.IsInvertible L → IsAmpleBySections L f →
    (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k), Scheme.Modules.geomFibreH0Finrank f L k sk = 1) →
    ∀ (hinv : Scheme.Modules.IsInvertible (L.tensorPow 3))
      (hva : Scheme.Modules.ClosedImmersionBySections (L.tensorPow 3) f)
      (hfin : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k),
        Scheme.Modules.geomFibreH0Finrank f (L.tensorPow 3) k sk = N + 1)
      (n : ℕ) (P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
      (hP : IsLevelBasis (relativeGroupLawOfGrpObj ℂ f) g n P),
      PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin g ↦ 3) ℂ
        (polarisedAbelianSchemeOfGrpObj f hdim (N + 1) n P hP (L.tensorPow 3) hinv hva hfin)

end HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj

#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj.abelianSchemePropertyBundle_of_field
#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj.topologicalKrullDim_preimage_eq
#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj.topologicalKrullDim_eq_of_dim
#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj.polarisedAbelianSchemeOfGrpObj
