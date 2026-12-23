/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Tangent points with values in a vector space, and derivation points

Two definitions for the bijectivity steps of the affine trivialization of
Kähler differentials.

`tangentPointOf X G V` sends a `k`-linear map `ψ` from the cotangent space at
the identity to `V` to its tangent point with values in `Spec (k ⊕ V)`, through
the coordinate choice of the FLT port; for `V = k` it is `tangentPoint X G`.

`derivationAlgHom D` is the `k`-algebra map `a ↦ (a, D a)` from `A` to the
trivial square-zero extension `A ⊕ N` defined by a `k`-derivation `D : A → N`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie tangentPoint identityStalkAlgebra)

universe u

section TangentPoint

variable {k : Type u} [Field k]

/-- The tangent point at the identity with values in `Spec (k ⊕ V)` of a
`k`-linear map from the cotangent space at the identity to `V`: the inverse of
the coordinate equivalence chosen from the FLT theorem, as in `tangentPoint`
(which is the case `V = k`).
Source: anthropics/fermats-last-theorem (2026), commit 6e837e75, theorem
`AlgebraicGeometry.Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`
(ported at `HodgeLean/Ported/FLT/Theorems/`, checked against source). -/
def tangentPointOf (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V] :
    letI := identityStalkAlgebra X G
    (IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] V) ≃
      TangentPoints X.hom ((G.one (𝟙 (Spec (CommRingCat.of k)))).val) V :=
  letI := identityStalkAlgebra X G
  (Classical.choose (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom
    ((G.one (𝟙 (Spec (CommRingCat.of k)))).val) (G.one (𝟙 (Spec (CommRingCat.of k)))).2) V).symm

/-- `tangentPointOf` is natural in the coefficient space: mapping the tangent
point of `ψ` along `φ : V → V'` gives the tangent point of `φ ∘ ψ`. -/
theorem tangentPointOf_map (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
    (V' : Type u) [AddCommGroup V'] [Module k V'] [Module kᵐᵒᵖ V'] [IsCentralScalar k V']
    (φ : V →ₗ[k] V') :
    letI := identityStalkAlgebra X G
    ∀ ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] V,
      (tangentPointOf X G V ψ).map φ = tangentPointOf X G V' (φ ∘ₗ ψ) := by
  let _ := identityStalkAlgebra X G
  intro ψ
  have hspec := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom
      ((G.one (𝟙 (Spec (CommRingCat.of k)))).val) (G.one (𝟙 (Spec (CommRingCat.of k)))).2)
  set γ := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom
      ((G.one (𝟙 (Spec (CommRingCat.of k)))).val) (G.one (𝟙 (Spec (CommRingCat.of k)))).2)
  apply (γ V').injective
  change γ V' (((γ V).symm ψ).map φ) = γ V' ((γ V').symm (φ ∘ₗ ψ))
  rw [hspec, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- For `V = k`, `tangentPointOf` is `tangentPoint`. -/
theorem tangentPointOf_self (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom) :
    tangentPointOf X G k = tangentPoint X G :=
  rfl

end TangentPoint

section DerivationPoint

variable {k A N : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup N]
  [Module k N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [SMulCommClass A Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]

/-- The `k`-algebra map `a ↦ (a, D a)` into the trivial square-zero extension
`A ⊕ N` defined by a `k`-derivation `D : A → N`.
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Lemma 4.5
(liftings to a square-zero extension differ by derivations; checked against
source). -/
def derivationAlgHom (D : Derivation k A N) : A →ₐ[k] TrivSqZeroExt A N where
  toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

/-- The base component of `derivationAlgHom D a` is `a`.
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Lemma 4.5
(the lifting `a ↦ a + ε D a` reduces to the identity; checked against source). -/
theorem fst_derivationAlgHom (D : Derivation k A N) (a : A) :
    (derivationAlgHom D a).fst = a := by
  simp [derivationAlgHom]

/-- The square-zero component of `derivationAlgHom D a` is `D a`.
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Lemma 4.5
(the lifting `a ↦ a + ε D a` has first-order part `D`; checked against source). -/
theorem snd_derivationAlgHom (D : Derivation k A N) (a : A) :
    (derivationAlgHom D a).snd = D a := by
  simp [derivationAlgHom]

end DerivationPoint

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials
