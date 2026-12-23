/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupportDefs
public import Mathlib.RingTheory.Ideal.Cotangent
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace

/-! # Residue-field linearity of natural matrix coordinates -/

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentMatrix

open AlgebraicGeometry CategoryTheory IsLocalRing

local notation "CSpec" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 400000 in
private def linearizeMatrixCoordinates {D : Type} [AddCommGroup D] [Module ℂ D] {s : ℕ}
    (e : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V],
      (D →ₗ[ℂ] V) ≃ Matrix (Fin s) (Fin s) V)
    (he : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W] (φ : V →ₗ[ℂ] W) (u : D →ₗ[ℂ] V),
      e W (φ.comp u) = (e V u).map φ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] :
    (D →ₗ[ℂ] V) ≃ₗ[ℂ] Matrix (Fin s) (Fin s) V where
  toEquiv := e V
  map_add' u v := by
    let fst := LinearMap.fst ℂ V V
    let snd := LinearMap.snd ℂ V V
    have hfst := he (V × V) V fst (u.prod v)
    have hsnd := he (V × V) V snd (u.prod v)
    change e V u = (e (V × V) (u.prod v)).map fst at hfst
    change e V v = (e (V × V) (u.prod v)).map snd at hsnd
    have hadd := he (V × V) V (fst + snd) (u.prod v)
    change e V (u + v) = (e (V × V) (u.prod v)).map (fst + snd) at hadd
    calc
      e V (u + v) = (e (V × V) (u.prod v)).map (fst + snd) := hadd
      _ = (e (V × V) (u.prod v)).map fst + (e (V × V) (u.prod v)).map snd := rfl
      _ = e V u + e V v := congrArg₂ (· + ·) hfst.symm hsnd.symm
  map_smul' c u := by
    have hsmul := he V V (c • LinearMap.id) u
    exact hsmul

private noncomputable abbrev baseStalkAlgebra {X : Scheme.{0}}
    (f : X ⟶ CSpec) (pt : CSpec ⟶ X) :
    Algebra ℂ (X.presheaf.stalk (pt (closedPoint ℂ))) :=
  ((X.presheaf.germ ⊤ (pt (closedPoint ℂ)) trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra

set_option maxHeartbeats 400000 in
private theorem baseStalkAlgebra_section {X : Scheme.{0}}
    (f : X ⟶ CSpec) (pt : CSpec ⟶ X) (hpt : pt ≫ f = 𝟙 _) (c : ℂ) :
    letI := baseStalkAlgebra f pt
    (Scheme.stalkClosedPointTo pt).hom (algebraMap ℂ _ c) = c := by
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ (pt (closedPoint ℂ)) trivial ≫ Scheme.stalkClosedPointTo pt).hom c = c
  have hgerm : X.presheaf.germ ⊤ (pt (closedPoint ℂ)) trivial ≫ Scheme.stalkClosedPointTo pt =
      pt.appTop ≫ (CSpec).presheaf.germ ⊤ (closedPoint ℂ) trivial ≫
        (stalkClosedPointIso (CommRingCat.of ℂ)).hom := by
    exact Scheme.Hom.germ_stalkMap_assoc pt ⊤ (closedPoint ℂ) trivial
      (stalkClosedPointIso (CommRingCat.of ℂ)).hom
  have hcomp : f.appTop ≫ pt.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hpt, Scheme.Hom.id_appTop]
  have hsection : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ (pt (closedPoint ℂ)) trivial ≫ Scheme.stalkClosedPointTo pt = 𝟙 _ := by
    rw [hgerm, ← Category.assoc f.appTop, hcomp, Category.id_comp, germ_stalkClosedPointIso_hom,
      Iso.inv_hom_id]
  exact congrArg (fun m : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ ↦ m.hom c) hsection

set_option maxHeartbeats 400000 in
private theorem surjective_residueAlgebraMap {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (p : R →+* ℂ) [IsLocalHom p] (hp : ∀ c, p (algebraMap ℂ R c) = c) :
    Function.Surjective (algebraMap ℂ (ResidueField R)) := by
  let q := ResidueField.lift p
  intro z
  refine ⟨q z, q.injective ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ R (ResidueField R), ResidueField.algebraMap_eq]
  exact (ResidueField.lift_residue_apply p _).trans (hp (q z))

set_option maxHeartbeats 400000 in
/-- Natural matrix coordinates identify the cotangent dual at a complex section.
Source: the FLT port, anthropics/fermats-last-theorem (2026), commit 6e837e75,
theorem `AlgebraicGeometry.Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`. -/
public theorem cotangentDualMatrixEquiv {X : Scheme.{0}}
    (f : X ⟶ CSpec) (pt : CSpec ⟶ X) (hpt : pt ≫ f = 𝟙 _)
    (s : ℕ) (h : G34PaperModuliTangentSupport.NaturalMatrixCoordinates f pt s) :
    let R := X.presheaf.stalk (pt (closedPoint ℂ))
    let k := ResidueField R
    Nonempty ((CotangentSpace R →ₗ[k] k) ≃ₗ[k] Matrix (Fin s) (Fin s) k) := by
  let R := X.presheaf.stalk (pt (closedPoint ℂ))
  let k := ResidueField R
  let D := CotangentSpace R
  letI : Algebra ℂ R := baseStalkAlgebra f pt
  have hsurj : Function.Surjective (algebraMap ℂ k) :=
    surjective_residueAlgebraMap (Scheme.stalkClosedPointTo pt).hom (baseStalkAlgebra_section f pt hpt)
  letI : IsScalarTower ℂ k D := IsScalarTower.of_algebraMap_smul fun c m => by
    rw [IsScalarTower.algebraMap_apply ℂ R k, algebraMap_smul, algebraMap_smul]
  letI : Module.Finite ℂ k := Module.Finite.of_surjective (Algebra.linearMap ℂ k) hsurj
  letI : Module ℂᵐᵒᵖ k :=
    Module.compHom k ((RingHom.id ℂ).fromOpposite fun a b => mul_comm a b)
  letI : IsCentralScalar ℂ k := ⟨fun _ _ => rfl⟩
  obtain ⟨γ, hγ⟩ := Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace f pt hpt
  obtain ⟨η, hη⟩ := h
  let e (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] :
      (D →ₗ[ℂ] V) ≃ Matrix (Fin s) (Fin s) V := (γ V).symm.trans (η V)
  have he (V W : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W] (φ : V →ₗ[ℂ] W) (u : D →ₗ[ℂ] V) :
      e W (φ.comp u) = (e V u).map φ := by
    have hmap : γ W (((γ V).symm u).map φ) = φ.comp u := by
      rw [hγ, Equiv.apply_symm_apply]
    change η W ((γ W).symm (φ.comp u)) = (η V ((γ V).symm u)).map φ
    rw [← hmap, Equiv.symm_apply_apply]
    exact hη V W φ ((γ V).symm u)
  let dualEquiv := (LinearMap.extendScalarsOfSurjectiveEquiv (M := D) (N := k) hsurj).symm
  exact ⟨(dualEquiv.trans (linearizeMatrixCoordinates e he k)).extendScalarsOfSurjective hsurj⟩

#print axioms cotangentDualMatrixEquiv

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentMatrix
