/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: HodgeConjecture, https://github.com/Paul-Lez/HodgeConjecture
Commit: 2ead713179628a3c738197d5996f51c8a9c886ac
File: HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SmoothClosedLift.lean
  Copyright 2026 The Formal Conjectures Authors.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ComponentDimension

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_component_smoothLocus_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [IsNoetherian X.left] [Smooth X.hom] (x : X.left)
    {p : ℕ} (hx : Order.coheight x = p) :
    SmoothOfRelativeDimension (dim X.left - p)
      ((cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫ cycleComponentι X.left x ≫ X.hom) := by
  let s := cycleComponentι X.left x ≫ X.hom
  let A := s.smoothLocus
  have hd : Dense (A : Set (cycleComponent X.left x)) := s.dense_smoothLocus_of_perfectField
  obtain ⟨z₀, hz₀⟩ := hd.nonempty
  letI : Nonempty A := ⟨⟨z₀, hz₀⟩⟩
  haveI : IsIntegral A.toScheme := isIntegral_of_isOpenImmersion A.ι
  let g := A.ι ≫ s
  haveI : Smooth g := s.smooth_restrict_smoothLocus
  haveI : JacobsonSpace (cycleComponent X.left x) := LocallyOfFiniteType.jacobsonSpace s
  have hd' : Dense ((A : Set (cycleComponent X.left x)) ∩ closedPoints (cycleComponent X.left x)) :=
    dense_iff_closure_eq.mpr ((JacobsonSpace.closure_inter_closedPoints_eq_closure
      A.isOpen.isLocallyClosed).trans (dense_iff_closure_eq.mp hd))
  obtain ⟨z, hzA, hzClosed⟩ := hd'.nonempty
  obtain ⟨m, hm⟩ := Smooth.exists_smoothOfRelativeDimension g
  let zA : A.toScheme := ⟨z, hzA⟩
  have hzAClosed : IsClosed ({zA} : Set A) := by
    have he : A.ι ⁻¹' ({z} : Set (cycleComponent X.left x)) = {zA} := by
      ext a
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    exact he ▸ hzClosed.preimage A.ι.continuous
  have hmEq : m = dim X.left - p := by
    exact_mod_cast calc
      (m : ℕ∞) = Order.coheight zA :=
        (SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
          (f := g) (d := m) zA hzAClosed).symm
      _ = Order.coheight z := (coheight_eq_of_isOpenImmersion (x := zA) A.ι).symm
      _ = dim X.left - p := a3b5_component_closedPoint_coheight_eq_sub X x z hx hzClosed
  subst m
  exact hm

#print axioms a3b5_component_smoothLocus_dimension
end HodgeLean.Adapters
