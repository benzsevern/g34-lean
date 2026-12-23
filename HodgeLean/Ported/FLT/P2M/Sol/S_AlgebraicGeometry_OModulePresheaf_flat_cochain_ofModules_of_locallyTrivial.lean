/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_OModulePresheaf_flat_cochain_ofModules_of_locallyTrivial.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_TwoAffineOpenCover_flat_sections_of_flat
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_projective_sections_of_locallyTrivial
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_OModulePresheaf_flat_cochain_ofModules_of_locallyTrivial

universe u

set_option autoImplicit false
section cechflat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace CechFlatSol

theorem isAffineOpen_inter {V : Scheme.{u}} [V.IsSeparated] (K : V.OrderedAffineCover) :
    ∀ (n : ℕ) (s : K.Idx n), IsAffineOpen (K.inter s) := by
  intro n
  induction n with
  | zero =>
    intro s
    have : K.inter s = K.U (s.1 0) := by
      apply le_antisymm (K.inter_le s 0)
      exact le_iInf fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]
    rw [this]
    exact K.isAffineOpen _
  | succ n ih =>
    intro s
    have : K.inter s = K.U (s.1 0) ⊓ K.inter (K.face s 0) := by
      apply le_antisymm
      · exact le_inf (K.inter_le s 0) (K.inter_le_inter_face s 0)
      · refine le_iInf fun j => ?_
        refine Fin.cases ?_ (fun k => ?_) j
        · exact inf_le_left
        · exact inf_le_right.trans (by
            have := K.inter_le (K.face s 0) k
            rw [K.face_val] at this
            simpa [Fin.succAbove_zero] using this)
    rw [this]
    exact (K.isAffineOpen _).inf (ih _)

end CechFlatSol

public theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [Flat π] [IsSeparated π] (M : V.Modules)
    (htriv : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (K : V.OrderedAffineCover) (i : ℕ) :
    Module.Flat R ((OModulePresheaf.ofModules π M).cochain K i) := by
  classical
  haveI : V.IsSeparated := by
    constructor
    rw [show terminal.from V = π ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  haveI : ∀ s : K.Idx i, Module.Flat R ((OModulePresheaf.ofModules π M).obj (K.inter s)) := fun s => by
    have haff : IsAffineOpen (K.inter s) := CechFlatSol.isAffineOpen_inter K i s
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π (K.inter s)
    haveI : Module.Flat R Γ(V, K.inter s) := Scheme.TwoAffineOpenCover.flat_sections_of_flat π _ haff
    haveI : Module.Projective Γ(V, K.inter s) ((OModulePresheaf.ofModules π M).obj (K.inter s)) :=
      Scheme.Modules.projective_sections_of_locallyTrivial M htriv ⟨K.inter s, haff⟩
    haveI : Module.Flat Γ(V, K.inter s) ((OModulePresheaf.ofModules π M).obj (K.inter s)) :=
      Module.Flat.of_projective
    exact Module.Flat.trans R Γ(V, K.inter s) ((OModulePresheaf.ofModules π M).obj (K.inter s))
  exact Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype R (K.Idx i) fun s => (OModulePresheaf.ofModules π M).obj (K.inter s)).symm

end cechflat
