/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_exists_isClosedImmersion_proj_forall_bijective_pullback_points.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_exists_isClosedImmersion_proj_forall_bijective_pullback_points

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion"
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.exists_isClosedImmersion_proj_forall_bijective_pullback_points
    (Hilb : Scheme.{0}) (p : Hilb ⟶ Spec (CommRingCat.of ℤ)) (N' : ℕ)
    (ιH : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℤ))
    (hιH : IsClosedImmersion ιH) (hιHp : ιH ≫ ProjSpace.π ℤ N' = p)
    (B : Type) [CommRing B] (N k : ℕ) :
    ∃ (W₀ : Scheme.{0}) (πW : W₀ ⟶ Spec (CommRingCat.of B)) (M : ℕ)
      (jW : W₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B))
      (_ : IsClosedImmersion jW) (_ : jW ≫ ProjSpace.π B M = πW)
      (prH : W₀ ⟶ Hilb)
      (prY : Fin k → (W₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B)))
      (hprY : ∀ i, prY i ≫ ProjSpace.π B N = πW),
      ∀ (R : Type) [CommRing R] [Algebra B R],
        Function.Bijective
          (fun s : {s : Spec (CommRingCat.of R) ⟶ W₀ // s ≫ πW = Spec.map (CommRingCat.ofHom (algebraMap B R))} =>
            (⟨(s.1 ≫ prH, fun i => s.1 ≫ prY i), fun i => by
                rw [Category.assoc, hprY i, s.2]⟩ :
              {y : (Spec (CommRingCat.of R) ⟶ Hilb) ×
                  (Fin k → (Spec (CommRingCat.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))) //
                ∀ i, y.2 i ≫ ProjSpace.π B N = Spec.map (CommRingCat.ofHom (algebraMap B R))})) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_isClosedImmersion_proj_forall_bijective_pullback_points.solution
