/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_IsLocalRing_exists_module_residueField_linearMap_range_eq_ker_ringHom_of_mul_maximalIdeal_eq_bot.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_IsLocalRing_exists_module_residueField_linearMap_range_eq_ker_ringHom_of_mul_maximalIdeal_eq_bot

set_option autoImplicit false

open IsLocalRing

universe u

namespace E160VP
end E160VP

public theorem solution
    {B B₁ : Type u} [CommRing B] [IsLocalRing B] [IsArtinianRing B] [CommRing B₁] (π : B →+* B₁)
    (hsmall : RingHom.ker π * maximalIdeal B = ⊥) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ResidueField B) V) (_ : Module.Finite (ResidueField B) V)
      (_ : Module B V) (_ : IsScalarTower B (ResidueField B) V)
      (_ : Module (ResidueField B)ᵐᵒᵖ V) (_ : IsCentralScalar (ResidueField B) V) (ι : V →ₗ[B] B),
      Function.Injective ι ∧ LinearMap.range ι = Submodule.restrictScalars B (RingHom.ker π) := by
  classical

  let K : Submodule B B := RingHom.ker π
  have hV : Module.IsTorsionBySet B (↥K) (maximalIdeal B : Set B) := by
    rintro x ⟨m, hm⟩
    apply Subtype.ext
    change m • (x : B) = 0
    have : (x : B) * m ∈ RingHom.ker π * maximalIdeal B := Ideal.mul_mem_mul x.2 hm
    rw [hsmall, Ideal.mem_bot] at this
    rw [smul_eq_mul, mul_comm]; exact this
  have hV' : Module.IsTorsionBySet B (↥K) (↑(maximalIdeal B)) := hV
  letI instK : Module (ResidueField B) ↥K := hV'.module
  haveI instT : IsScalarTower B (ResidueField B) ↥K := hV'.isScalarTower
  haveI : Module.Finite B ↥K := Module.Finite.of_fg (IsNoetherian.noetherian K)
  haveI instF : Module.Finite (ResidueField B) ↥K :=
    Module.Finite.of_restrictScalars_finite B (ResidueField B) ↥K
  letI instM : Module (ResidueField B)ᵐᵒᵖ ↥K :=
    Module.compHom ↥K ((RingEquiv.toOpposite (ResidueField B)).symm : (ResidueField B)ᵐᵒᵖ →+* ResidueField B)
  haveI instC : IsCentralScalar (ResidueField B) ↥K := ⟨fun r x => rfl⟩
  refine ⟨↥K, inferInstance, instK, instF, inferInstance, instT, instM, instC, K.subtype,
    Subtype.val_injective, ?_⟩
  rw [Submodule.range_subtype, Submodule.restrictScalars_self]
