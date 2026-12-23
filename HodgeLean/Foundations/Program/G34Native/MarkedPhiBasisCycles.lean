module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiBasisCyclesProofs

import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportDefs

/-! Implication from the printed interval cocycle calculation to the two basis-block
displacements at the first tuple return. The comparison with a based action on
the marked family remains a separate input. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.Foundations.Program
open scoped Matrix BigOperators

namespace HodgeLean.Foundations.Program.G34Native

local notation "Index" => (Fin 4 ⊕ Fin 4)

open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)

/-- The returning interval increment is zero on the left and is the printed slide on the right.
Source: G34 v1.5, Lemmas 7.2 and 8.2 and Appendix A, the basis and logarithm tables. -/
theorem printed_interval_cycle_displacement
    (j : Fin 17) (i : Index) :
    ∃ h : printedIntervalCycleParameterIncrement j i ∈ pc_Z printedParabolicTuple,
      (Submodule.Quotient.mk ⟨printedIntervalCycleParameterIncrement j i, h⟩ :
        pc_Vpar printedParabolicTuple) =
        Sum.elim (fun _ ↦ 0)
          (fun t ↦ ∑ k : Fin 4, g34b_X j k t • printedParabolicBasis (Sum.inl k)) i :=
  printed_interval_cycle_displacement_aux j i


private theorem intervalClassOfLocalResidual
    (a : Fin 20 → Fin 6 → ParabolicK) (b : pc_Z printedParabolicTuple)
    (h : a - b.val ∈ pc_localPart printedParabolicTuple) :
    ∃ ha : a ∈ pc_Z printedParabolicTuple,
      (Submodule.Quotient.mk ⟨a, ha⟩ : pc_Vpar printedParabolicTuple) =
        Submodule.Quotient.mk b := by
  have htrivial : a - b.val ∈ pc_trivialPart printedParabolicTuple :=
    (show pc_localPart printedParabolicTuple ≤ pc_trivialPart printedParabolicTuple from
      le_sup_right) h
  have hZ := pc_trivialPart_le_Z printedParabolicTuple printedParabolicTuple_product htrivial
  have ha : a ∈ pc_Z printedParabolicTuple := by
    simpa only [sub_add_cancel] using (pc_Z printedParabolicTuple).add_mem hZ b.property
  refine ⟨ha, ?_⟩
  exact (Submodule.Quotient.eq _).mpr htrivial

private theorem intervalLocalResidual
    (a : Fin 20 → Fin 6 → ParabolicK)
    (h : ∀ i, (printedParabolicTuple i - 1) *ᵥ a i = 0) :
    a ∈ pc_localPart printedParabolicTuple :=
  Submodule.mem_pi.mpr fun i _ ↦ LinearMap.mem_ker.mpr (h i)

set_option maxHeartbeats 400000 in
example :
    ∃ h : printedIntervalCycleParameterIncrement 5 (Sum.inr 2) ∈
        pc_Z printedParabolicTuple,
      printedParabolicBasis.equivFun
        (Submodule.Quotient.mk
          ⟨printedIntervalCycleParameterIncrement 5 (Sum.inr 2), h⟩)
        (Sum.inl 2) = (2 : ParabolicK) ∧
      (∑ k : Fin 4, g34b_X 5 k 2 •
        Pi.basisFun ParabolicK Index (Sum.inl k)) (Sum.inl 2) = 2 := by
  let b : pc_Z printedParabolicTuple :=
    (2 : ParabolicK) • ⟨_, printedParabolicParameters_mem (Sum.inl 2)⟩
  obtain ⟨h, hclass⟩ := intervalClassOfLocalResidual
    (printedIntervalCycleParameterIncrement 5 (Sum.inr 2)) b (intervalLocalResidual _ (by
      intro i
      simp only [printedIntervalCycleParameterIncrement, printedParabolicTuple_prefix]
      funext k
      fin_cases i <;> fin_cases k <;> decide +kernel))
  refine ⟨h, ?_, ?_⟩
  · rw [hclass]
    change printedParabolicBasis.equivFun
      ((Submodule.mkQ _) b) (Sum.inl 2) = _
    change printedParabolicBasis.equivFun
      ((2 : ParabolicK) • printedParabolicCocycle (Sum.inl 2)) (Sum.inl 2) = _
    rw [← printedParabolicBasis_apply, map_smul, Pi.smul_apply, Module.Basis.equivFun_self]
    decide +kernel
  · simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.basisFun_apply,
      Pi.single_apply]
    decide +kernel

set_option maxHeartbeats 400000 in
example :
    ∃ h : printedIntervalCycleParameterIncrement 4 (Sum.inr 2) ∈
        pc_Z printedParabolicTuple,
      printedParabolicBasis.equivFun
        (Submodule.Quotient.mk
          ⟨printedIntervalCycleParameterIncrement 4 (Sum.inr 2), h⟩)
        (Sum.inl 2) = (4 : ParabolicK) ∧
      (∑ k : Fin 4, g34b_X 4 k 2 •
        Pi.basisFun ParabolicK Index (Sum.inl k)) (Sum.inl 2) = 4 := by
  let b : pc_Z printedParabolicTuple :=
    (4 : ParabolicK) • ⟨_, printedParabolicParameters_mem (Sum.inl 2)⟩ +
      (-4/3 - 2/3*g34b_ω : ParabolicK) • ⟨_, printedParabolicParameters_mem (Sum.inl 3)⟩
  obtain ⟨h, hclass⟩ := intervalClassOfLocalResidual
    (printedIntervalCycleParameterIncrement 4 (Sum.inr 2)) b (intervalLocalResidual _ (by
      intro i
      have hprod : (((List.finRange 20).filter (fun t ↦
          Fin.ofNat 20 (plumbingLeft 4 - 1) ≤ t ∧
            t ≤ Fin.ofNat 20 (plumbingRight 4 - 1))).map printedParabolicTuple).prod =
          printedParabolicTuple 3 := by
        change g34h_refl g34b_ω 1 *
          (g34h_refl g34b_ω 2 * (g34h_refl g34b_ω 2 *
            (g34h_refl g34b_ω 3 * (g34h_refl g34b_ω 3 * 1)))) = g34h_refl g34b_ω 1
        rw [mul_one, printedParabolicReflection_square, mul_one,
          printedParabolicReflection_square, mul_one]
      simp only [printedIntervalCycleParameterIncrement, printedParabolicTuple_prefix, hprod]
      funext k
      fin_cases i <;> fin_cases k <;> decide +kernel))
  refine ⟨h, ?_, ?_⟩
  · rw [hclass]
    change printedParabolicBasis.equivFun
      ((Submodule.mkQ _) b) (Sum.inl 2) = _
    change printedParabolicBasis.equivFun
      ((4 : ParabolicK) • printedParabolicCocycle (Sum.inl 2) +
        (-4/3 - 2/3*g34b_ω : ParabolicK) • printedParabolicCocycle (Sum.inl 3)) (Sum.inl 2) = _
    rw [← printedParabolicBasis_apply, ← printedParabolicBasis_apply,
      map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Module.Basis.equivFun_self, Module.Basis.equivFun_self]
    decide +kernel
  · simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.basisFun_apply,
      Pi.single_apply]
    decide +kernel

#print axioms printed_interval_cycle_displacement

end HodgeLean.Foundations.Program.G34Native
