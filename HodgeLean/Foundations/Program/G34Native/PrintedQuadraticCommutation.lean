module

public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticGenerator

@[expose] public section

/-! # The retained quadratic operator commutes with every group-ring numerator -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The group-ring action is literally the difference of the two retained scalar actions.
Source: the definition `printedQuadraticCoefficient`; Birkenhake–Lange, §12.1. -/
theorem printedQuadraticCoefficient_end {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) :
    b4_groupEnd ℂ (C := D.C) printedQuadraticCoefficient =
      b4_latticeAct ℂ printedQuadraticScalar - b4_latticeAct ℂ printedQuadraticScalar⁻¹ := by
  classical
  simp only [b4_groupEnd, printedQuadraticCoefficient, sub_smul, Finset.sum_sub_distrib,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The retained quadratic operator commutes with any integral numerator on the same cover.
Source: centrality of `printedQuadraticScalar`; Birkenhake–Lange, §§11.4, 12.1. -/
theorem printedQuadraticCoefficient_commutes {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) (a : PrintedReflectionGroup → ℤ)
    (x : b3_periodLattice ℂ D.C) :
    b4_groupEnd ℂ a (b4_groupEnd ℂ printedQuadraticCoefficient x) =
      b4_groupEnd ℂ printedQuadraticCoefficient (b4_groupEnd ℂ a x) := by
  have hc (z : PrintedReflectionGroup) (hz : ∀ g, z * g = g * z)
      (u : b3_periodLattice ℂ D.C) :
      b4_latticeAct ℂ z (b4_groupEnd ℂ a u) =
        b4_groupEnd ℂ a (b4_latticeAct ℂ z u) := by
    simp only [b4_groupEnd, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
      map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro g _
    apply congrArg (fun v : b3_periodLattice ℂ D.C ↦ a g • v)
    let ev := fun f : b3_periodLattice ℂ D.C →+ b3_periodLattice ℂ D.C ↦ f u
    have hzg := congrArg ev (b4_latticeAct_mul D.holomorphic_action z g)
    have hgz := congrArg ev (b4_latticeAct_mul D.holomorphic_action g z)
    have he := congrArg (fun k : PrintedReflectionGroup ↦ b4_latticeAct ℂ k u) (hz g)
    exact hzg.symm.trans (he.trans hgz)
  have hi (g : PrintedReflectionGroup) :
      printedQuadraticScalar⁻¹ * g = g * printedQuadraticScalar⁻¹ :=
    (show Commute printedQuadraticScalar g from printedQuadraticScalar_central g).inv_left
  have hq (u : b3_periodLattice ℂ D.C) :
      b4_groupEnd ℂ printedQuadraticCoefficient u =
        b4_latticeAct ℂ printedQuadraticScalar u - b4_latticeAct ℂ printedQuadraticScalar⁻¹ u :=
    congrArg (fun f : b3_periodLattice ℂ D.C →+ b3_periodLattice ℂ D.C ↦ f u)
      (printedQuadraticCoefficient_end D)
  calc
    b4_groupEnd ℂ a (b4_groupEnd ℂ printedQuadraticCoefficient x) =
        b4_groupEnd ℂ a (b4_latticeAct ℂ printedQuadraticScalar x -
          b4_latticeAct ℂ printedQuadraticScalar⁻¹ x) := congrArg (b4_groupEnd ℂ a) (hq x)
    _ = b4_groupEnd ℂ a (b4_latticeAct ℂ printedQuadraticScalar x) -
          b4_groupEnd ℂ a (b4_latticeAct ℂ printedQuadraticScalar⁻¹ x) := map_sub _ _ _
    _ = b4_latticeAct ℂ printedQuadraticScalar (b4_groupEnd ℂ a x) -
          b4_latticeAct ℂ printedQuadraticScalar⁻¹ (b4_groupEnd ℂ a x) := by
      exact congrArg₂ (fun u v : b3_periodLattice ℂ D.C ↦ u - v)
        (hc printedQuadraticScalar printedQuadraticScalar_central x).symm
        (hc printedQuadraticScalar⁻¹ hi x).symm
    _ = b4_groupEnd ℂ printedQuadraticCoefficient (b4_groupEnd ℂ a x) := (hq _).symm

#print axioms printedQuadraticCoefficient_end
#print axioms printedQuadraticCoefficient_commutes
end HodgeLean.Foundations.Program.G34Native
