module

public import HodgeLean.Foundations.Program.G34Native.AttachedQuadraticCharacters
public import HodgeLean.Foundations.Program.G34Native.QuadraticCharacterRange

@[expose] public section

/-! # The exact scalar character image of the retained factor -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
  (D : GaloisCurveCover G r) (B : CurveFactorData D)
  (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
  (hd : ∀ (h : G) ε,
    (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
      (F.edge ε) = F.edge (hg2_actEdge h ε))
local instance attachedQuadraticRangePeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance attachedQuadraticRangePeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

include hd

/-- The scalar quadratic image is exactly the intersection of the original primitive
projector condition on its imaginary character and the original quadratic equation.
The numerator, denominator, and quadratic group-ring element are those of B.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1–12.2;
van Geemen, LNM 1594, §5. -/
theorem CurveFactorData.mem_cellularKCharacters_range_iff
    (χ : hg2_H1 ℤ D.root →+ QuadraticAlgebra ℚ (-3) 0) :
    χ ∈ LinearMap.range (B.cellularKCharacters D F hv he ht) ↔
      (cellularCharacterGroupRing D.root B.coefficient
        ((QuadraticAlgebra.imₗ (-3) 0 : QuadraticAlgebra ℚ (-3) 0 →ₗ[ℚ] ℚ).toAddMonoidHom.comp χ) =
          (B.denominator : ℚ) •
            ((QuadraticAlgebra.imₗ (-3) 0 : QuadraticAlgebra ℚ (-3) 0 →ₗ[ℚ] ℚ).toAddMonoidHom.comp χ)) ∧
      (∀ z, χ (cellularGroupRing D.root B.quadratic_coefficient z) =
        (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-3) 0) * χ z) := by
  change χ ∈ LinearMap.range (quadraticCharacterMap _
    (B.toCellularCharacters D F hv he ht)) ↔ _
  rw [mem_quadraticCharacterMap_range_iff _ _
    (cellularGroupRing D.root B.quadratic_coefficient).toAddMonoidHom]
  · rw [B.mem_cellularCharacters_range_iff_groupRing D F hv he ht hd]
    rfl
  · intro u z
    exact congrArg (fun ψ => ψ z)
      (B.toCellularCharacters_quadratic D F hv he ht hd u)

#print axioms CurveFactorData.mem_cellularKCharacters_range_iff
end HodgeLean.Foundations.Program.G34Native
