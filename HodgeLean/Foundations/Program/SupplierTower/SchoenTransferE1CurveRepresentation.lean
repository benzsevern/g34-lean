module

public import HodgeLean.Foundations.Program.SchoenTransferE1Defs
public import HodgeLean.Foundations.CyclicAction
public import HodgeLean.RealDefs.FiniteBettiCompact
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferE1CurveRepresentation

@[expose] public section

/-! # Supplier-chart retype of `SchoenTransferE1CurveRepresentation`
Group-generic copies, over `S : SupplierChartData G`, of `s4_e1_curve_generator_pow`,
`s4_e1_curve_character_decomposition` from `HodgeLean.Foundations.Program.SchoenTransferE1CurveRepresentation`, which
are stated over `g32p_Supplier`. The proofs are the originals with the supplier retyped; the originals are unchanged.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The literal residual generator supplied by e has m-th power equal to the identity on cohomology.
Source: Schoen (1988), §1, p. 5, the residual cyclic generator. -/
theorem s4_e1_curve_generator_pow
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a u ≫ a v) (n : ℕ) :
    homPullback (a (e.symm (.ofAdd 1))) n ^ S.m = 1 := by
  have hp : Multiplicative.ofAdd (1 : ZMod S.m) ^ S.m = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self,
      mul_one, ofAdd_zero]
  apply s4_e1_curvePullback_pow Y a ha1 hamul n
  rw [← map_pow, hp, map_one]

/-- The actual residual pullback splits into all its root-of-unity character spaces
in every cohomological degree after extension to the complex numbers.
Source: Schoen (1988), Lemma 1.1, p. 5; finite cyclic semisimplicity. -/
theorem s4_e1_curve_character_decomposition
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a u ≫ a v) (n : ℕ) :
    DirectSum.IsInternal (fun ζ : rootsOfUnity S.m ℂ =>
      Module.End.eigenspace ((homPullback (a (e.symm (.ofAdd 1))) n).baseChange ℂ)
        ((ζ : ℂˣ) : ℂ)) := by
  letI := (finbetti_finiteBetti Y).finite n
  exact HodgeLean.Foundations.isInternal_eigenspace_baseChange _
    (lt_of_lt_of_le (by decide : 0 < 3) S.three_le)
    (SupplierTower.s4_e1_curve_generator_pow S Y a e ha1 hamul n)

#print axioms SupplierTower.s4_e1_curve_generator_pow
#print axioms SupplierTower.s4_e1_curve_character_decomposition

end HodgeLean.Foundations.Program.SupplierTower
