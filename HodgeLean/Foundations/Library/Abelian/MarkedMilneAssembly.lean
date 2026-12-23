module

public import HodgeLean.Foundations.Library.Abelian.MarkedPowerCup
public import HodgeLean.Foundations.Library.Abelian.MilneRetraction
public import HodgeLean.Foundations.Library.Algebra.ExteriorMapGrading

@[expose] public section

/-! # Milne transport through an equivariant degree-one marking -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations
open Program Symplectic

/-- Milne transport for an arbitrary marked exterior tensor on an actual retract.
The two comparisons are in degree one; the higher cup and fixed-vector equations
are derived here, rather than assumed on the desired cycle class.
Source: G34 v1.5, Proposition 4.6, steps 2–3; Milne (1999), Theorem 3.2
and Lemma 3.1; `milne_algebraic_on_retract`, `g32c_exterior_invariant_degree`. -/
theorem markedMilne_algebraic (J Y : AbelianQuotient.Variety)
    (pol : HQ J.X 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf J.X) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian J.X) (spec_bettiDeRhamIso_abelian J.X)
      (hodgeDecomposition_of_abelian J.X) (torusCohomology_cupProductOf J.X) hη)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r p : ℕ) (i : Y.X ⟶ g3_power J.X r) (q : g3_power J.X r ⟶ Y.X)
    [IsMonHom i] (N : ℕ) (hN : 0 < N) (hret : i ≫ q = 𝟙 Y.X ^ N)
    (mark : V →ₗ[ℂ] ℂ ⊗[ℚ] HQ Y.X 1)
    (lower : V →ₗ[ℂ] (Fin r → ℂ ⊗[ℚ] HQ J.X 1))
    (hmark : (homPullback q 1).baseChange ℂ ∘ₗ mark =
      g32p_powerOne J.X r ∘ₗ lower)
    (act : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → Module.End ℂ V)
    (heq : ∀ u ∈ g32p_lefschetz J.X pol,
      g32p_diag J.X u r ∘ₗ lower = lower ∘ₗ act u)
    (z : ExteriorAlgebra ℂ V)
    (hz : ∀ u ∈ g32p_lefschetz J.X pol, ExteriorAlgebra.map (act u) z = z) :
    letI := (torusCohomology_cupProductOf Y.X).finite
    ((cupProductOf Y.X).cupWedgeMap (2 * p)).baseChange ℂ
      ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (2 * p)).symm
        (exteriorPower.map (2 * p) mark
          (DirectSum.decompose (fun n : ℕ => ⋀[ℂ]^n V) z (2 * p)))) ∈
      (algebraicCycleClassSpan Y.X p).baseChange ℂ := by
  letI := (torusCohomology_cupProductOf Y.X).finite
  apply milne_algebraic_on_retract J Y pol hη hpos r p i q N hN hret _
    (exteriorPower.map (2 * p) lower
      (DirectSum.decompose (fun n : ℕ => ⋀[ℂ]^n V) z (2 * p)))
  · intro u hu
    exact g32c_exterior_invariant_degree lower (g32p_diag J.X u r) (act u)
      (heq u hu) (2 * p) z (hz u hu)
  · exact markedPower_cup_pullback J Y r (2 * p) q mark lower hmark _

#print axioms markedMilne_algebraic
end HodgeLean.Foundations
