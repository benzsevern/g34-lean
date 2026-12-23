module

public import HodgeLean.Foundations.Program.PrymContractionProjectionInterfaces
public import HodgeLean.Foundations.AbelianQuotient.Defs

@[expose] public section

/-! # Cup naturality for a marked geometric map to an arbitrary abelian retract -/
noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations
open Program

/-- A degree-one marking equation for the actual map implies its cup equation
in every degree, with every scalar in the marking retained.
Source: Birkenhake–Lange, Complex Abelian Varieties, Lemma 1.3.1;
`g32c_cupC_pullback`, `g32c_proj_class_aux`. -/
theorem markedPower_cup_pullback (J Y : AbelianQuotient.Variety)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r n : ℕ) (q : g3_power J.X r ⟶ Y.X)
    (mark : V →ₗ[ℂ] ℂ ⊗[ℚ] HQ Y.X 1)
    (lower : V →ₗ[ℂ] (Fin r → ℂ ⊗[ℚ] HQ J.X 1))
    (hmark : (homPullback q 1).baseChange ℂ ∘ₗ mark =
      g32p_powerOne J.X r ∘ₗ lower) (w : ⋀[ℂ]^n V) :
    letI := (torusCohomology_cupProductOf Y.X).finite
    (homPullback q n).baseChange ℂ
      (((cupProductOf Y.X).cupWedgeMap n).baseChange ℂ
        ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm
          (exteriorPower.map n mark w))) =
      g32p_powerClass J.X r n (exteriorPower.map n lower w) := by
  letI := (torusCohomology_cupProductOf Y.X).finite
  letI := (torusCohomology_cupProductOf (g3_power J.X r)).finite
  rw [g32c_cupC_pullback]
  unfold g32p_powerClass
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 2
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hmark,
    exteriorPower.map_comp, LinearMap.comp_apply]

#print axioms markedPower_cup_pullback
end HodgeLean.Foundations
