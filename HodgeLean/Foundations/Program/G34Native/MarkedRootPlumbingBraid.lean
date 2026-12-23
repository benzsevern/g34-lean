module

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingBraidProofs

/-! Implication from the powered Appendix A phase map to its meridian braid
in the reference marking. -/

@[expose] public section

noncomputable section
open scoped UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- The root meridian is a signed first-return twist repeated by the centre and
semisimple factors.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source). -/
theorem marked_root_plumbing_braid_meridian
    (z₀ : Fin 17 → ℍ) (rev : Bool) (j : Fin 17) :
    markedRootPlumbingBraid z₀ rev (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
      ((if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^
        markedRootPlumbingHurwitzPeriod j) ^
          (markedRootPlumbingCenterOrder * markedRootPlumbingSemisimplePeriod j) :=
  marked_root_plumbing_braid_meridian_aux z₀ rev j

example :
    markedRootPlumbingBraid (fun _ ↦ UpperHalfPlane.I) false
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ UpperHalfPlane.I) (2 : Fin 17)))) =
      (markedPhiPositiveBraid 2 ^ (2 : ℕ)) ^ (6 : ℕ) :=
  marked_root_plumbing_braid_meridian (fun _ ↦ UpperHalfPlane.I) false 2

#print axioms marked_root_plumbing_braid_meridian

end HodgeLean.Foundations.Program.G34Native
