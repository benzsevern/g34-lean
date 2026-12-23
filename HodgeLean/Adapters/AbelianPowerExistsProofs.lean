module

public import HodgeLean.Adapters.AbelianPowerActualInstances

public section

/-! # Body for existence of the powers of an abelian variety -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeLean.Adapters

theorem abelianPower_exists_aux (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (r : ℕ) :
    ∃ (Y : Over (Spec ↧ℂ)) (_ : GrpObj Y) (_ : IsCommMonObj Y),
      IsIntegral Y.left ∧ Smooth Y.hom ∧ IsProjective Y.hom ∧
        Nonempty (AbelianPowerData A Y r) :=
  ⟨g3_power A r, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨g3_powerData A r⟩⟩

end HodgeLean.Adapters
