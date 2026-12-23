module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusDefs
import HodgeLean.Adapters.DegreeOneLatticeProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cProjection
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusRealization

/-! # U4c-2 proofs for the two geometric steps
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

set_option maxHeartbeats 400000 in
/-- The holomorphic Hodge-plane step of U4c-2.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II*, Amer. J. Math. 90 (1968), §1(a),
Thm. 1.1 and §1(b), Thm. 1.27(i) (checked against source). -/
theorem transportedHodgePlaneCoincidence_isClosedAnalytic_aux :
    transportedHodgePlaneCoincidence_isClosedAnalytic_target := by
  intro M _ _ _ relativeA q hq baseIso φ hφ hΦ hP a ha
  let V := ℂ ⊗[ℚ] HQ ((F).univ origin).X 1
  let c := ((abelianH1Basis ((F).univ origin).X).baseChange ℂ).equivFun
  let α : V ≃ₗ[ℂ] V :=
    (LinearEquiv.ofBijective a ha).baseChange ℚ ℂ _ _
  have hfixed := G34PaperModuliU4cProjection.fixedHodgePlane_hasLocalProjections (α.trans c)
  have hrel := G34PaperModuliU4cProjection.relativeHodgePlane_hasLocalProjections
    M relativeA q hq baseIso φ hφ hΦ hP c
  have h := G34PaperModuliU4cLocusReduction.closedAnalytic_eq_of_localProjections hfixed hrel
  have hc (m : B) : (fixedHodgePlane m).map (α.trans c).toLinearMap =
      ((fixedHodgePlane m).map (a.baseChange ℂ)).map c.toLinearMap :=
    Submodule.map_comp (a.baseChange ℂ) c.toLinearMap (fixedHodgePlane m)
  have hs :
      {m | (fixedHodgePlane m).map (α.trans c).toLinearMap =
        (relativeHodgePlane M relativeA q baseIso φ m (hP m)).map c.toLinearMap} =
      {m | (fixedHodgePlane m).map (a.baseChange ℂ) = relativeHodgePlane M relativeA q baseIso φ m (hP m)} := by
    ext m
    change _ = _ ↔ _ = _
    rw [hc]
    exact (Submodule.map_injective_of_injective c.injective).eq_iff
  exact hs ▸ h

/-- The pointwise realization step of U4c-2.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.1 and
App. A, Cor. A.4 (checked against source). -/
theorem transportedLatticeHodgeIso_iff_aux : transportedLatticeHodgeIso_iff_target := by
  exact G34PaperModuliU4cLocusRealization.transportedLatticeHodgeIso_of_periods

#print axioms transportedHodgePlaneCoincidence_isClosedAnalytic_aux
#print axioms transportedLatticeHodgeIso_iff_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocus
