module

public import HodgeLean.Foundations.Program.G34Native.FactorCurvePairingRows

@[expose] public section

/-! # Integral multiples of classes in the retained curve factor -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
  (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
local instance : Module.Finite ℤ (B.lattice D) :=
  Module.Finite.of_injective (B.lattice D).subtype Subtype.val_injective
local instance : Module.Free ℤ (B.lattice D) := Module.Free.of_basis
  (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ D.C)) (B.lattice D)).2

/-- The original integral pairing rows span rational H¹ of the retained factor.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§4.1–4.2, 5.3, 12.1. -/
theorem CurveFactorData.pairingColumns_span :
    Submodule.span ℚ (Set.range (B.pairingColumns D)) = ⊤ := by
  let Q := projectorQ (b4_groupEnd ℂ B.coefficient) B.denominator B.intersection
  have hF := projectorWeightOne (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient)
  have hQ := projectorRiemann (b4_groupEnd ℂ B.coefficient) B.denominator (b3_periodF ℂ D.C)
    B.intersection (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
  have hs := integralPairingRows_span (B.lattice D) Q
    (b2_riemannForm_nondegenerate (B.filtration D) Q hF hQ)
  have he : Submodule.span ℚ (Set.range (B.pairingColumns D)) =
      (Submodule.span ℚ (Set.range (fun x : B.lattice D =>
        (Int.castAddHom ℚ).comp (Q x).toAddMonoidHom))).map (B.h1 D).symm.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [he, hs, Submodule.map_top, LinearEquiv.range]

/-- Each rational factor class has a nonzero integer multiple equal to one
original integral pairing row.
Source: Bourbaki, Algebra, Ch. II, §3; Birkenhake–Lange, §§1.2, 12.1. -/
theorem CurveFactorData.pairingColumn_integer_multiple (u : HQ (B.fiber D).X 1) :
    ∃ (n : ℤ) (x : B.lattice D), n ≠ 0 ∧ n • u = B.pairingColumn D x :=
  integer_multiple_of_rational_span (B.pairingColumns D) (B.pairingColumns_span D) u

end HodgeLean.Foundations.Program.G34Native
