module

public import HodgeLean.Foundations.Program.G34Native.CellularCharacterOperators
public import HodgeLean.Foundations.Program.G34Native.QuadraticCharacterMap

@[expose] public section

/-! # The original factor as scalar quadratic characters of the retained cellular cycles -/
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
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- Scalar quadratic characters constructed from the actual retained factor injection.
The two coordinates are the original rational character and its original J-translate.
Source: G34 v1.5, Lemma 3.3; van Geemen, LNM 1594, §5. -/
def CurveFactorData.cellularKCharacters :
    WithJ (HQ (B.fiber D).X 1) ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩ →ₗ[QuadraticAlgebra ℚ (-3) 0]
      (hg2_H1 ℤ D.root →+ QuadraticAlgebra ℚ (-3) 0) :=
  quadraticCharacterMap _ (B.toCellularCharacters D F hv he ht)

/-- The original factor remains embedded as scalar quadratic characters.
Source: `quadraticCharacterMap_injective` and the original factor injection. -/
theorem CurveFactorData.cellularKCharacters_injective :
    Function.Injective (B.cellularKCharacters D F hv he ht) :=
  quadraticCharacterMap_injective _ _ (B.toCellularCharacters_injective D F hv he ht)

/-- The imaginary coefficient is exactly evaluation of the original rational factor class.
Source: the coefficient-one formula of `quadraticCharacterMap`. -/
theorem CurveFactorData.cellularKCharacters_im
    (u : WithJ (HQ (B.fiber D).X 1) ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩)
    (z : hg2_H1 ℤ D.root) :
    (B.cellularKCharacters D F hv he ht u z).im =
      B.toCellularCharacters D F hv he ht
        (WithJ.equiv ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩ u) z := rfl

/-- The specified quadratic group-ring element has eigenvalue ω on these actual scalar
characters. This uses equivariance of the original oriented edge attachments.
Source: G34 v1.5, Lemma 3.3; Birkenhake–Lange, Complex Abelian Varieties, §12.1. -/
theorem CurveFactorData.cellularKCharacters_quadratic
    (hd : ∀ (h : G) ε,
      (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
        (F.edge ε) = F.edge (hg2_actEdge h ε))
    (u : WithJ (HQ (B.fiber D).X 1) ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩)
    (z : hg2_H1 ℤ D.root) :
    B.cellularKCharacters D F hv he ht u
        (cellularGroupRing D.root B.quadratic_coefficient z) =
      (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-3) 0) *
        B.cellularKCharacters D F hv he ht u z := by
  apply quadraticCharacterMap_precomp _ _ (cellularGroupRing D.root B.quadratic_coefficient).toAddMonoidHom
  intro v w
  exact congrArg (fun χ => χ w) (B.toCellularCharacters_quadratic D F hv he ht hd v)

#print axioms CurveFactorData.cellularKCharacters
#print axioms CurveFactorData.cellularKCharacters_injective
#print axioms CurveFactorData.cellularKCharacters_im
#print axioms CurveFactorData.cellularKCharacters_quadratic
end HodgeLean.Foundations.Program.G34Native
