module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CubicLineAppellHumbertProofs

/-! # Degree-one cubic factor coordinates on the G34 fibre

Implication from the reference theta identification and the marked cubic line isomorphism
to factor coordinates on the original cover. -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

local notation "B" => wtr_Domain 4
local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)

/-- The cubic line has Appell–Humbert coordinates of degree one on the original marked cover.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Lem. 2.4.7
(checked against source), and G34 v1.5, §2.1 (checked against source). -/
theorem g34_cubicLine_fibreAppellHumbert {n : ℕ}
    (D : G34PaperHmwc.MarkedFibres n) (m : B) (u : MarkedUniformization (X[m]))
    (Qref : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQref : b2_IsRiemannForm _ u.filtration Qref) (a : b5_V _ u.filtration)
    (e : X[m] ≅ b5_model _ u.filtration u.weightOne Qref)
    {k : ℕ} (b : Module.Basis (Fin (k + 1)) ℂ
      (b5_sections _ u.filtration u.weightOne Qref 3))
    {Lref : (X[m]).left.Modules} (P : Lref.ProjPresentation (X[m]).hom k)
    (hRef : ReferenceThetaFactorIdentification m u Qref hQref a e b P)
    (hLine : Nonempty (Lref ≅
      (Scheme.Modules.pullback (D.objIso m).inv.left).obj (D.obj m).pol)) :
    let Λ := Fin u.rank → ℤ
    let Q : LinearMap.BilinForm ℤ Λ := 3 • Qref
    let χ := -b52_translationCharacter Λ u.filtration u.weightOne Q 1 a
    let Lm := (Scheme.Modules.pullback (D.objIso m).inv.left).obj (D.obj m).pol
    b2_IsRiemannForm Λ u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates (X[m]) Lm u Q χ 1) :=
  g34_cubicLine_fibreAppellHumbert_aux D m u Qref hQref a e b P hRef hLine

example (m : B) (u : MarkedUniformization X[m])
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (a : b5_V _ u.filtration) :
    -(b52_translationCharacter _ u.filtration u.weightOne Q 1 a) +
      b52_translationCharacter _ u.filtration u.weightOne Q 1 a = 0 :=
  neg_add_cancel _

end HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

#print axioms HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor.g34_cubicLine_fibreAppellHumbert
