module

public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ConormalCoreDefs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

@[expose] public section

/-! # Conormal sheaves of the paired centres
The conormal is the pullback of the ideal sheaf, as a kernel of modules.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Program

/-- The actual exceptional scheme, by base change of the centre immersion.
Source: Schoen (1988), §2, pp. 14–18, Eᵢ over Kᵢ₋₁. -/
def s2c_exceptional {B' B : Over (Spec ↧ℂ)} (b : B' ⟶ B)
    (I : B.left.IdealSheafData) : Over (Spec ↧ℂ) :=
  pullback b (s2c_subschemeι B I)

example {B' B : Over (Spec ↧ℂ)} (b : B' ⟶ B) (I : B.left.IdealSheafData) :
    s2c_exceptional b I = pullback b (s2c_subschemeι B I) := rfl

end HodgeLean.Foundations.Program
