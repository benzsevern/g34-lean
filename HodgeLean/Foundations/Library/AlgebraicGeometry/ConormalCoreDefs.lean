module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Program

/-- The ideal module of a scheme immersion, defined by the structure-sheaf map.
Source: Hartshorne, Algebraic Geometry, II.5, the ideal sheaf of a subscheme. -/
def s2c_idealModule {K B : Scheme} (k : K ⟶ B) : B.Modules :=
  kernel (show (SheafOfModules.unit B.ringCatSheaf : B.Modules) ⟶
      (Scheme.Modules.pushforward k).obj (SheafOfModules.unit K.ringCatSheaf) from
    SheafOfModules.unitToPushforwardObjUnit k.toRingCatSheafHom)

example {K B : Scheme} (k : K ⟶ B) : s2c_idealModule k =
    kernel (show (SheafOfModules.unit B.ringCatSheaf : B.Modules) ⟶
      (Scheme.Modules.pushforward k).obj (SheafOfModules.unit K.ringCatSheaf) from
      SheafOfModules.unitToPushforwardObjUnit k.toRingCatSheafHom) := rfl

/-- The conormal module I/I² on the centre itself.
Source: Hartshorne, Algebraic Geometry, II.8, conormal sheaf. -/
def s2c_conormal {K B : Scheme} (k : K ⟶ B) : K.Modules :=
  (Scheme.Modules.pullback k).obj (s2c_idealModule k)

example {K B : Scheme} (k : K ⟶ B) :
    s2c_conormal k = (Scheme.Modules.pullback k).obj (s2c_idealModule k) := rfl

end HodgeLean.Foundations.Program
