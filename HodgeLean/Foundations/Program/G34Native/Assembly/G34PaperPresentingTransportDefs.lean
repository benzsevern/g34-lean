module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs

/-! # The presenting generator and level points in the paper family -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperPresentingTransport

open G34PaperHmwc G34PaperLocalMarkedPeriod

variable {n : ℕ} {M : OrdinaryModel n} {K : WeilModel M} {D : MarkedFibres n}

/-- The points of the pulled-back paper family over an analytic open.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 (checked against source),
and `IntegralProductMarking.product`. -/
abbrev PaperOpenPoints (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) :=
  {z : U × ComplexPoint (Over.mk ((K.paperFamily D hn).total.hom ≫ (K.paper D).hom)) //
    Point.map (relTorus_totalProj (K.paper D) (K.paperFamily D hn)) z.2 = z.1.val}

/-- The native Weil generator carried to the paper fibre by the presenting isomorphism.
Source: Severn, G34 v1.5, §2.1 `def:weiltype` and `subsec:moduli`,
TeX 139–141 and 149–151 (checked against source). -/
abbrev presentingGenerator (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) : paperFibre K D hn x ⟶ paperFibre K D hn x :=
  let j : QuadraticAlgebra ℤ (-3) 0 := ⟨0, 1⟩
  let a : Over.mk P.pair.1.val.f ⟶ Over.mk P.pair.1.val.f :=
    Over.homMk (P.pair.2.act j) (P.pair.2.act_over j)
  let e := P.fibreIso hn
  e.hom ≫ a ≫ e.inv

/-- The level point with its original index, carried to the paper fibre.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 (checked against source),
and `PolarisedAbelianScheme.P`. -/
abbrev presentingLevel (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) (i : Fin (2 * 8)) : ComplexPoint (paperFibre K D hn x) :=
  let p := P.pair.1.val.P i
  Point.map (P.fibreIso hn).inv (Over.homMk p.1 p.2)

/-- The evaluations over the open agree with the native generator and each ordered
level point of every pair presenting the point, using its specified fibre isomorphism.
Source: Severn, G34 v1.5, §2.1 `def:weiltype` and `subsec:moduli`,
TeX 139–141 and 149–151 (checked against source). -/
abbrev RealizesPresentations (hn : 3 ≤ n) (U : Opens (ComplexPoint (K.paper D)))
    (act : C(PaperOpenPoints K D hn U, PaperOpenPoints K D hn U))
    (level : Fin (2 * 8) → C(U, PaperOpenPoints K D hn U)) : Prop :=
  let incl := relTorus_fibreIncl (K.paper D) (K.paperFamily D hn)
  ∀ (b : U) (P : PaperFibrePresentation K D b.val),
    (∀ (z : PaperOpenPoints K D hn U) (x : ComplexPoint (paperFibre K D hn b.val)),
      z.val = (b, incl b.val x) →
      (act z).val = (b, incl b.val (Point.map (presentingGenerator hn P) x))) ∧
    ∀ i, (level i b).val = (b, incl b.val (presentingLevel hn P i))

end HodgeLean.Foundations.Program.G34Native.G34PaperPresentingTransport
