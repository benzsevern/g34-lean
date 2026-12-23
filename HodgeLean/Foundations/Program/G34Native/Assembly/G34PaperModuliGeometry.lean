module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliGeometryProofs

/-! # Geometry of the retained G34 Weil fine moduli

From the retained Weil fine model and its marked fibres at full level at least three,
the marked origin component is smooth over ℂ of relative dimension sixteen. This is
the component used by G34 Q0 coverage and its local inverses.
-/

public section

open AlgebraicGeometry

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

/-- The component through the origin of the marked polarized lattice of signature `(4,4)`
is smooth of relative dimension sixteen over the complex numbers at full level at least three.
Source: G34 v1.5, §2.1 (`subsec:moduli`) and proof of `thm:transfer` (checked against
source); van Geemen, *An introduction to the Hodge conjecture for abelian varieties*
(1994), §§5.5–5.11; Lan, *Arithmetic compactifications of PEL-type Shimura varieties*
(revision 2021), Thm. 1.4.1.11, Cor. 1.4.1.12, Rem. 1.4.3.9 and Thm. 2.2.4.13 (checked against source).
The comparison with the retained Weil-pair deformation functor over Artinian bases is
a formalization step. -/
theorem WeilModel.paper_smoothOfRelativeDimension {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n) :
    SmoothOfRelativeDimension (4 ^ 2) (K.paper D).hom :=
  K.paper_smoothOfRelativeDimension_aux D hn

#print axioms WeilModel.paper_smoothOfRelativeDimension

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
