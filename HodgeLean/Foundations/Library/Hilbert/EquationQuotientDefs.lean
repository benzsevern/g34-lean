module

public import HodgeLean.Foundations.Algebraic.GrassmannianSheafUnivProp
public import HodgeLean.Foundations.Algebraic.GrassmannianRepComplex
public import HodgeLean.Foundations.Library.Hilbert.EquationPoints

@[expose] public section

/-! # Coordinate kernels of complex quotient fibres -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

/-- The coordinate kernel of a free-sheaf quotient pulled back to a complex point.
The coordinates are the images of the named free generators on global sections over
`Spec ℂ`.
Source: EGA 0_I, §4.3.1 (inverse image of modules); EGA I, §9.7 (quotient coordinates). -/
def hilb_fibreKernel {T : Over (Spec ↧ℂ)} {N : ℕ} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin N) ⟶ F) (t : ComplexPoint T) :
    Submodule ℂ (Fin N → ℂ) := by
  let fibre := f5sheaf_pb t.left q
  let G := (Scheme.Modules.pullback t.left).obj F
  letI := Module.compHom (G.val.obj (Opposite.op ⊤))
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let generators (i : Fin N) : G.val.obj (Opposite.op ⊤) :=
    (G.freeHomEquiv fibre i).val (Opposite.op ⊤)
  exact LinearMap.ker (Fintype.linearCombination ℂ generators)

example {T : Over (Spec ↧ℂ)} {N : ℕ} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin N) ⟶ F) (t : ComplexPoint T) :
    Submodule ℂ (Fin N → ℂ) :=
  hilb_fibreKernel q t

end HodgeLean.Foundations.Library.Hilbert
