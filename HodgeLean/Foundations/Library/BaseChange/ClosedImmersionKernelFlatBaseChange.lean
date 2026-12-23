module

public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChangeProofs
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs

/-! # Flat pullback of a closed immersion restriction kernel

Implication from flatness and a cartesian square to comparison of the kernels
of the two closed immersion units. This supplies the kernel comparison for
field extension of the twisted Hilbert restriction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

open HodgeLean.Foundations.Curves.Picard.Families (Product)
open HodgeLean.Foundations.Library.Hilbert (hilbertTwistRestriction)

namespace HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChange

/-- Flat pullback carries the kernel of restriction to a closed subscheme to
the kernel of restriction to its inverse image.
Source: Stacks Project revision ed88ff78, kernel consequence of Lemmas 29.26.3 (01U5) and
30.5.1 (02KG), checked against source.
-/
theorem closedImmersion_unit_kernel_flatBaseChange {X X' Z Z' : Scheme.{u}} (j : Z ⟶ X)
    (j' : Z' ⟶ X') (c : Z' ⟶ Z) (h : X' ⟶ X) [IsClosedImmersion j] (hh : Flat h)
    (H : IsPullback j' c h j) (M : X.Modules) [M.IsQuasicoherent] :
    Nonempty ((Scheme.Modules.pullback h).obj
        (kernel ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M)) ≅
      kernel ((Scheme.Modules.pullbackPushforwardAdjunction j').unit.app
        ((Scheme.Modules.pullback h).obj M))) :=
  ClosedImmersionKernelFlatBaseChangeProofs.closedImmersion_unit_kernel_flatBaseChange_aux j j' c h hh H M

example {X T : Over (Spec ↧ℂ)} (J : (Product X T).IdealSheafData) (L : X.left.Modules)
    {X' Z' : Scheme} (j' : Z' ⟶ X') (h : X' ⟶ pullback X.hom T.hom)
    (c : Z' ⟶ J.subscheme) (hh : Flat h) (H : IsPullback j' c h J.subschemeι)
    [((Scheme.Modules.pullback (pullback.fst X.hom T.hom)).obj L).IsQuasicoherent] :
    Nonempty ((Scheme.Modules.pullback h).obj (kernel (hilbertTwistRestriction J L)) ≅
      kernel ((Scheme.Modules.pullbackPushforwardAdjunction j').unit.app
        ((Scheme.Modules.pullback h).obj
          ((Scheme.Modules.pullback (pullback.fst X.hom T.hom)).obj L)))) :=
  closedImmersion_unit_kernel_flatBaseChange J.subschemeι j' c h hh H _

#print axioms closedImmersion_unit_kernel_flatBaseChange

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChange
