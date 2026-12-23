module

public import HodgeLean.Foundations.Library.Hilbert.QuotKernelRecoveryProofs

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Recovery of a quotient from the evaluation of its kernel

The generation bound and representability are later steps.
-/

/-- A quotient with relatively generated kernel is the cokernel of the evaluated kernel map.
Source: Nitsure, *Construction of Hilbert and Quot Schemes*, arXiv:math/0504590, §5,
diagram (**) and the recovery argument immediately following it, pp. 25–26. -/
theorem quotRecoverOfKernelCounit {X T : Scheme.{0}} (p : X ⟶ T)
    {E F : X.Modules} (q : E ⟶ F) [Epi q]
    (hgen : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q))) :
    f5sheaf_QuotIso
      (cokernel.π
        (((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ≫ kernel.ι q))
      q :=
  quotRecoverOfKernelCounit_aux p q hgen

example {X T : Scheme.{0}} (p : X ⟶ T)
    {E F : X.Modules} (q : E ⟶ F) [Epi q]
    (hgen : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q))) :
    f5sheaf_QuotIso
      (cokernel.π
        (((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ≫ kernel.ι q))
      q :=
  quotRecoverOfKernelCounit p q hgen

end HodgeLean.Foundations.Library.Hilbert
