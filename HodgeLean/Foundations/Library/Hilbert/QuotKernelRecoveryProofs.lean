module

public import HodgeLean.Foundations.Algebraic.GrassmannianSheafQuot

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

theorem quotRecoverOfKernelCounit_aux {X T : Scheme.{0}} (p : X ⟶ T)
    {E F : X.Modules} (q : E ⟶ F) [Epi q]
    (hgen : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q))) :
    f5sheaf_QuotIso
      (cokernel.π
        (((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ≫ kernel.ι q))
      q := by
  let ev := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)
  letI : Epi ev := hgen
  let k := ev ≫ kernel.ι q
  change f5sheaf_QuotIso (cokernel.π k) q
  have hk : k ≫ q = 0 := by
    simp only [k, Category.assoc, kernel.condition, comp_zero]
  refine f5sheaf_QuotIso.of_kernel (cokernel.π k) q ?_ ?_
  · have hfactor : cokernel.π k ≫ cokernel.desc k q hk = q := cokernel.π_desc k q hk
    calc
      kernel.ι (cokernel.π k) ≫ q =
          kernel.ι (cokernel.π k) ≫ (cokernel.π k ≫ cokernel.desc k q hk) :=
        congrArg (fun r : E ⟶ F ↦ kernel.ι (cokernel.π k) ≫ r) hfactor.symm
      _ = 0 := by simp only [← Category.assoc, kernel.condition, zero_comp]
  · rw [← cancel_epi ev, ← Category.assoc, comp_zero]
    exact cokernel.condition k

#print axioms quotRecoverOfKernelCounit_aux

end HodgeLean.Foundations.Library.Hilbert
