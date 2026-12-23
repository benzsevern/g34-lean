module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian

@[expose] public section

/-! # Homotopy components on the original cokernel chain complex
-/
noncomputable section
open CategoryTheory Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- A degree component respecting the original subcomplex descends through
its actual cokernel in the category of chain complexes.
Source: Weibel, An Introduction to Homological Algebra, §1.4. -/
def chainCokernelDegreeDesc {A B : ChainComplex (ModuleCat ℚ) ℕ} (f : A ⟶ B)
    (i j : ℕ) (h : B.X i ⟶ B.X j)
    (hz : f.f i ≫ h ≫ (cokernel.π f).f j = 0) :
    (cokernel f).X i ⟶ (cokernel f).X j :=
  (CokernelCofork.mapIsColimit _ (cokernelIsCokernel f)
    (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) i)).desc
      (CokernelCofork.ofπ (h ≫ (cokernel.π f).f j) hz)

/-- The descended degree component retains its original quotient square.
Source: Weibel, An Introduction to Homological Algebra, §1.4. -/
theorem chainCokernelDegreeDesc_quotient {A B : ChainComplex (ModuleCat ℚ) ℕ}
    (f : A ⟶ B) (i j : ℕ) (h : B.X i ⟶ B.X j)
    (hz : f.f i ≫ h ≫ (cokernel.π f).f j = 0) :
    (cokernel.π f).f i ≫ chainCokernelDegreeDesc f i j h hz = h ≫ (cokernel.π f).f j := by
  exact Cofork.IsColimit.π_desc
    (CokernelCofork.mapIsColimit _ (cokernelIsCokernel f)
      (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) i))
    (t := CokernelCofork.ofπ (h ≫ (cokernel.π f).f j) hz)

end HodgeLean.Foundations.Motives
