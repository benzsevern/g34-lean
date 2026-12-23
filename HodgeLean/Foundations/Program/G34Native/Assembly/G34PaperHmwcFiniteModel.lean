module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFiniteModelProofs

/-! # The finite Weil model over the ordinary fine model

Split from `G34PaperHmwc`; the statement is unchanged. G34 v1.5, §2.1 (TeX line 150).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert HodgeLean.Foundations.Library.Families.WeilModuli
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

/-- W2/W3 at the paper theta type and full level, over the supplied ordinary fine model.
Source: G34 v1.5, §2.1 (checked against source); Lan (2021), Cor. 1.4.1.12 and Rem. 1.4.3.9. -/
theorem exists_finiteWeilModel (n : ℕ) (hn : 3 ≤ n) (M : OrdinaryModel n) :
    Nonempty (WeilModel M) :=
  G34PaperHmwcProofs.exists_finiteWeilModel_aux n hn M

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.exists_finiteWeilModel
