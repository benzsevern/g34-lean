module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcChartAdapter

/-! # The finite Weil model body

Proof-only split of `G34PaperHmwcProofs`: the finite Weil model body is one step through
`weilModel_of_chartObjects` and rests on no proof, so it sits apart from the marked-route bodies.
The statement is unchanged and keeps its full name. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert HodgeLean.Foundations.Library.Families.WeilModuli
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "CSpec" => Spec (CommRingCat.of ℂ)

namespace G34PaperHmwcProofs

/-- W2/W3 at the paper theta type and full level, over the supplied ordinary fine model.
Source: G34 v1.5, §2.1 (checked against source); Lan (2021), Cor. 1.4.1.12 and Rem. 1.4.3.9. -/
theorem exists_finiteWeilModel_aux (n : ℕ) (hn : 3 ≤ n) (M : OrdinaryModel n) :
    Nonempty (WeilModel M) := by
  have hXQ : ∀ U : M.M.affineOpens,
      ∃ X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
          (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) Γ(M.M, U),
        (M.pt Γ(M.M, U) (U.2.fromSpec ≫ M.πM) X).1 = U.2.fromSpec := fun U => by
    obtain ⟨X, hX⟩ := M.fine.pt_surjective Γ(M.M, U) (U.2.fromSpec ≫ M.πM) ⟨U.2.fromSpec, rfl⟩
    exact ⟨X, by rw [hX]⟩
  choose XQ hXQ using hXQ
  obtain ⟨K, -⟩ := weilModel_of_chartObjects hn M (fun U => (XQ U).val) (fun U => (XQ U).prop) hXQ
  exact ⟨K⟩

end G34PaperHmwcProofs

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.exists_finiteWeilModel_aux
