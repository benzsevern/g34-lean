module

public import HodgeLean.Foundations.Program.G34Native.PrintedGeometricPrymFamily

@[expose] public section

/-! # Geometric Prym families for covers with the printed local data -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The same primitive factor construction on a base indexed by marked Nielsen tuples.
Source: G34 Proposition 3.1, Lemmas 3.3 and 9.1; `printedCurveFactor_lattice_rank`;
`printedCurveFactor_spectral_count`. -/
def geometricPrymFamilyOfIndexedCovers
    {S : Type} (base : S) (index : S → PrintedCoverIndex)
    (base_index : index base = printedCoverBase)
    (cover : S → GaloisCurveCover PrintedReflectionGroup 20)
    (root_eq : ∀ s, (cover s).root = (index s).tuple) : GeometricPrymFamily PrintedReflectionGroup printedMatrix where
  matrix_injective := printedMatrix_injective
  matrix_range := printedMatrix_range
  S := S
  base := base
  cover := cover
  factor s := printedCurveFactor (cover s)
  representation_mark s := LinearEquiv.refl ℂ (Fin 6 → ℂ)
  representation_action s g v := rfl
  coefficient_fixed s := rfl
  denominator_fixed s := rfl
  quadratic_fixed s := rfl
  base_tuple := by
    rw [root_eq base, base_index]
    exact printedMonodromy_matrix
  nielsen s := by
    rw [root_eq s]
    exact printedComponent_matrix_nielsen (index s).tuple (index s).component
  rank s := printedCurveFactor_lattice_rank (cover s) (by
      rw [root_eq s]
      exact printedComponent_matrix_nielsen (index s).tuple (index s).component)
  negative_count s := printedCurveFactor_spectral_count (cover s)
    (by
      rw [root_eq s]
      exact printedComponent_matrix_nielsen (index s).tuple (index s).component) (-HodgeBlocks.WeilAction.omegaC 3) (Or.inr rfl)
  positive_count s := printedCurveFactor_spectral_count (cover s)
    (by
      rw [root_eq s]
      exact printedComponent_matrix_nielsen (index s).tuple (index s).component) (HodgeBlocks.WeilAction.omegaC 3) (Or.inl rfl)

/-- The same primitive factor construction for any covers with the retained tuple and branches.
Source: G34 Proposition 3.1, Lemmas 3.3 and 9.1; `printedCurveFactor_lattice_rank`;
`printedCurveFactor_spectral_count`. -/
def geometricPrymFamilyOfCovers
    (cover : PrintedCoverIndex → GaloisCurveCover PrintedReflectionGroup 20)
    (marking : ∀ s, (cover s).root = s.tuple ∧ (cover s).branch = s.branch) : GeometricPrymFamily PrintedReflectionGroup printedMatrix :=
  geometricPrymFamilyOfIndexedCovers printedCoverBase id rfl cover (fun s ↦ (marking s).1)

example {S : Type} (base : S) (index : S → PrintedCoverIndex)
    (base_index : index base = printedCoverBase)
    (cover : S → GaloisCurveCover PrintedReflectionGroup 20)
    (root_eq : ∀ s, (cover s).root = (index s).tuple) (s : S) :
    (geometricPrymFamilyOfIndexedCovers base index base_index cover root_eq).cover s =
      cover s :=
  rfl

/-- The general constructor recovers the original family with its original choices.
Source: the definitions of `printedGeometricPrymFamily` and `geometricPrymFamilyOfCovers`. -/
theorem geometricPrymFamilyOfCovers_original :
    geometricPrymFamilyOfCovers printedCover printedCover_marking =
      printedGeometricPrymFamily := rfl

#print axioms geometricPrymFamilyOfCovers
#print axioms geometricPrymFamilyOfCovers_original
end HodgeLean.Foundations.Program.G34Native
