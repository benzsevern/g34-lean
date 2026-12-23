module

public import HodgeLean.Foundations.Program.G34Native.PrintedSpectralCounts
public import HodgeLean.Foundations.Program.G34Native.GeometricPrymFamily

@[expose] public section

/-! # The geometric Prym family on the printed marked Hurwitz component -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The geometric family constructed from the retained marked covers and their fixed integral
primitive numerator. Each fibre is the saturated primitive factor of its own cover's Jacobian,
with its original intersection form and the fixed quadratic group-ring action.
Source: G34 v1.5, Proposition 3.1, Definition 3.2, Lemmas 3.3 and 9.1, Appendix A;
Serre, Linear Representations of Finite Groups, §§2.6, 6;
Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1–12.2. -/
def printedGeometricPrymFamily : GeometricPrymFamily PrintedReflectionGroup printedMatrix where
  matrix_injective := printedMatrix_injective
  matrix_range := printedMatrix_range
  S := PrintedCoverIndex
  base := printedCoverBase
  cover := printedCover
  factor s := printedCurveFactor (printedCover s)
  representation_mark s := LinearEquiv.refl ℂ (Fin 6 → ℂ)
  representation_action s g v := rfl
  coefficient_fixed s := rfl
  denominator_fixed s := rfl
  quadratic_fixed s := rfl
  base_tuple := printedCover_base_tuple
  nielsen := printedCover_matrix_nielsen
  rank s := printedCurveFactor_lattice_rank (printedCover s) (printedCover_matrix_nielsen s)
  negative_count s := printedCurveFactor_spectral_count (printedCover s)
    (printedCover_matrix_nielsen s) (-HodgeBlocks.WeilAction.omegaC 3) (Or.inr rfl)
  positive_count s := printedCurveFactor_spectral_count (printedCover s)
    (printedCover_matrix_nielsen s) (HodgeBlocks.WeilAction.omegaC 3) (Or.inl rfl)

/-- The printed faithful finite-group realization has an actual geometric Prym family.
Source: G34 v1.5, Proposition 3.1, Lemmas 3.3 and 9.1, Appendix A;
Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10; Birkenhake–Lange, Ch. 12. -/
theorem printed_geometric_prym_family_exists :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (matrix : G →* Matrix (Fin 6) (Fin 6) ℂ), Nonempty (GeometricPrymFamily G matrix) :=
  ⟨PrintedReflectionGroup, inferInstance, inferInstance, printedMatrix, ⟨printedGeometricPrymFamily⟩⟩

#print axioms printedGeometricPrymFamily
#print axioms printed_geometric_prym_family_exists
end HodgeLean.Foundations.Program.G34Native
