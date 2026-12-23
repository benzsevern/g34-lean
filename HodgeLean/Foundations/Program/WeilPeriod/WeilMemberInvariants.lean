module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberSignature
public import HodgeLean.Foundations.HermitianClassC6

@[expose] public section

/-! Rank, inertia and determinant of the geometric Hermitian space in every dimension. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open HodgeLean.Foundations.HermitianForm HodgeLean.Foundations.HermitianClass
namespace HodgeLean.Foundations.Program

/-- The rational cohomology has quadratic-field rank `2n`.
Source: van Geemen, LNM 1594, §5.2; the dimension of degree-one abelian cohomology. -/
theorem weil_member_rank {n : ℕ} (P : wtr_Variety n) (hP : wtr_PolarizedWeil n P) :
    Module.finrank (QuadraticAlgebra ℚ (-3) 0) (b60c_V P) = 2 * n := by
  let hT := torusCohomology_cupProductOf P.X
  letI := hT.finite
  have hQ : Module.finrank ℚ (HQ P.X 1) = 4 * n := by
    simpa only [hP.dim_eq, ← Nat.mul_assoc, show 2 * 2 = 4 from rfl] using hT.finrank_eq
  have hK : 2 * Module.finrank (QuadraticAlgebra ℚ (-3) 0) (b60c_V P) =
      Module.finrank ℚ (HQ P.X 1) := by
    simpa [b60c_V] using WeilHermitian.finrank_withJ (b60c_J P)
  omega

/-- Membership supplies precisely the determinant class used in Hermitian classification.
Source: van Geemen, LNM 1594, §§5.2–5.4; the definitions of `wtr_disc` and `detClass`. -/
theorem weil_member_determinant {n : ℕ}
    {δ : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)}
    (P : wtr_Variety n) (hP : wtr_IsMember n δ P) :
    detClass (weil_member_hermitian P hP.polarized)
      (WeilHermitian.isSymm_weilHermitian
        (isAlt_polarizationForm (torusCohomology_cupProductOf P.X) hP.polarized.nondegenerate))
      (WeilHermitian.nondegenerate_weilHermitian
        (nondegenerate_polarizationForm (torusCohomology_cupProductOf P.X)
          hP.polarized.nondegenerate)) = δ := by
  simpa [wtr_disc, weilDatumClass, WeilHermitian.weilDetClass,
    weil_member_hermitian, b60c_J] using hP.disc_eq

/-- Diagonalize the member's Hermitian space while retaining its balanced inertia and
its specified determinant class. This does not identify two spaces of the same invariants.
Source: Hermitian Gram–Schmidt; van Geemen, LNM 1594, §§5.2–5.4. -/
theorem weil_member_diagonal_invariants {n : ℕ}
    {δ : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)}
    (P : wtr_Variety n) (hP : wtr_IsMember n δ P) :
    ∃ d : Fin (2 * n) → ℚ, ∃ hd : ∀ i, d i ≠ 0,
      ∃ e : b60c_V P ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
        (Fin (2 * n) → QuadraticAlgebra ℚ (-3) 0),
        (∀ x y, diagForm d (e x) (e y) = weil_member_hermitian P hP.polarized x y) ∧
        ({i | 0 < d i}.ncard, {i | d i < 0}.ncard) = (n, n) ∧
        detClass (diagForm (a := -3) (b := 0) d)
          (diagForm_isSymm d) (diagForm_nondegenerate hd) = δ := by
  let hT := torusCohomology_cupProductOf P.X
  letI := hT.finite
  let H := weil_member_hermitian P hP.polarized
  have hh : H.IsSymm := WeilHermitian.isSymm_weilHermitian
    (isAlt_polarizationForm hT hP.polarized.nondegenerate)
  have hn : H.Nondegenerate := WeilHermitian.nondegenerate_weilHermitian
    (nondegenerate_polarizationForm hT hP.polarized.nondegenerate)
  have hdiag := hermClass_diagonalize (b60c_V P) H hh hn
  rw [weil_member_rank P hP.polarized] at hdiag
  obtain ⟨d, hd, e, he⟩ := hdiag
  refine ⟨d, hd, e, he, ?_, ?_⟩
  · have hs := hermSignature_eq_of_equiv (b60c_V P) _ H (diagForm d) e he
    rw [hermSignature_diagForm (by norm_num)] at hs
    exact hs.symm.trans (weil_member_signature P hP.polarized)
  · have hdet := detClass_eq_of_equiv (b60c_V P) _ H (diagForm d) hh hn
      (diagForm_isSymm d) (diagForm_nondegenerate hd) e he
    exact hdet.symm.trans (weil_member_determinant P hP)

#print axioms weil_member_rank
#print axioms weil_member_determinant
#print axioms weil_member_diagonal_invariants

end HodgeLean.Foundations.Program
