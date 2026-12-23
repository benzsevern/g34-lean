module

public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionFinite
public import HodgeLean.Foundations.Program.G34Native.PrintedMonodromy
public import HodgeLean.Foundations.Program.G34Native.PrintedComponentMarking

@[expose] public section

/-! # Marked sphere covers on the printed tuple component

The index retains the tuple component and all ordered distinct branch configurations.
The construction selects individual B4 surfaces, without asserting an analytic total space.
-/
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The tuple component of the printed G34 root, with ordered sphere branch configurations.
Source: G34 v1.5, Section 9; Völklein, Groups as Galois Groups, Ch. 10. -/
abbrev PrintedCoverIndex := NielsenCoverIndex printedMonodromy

/-- A specified branch configuration and the printed based tuple.
Source: G34 v1.5, Section 9; branch positions are arbitrary distinct ordered points. -/
def printedCoverBase : PrintedCoverIndex where
  tuple := printedMonodromy
  component := Relation.EqvGen.refl _
  branch j := ((j.val : ℂ) : OnePoint ℂ)
  presentation := none
  distinct := by
    intro i j h
    apply Fin.ext
    exact_mod_cast OnePoint.coe_injective h

/-- The cover selected at the retained component point and branch configuration.
Source: Forster, Theorem 8.4; B4 Riemann existence and `printedMonodromy_nielsen`. -/
def printedCover (s : PrintedCoverIndex) : GaloisCurveCover PrintedReflectionGroup 20 :=
  s.cover (by omega) printedMonodromy_nielsen printedMonodromy_nontrivial

/-- Both markings belong to the same selected cover.
Source: `NielsenCoverIndex.cover_marking`. -/
theorem printedCover_marking (s : PrintedCoverIndex) :
    (printedCover s).root = s.tuple ∧ (printedCover s).branch = s.branch :=
  s.cover_marking (by omega) printedMonodromy_nielsen printedMonodromy_nontrivial

/-- The matrix Nielsen condition holds on each retained cover.
Source: G34 v1.5, Section 9; `printedComponent_matrix_nielsen`. -/
theorem printedCover_matrix_nielsen (s : PrintedCoverIndex) :
    g34h_Nielsen (fun j ↦ printedMatrix ((printedCover s).root j)) := by
  rw [(printedCover_marking s).1]
  exact printedComponent_matrix_nielsen s.tuple s.component

/-- The base cover carries literally the twenty reflection matrices.
Source: G34 v1.5, Section 9 and Appendix A. -/
theorem printedCover_base_tuple :
    (fun j ↦ printedMatrix ((printedCover printedCoverBase).root j)) =
      g34h_tuple skelg34_omega := by
  rw [(printedCover_marking printedCoverBase).1]
  exact printedMonodromy_matrix

/-- Every tuple in the printed component and every distinct configuration has its marked cover.
Source: Forster, Theorem 8.4; the parameterization `NielsenCoverIndex`. -/
theorem printedCover_coverage (g : Fin 20 → PrintedReflectionGroup)
    (hg : b4_SameComponent printedMonodromy g)
    (b : Fin 20 → OnePoint ℂ) (hb : Function.Injective b) :
    ∃ s : PrintedCoverIndex, (printedCover s).root = g ∧ (printedCover s).branch = b := by
  exact ⟨⟨g, hg, b, hb, none⟩, printedCover_marking _⟩

#print axioms printedCover_marking
#print axioms printedCover_base_tuple
#print axioms printedCover_coverage
end HodgeLean.Foundations.Program.G34Native
