module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameScalars
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackLines
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
public import Mathlib.Topology.LocallyConstant.Basic

/-! # The scalar of a line symmetry on its fixed scheme -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles

namespace HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion

/-- The given symmetry acts as a line automorphism after restriction to a fixed scheme.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3
(checked against source). -/
def fixedLineAction {Y T : Scheme} (L : Line Y) (ι : Y ⟶ Y) (j : T ⟶ Y)
    (hj : j ≫ ι = j) (φ : (Scheme.Modules.pullback ι).obj L.module ≅ L.module) :
    (L.pullback j).module ≅ (L.pullback j).module :=
  ((Scheme.Modules.pullbackCongr hj).app L.module).symm ≪≫
    ((Scheme.Modules.pullbackComp j ι).app L.module).symm ≪≫
    (Scheme.Modules.pullback j).mapIso φ

/-- A regular scalar of a normalized inversion on the two-torsion is locally constant
on complex points. The statement applies to any complex scheme carrying such a scalar.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 and
Proposition 4.7.2 (checked against source). -/
theorem regularInvolutionScalar_isLocallyConstant {T : Over (Spec ↧ℂ)}
    (s : Γ(T.left, ⊤)) (hs : ∀ x : ComplexPoint T, (Point.evaluate ⊤ s x) ^ 2 = 1) :
    IsLocallyConstant (fun x : ComplexPoint T ↦ Point.evaluate ⊤ s x) ∧
      ∀ x : ComplexPoint T, Point.evaluate ⊤ s x = 1 ∨ Point.evaluate ⊤ s x = -1 := by
  have hsign (x : ComplexPoint T) := sq_eq_one_iff.mp (hs x)
  let signs : Set ℂ := {1, -1}
  have hfinite : signs.Finite := (Set.finite_singleton (-1 : ℂ)).insert 1
  letI : Finite signs := hfinite.to_subtype
  have hmem (x : ComplexPoint T) : Point.evaluate ⊤ s x ∈ signs := hsign x
  let f (x : ComplexPoint T) : signs := ⟨Point.evaluate ⊤ s x, hmem x⟩
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_continuous f).2
    ((continuous_evaluate_top s).subtype_mk hmem)
  exact ⟨hf.comp Subtype.val, hsign⟩

#print axioms fixedLineAction
#print axioms regularInvolutionScalar_isLocallyConstant

end HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
