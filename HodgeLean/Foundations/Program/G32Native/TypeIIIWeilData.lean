module

public import HodgeLean.Foundations.Program.G32Native.TypeIIIWeilDataProofs

public section

/-! # Weil data of a polarized type III sixfold

A positively polarized abelian sixfold whose rational endomorphism algebra is
the definite quaternion algebra `(−3, b)` carries the diagonal presentation used
by `typeIII_lemma81`. The generator of square `−3` gives an action of Weil type
with skew Rosati adjoint, and the Rosati involution on the quaternion algebra is
conjugation. The statement is an implication from `TypeIIIPolarizedSixfold`.
It makes no algebraicity statement and has no Hodge group input.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native

namespace HodgeLean.Foundations.Program.GeneralTypeIII

variable {A : Over (Spec ↧ℂ)} [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] {pol : HQ A 2}

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

/-- C2: a type III action with a positive polarization gives the presentation taken
by `typeIII_lemma81`, on the same polarization. Its Weil operator is the given
quaternion generator, it has Weil type in dimension six with skew Rosati adjoint,
and the polarization form is adjoint to quaternion conjugation. The last two
clauses are the `heisenstein` and `hadj` inputs of `generalPELMember_of_isometries`.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, proof, TeX line 637;
Abdulali, Internat. J. Math. 10 (1999), §4. -/
theorem typeIII_weil_data (G : TypeIIIPolarizedSixfold A pol) :
    ∃ Q : TypeIIISixfoldData A pol,
      Q.b = G.b ∧
      (typeIIIWeilAction Q).J =
        (abelianEnd0Action A (G.endomorphisms ⟨0, 1, 0, 0⟩)).unop ∧
      ∃ h : SixfoldData A (typeIIIWeilAction Q) pol, ∀ d x y,
        polarizationForm (torusCohomology_cupProductOf A) h.nondegenerate
          ((abelianEnd0Action A (G.endomorphisms d)).unop x) y =
        polarizationForm (torusCohomology_cupProductOf A) h.nondegenerate x
          ((abelianEnd0Action A (G.endomorphisms (star d))).unop y) :=
  typeIII_weil_data_aux G

/-- The presentation of the given sixfold has Weil type. -/
example (G : TypeIIIPolarizedSixfold A pol) :
    ∃ Q : TypeIIISixfoldData A pol, Q.b = G.b ∧ (typeIIIWeilAction Q).IsWeilType := by
  obtain ⟨Q, hb, -, h, -⟩ := typeIII_weil_data G
  exact ⟨Q, hb, h.isWeilType⟩

#print axioms typeIII_weil_data

end HodgeLean.Foundations.Program.GeneralTypeIII
