module

public import HodgeLean.Foundations.Library.Analytic.AnalytificationChow3Product
public import HodgeLean.Foundations.ChowCorrespondenceGraph

@[expose] public section

/-! # Resolution geometry in codimension zero
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Every codimension-zero point of a smooth integral projective variety
has the identity resolution of its reduced component. -/
theorem prime_resolution_exists_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (z : X.left) (hz : Order.coheight z = 0) :
    ∃ (R : Over (Spec ↧ℂ)) (hRI : IsIntegral R.left)
      (hRS : Smooth R.hom) (hRP : IsProjective R.hom),
      letI := hRI
      letI := hRS
      letI := hRP
      ∃ (d : ℕ) (f : R ⟶ X)
        (r : R.left ⟶ (ccm3_primeIdeal X.left z).subscheme),
        IsProjective r ∧
        r ≫ (ccm3_primeIdeal X.left z).subschemeι = f.left ∧
        (∃ U : (ccm3_primeIdeal X.left z).subscheme.Opens,
          Dense (U : Set (ccm3_primeIdeal X.left z).subscheme) ∧ IsIso (r ∣_ U)) ∧
        TopologicalSpace.dim R.left = d ∧
        d + 0 = TopologicalSpace.dim X.left ∧ 0 ≤ TopologicalSpace.dim X.left := by
  obtain rfl := eq_genericPoint_of_coheight_zero z hz
  let I := ccm3_primeIdeal X.left (genericPoint X.left)
  letI : IsIso I.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot I).mpr
    (a2g_primeIdeal_genericPoint_eq_bot X.left)
  let r := inv I.subschemeι
  have hr : IsProjective r := by
    letI : IsProjective (𝟙 I.subscheme) := Analytic.AnalytificationChow3_isProjective_id I.subscheme
    simpa only [Category.comp_id] using
      Analytic.AnalytificationChow_isProjective_comp_of_isClosedImmersion r (𝟙 I.subscheme)
  exact ⟨X, inferInstance, inferInstance, inferInstance, TopologicalSpace.dim X.left,
    𝟙 X, r, hr, IsIso.inv_hom_id _, ⟨⊤, dense_univ, inferInstance⟩,
    rfl, Nat.add_zero _, Nat.zero_le _⟩

#print axioms prime_resolution_exists_zero
end HodgeLean.Foundations.Motives
