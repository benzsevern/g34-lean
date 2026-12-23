module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerDefs

import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerValues
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerChart

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
  (ClosedImmersionEulerPolynomial ProjectiveFibreEulerOnSpec)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerProofs

theorem projectiveFibreEuler_fieldPolynomial_aux (hE : ClosedImmersionEulerPolynomial.{0})
    (n : ℕ) {S : Over (Spec ↧ℂ)} (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      (∀ d : ℕ, ∃ χ : ℤ, (χ : ℚ) = P.eval (d : ℚ) ∧ projectiveFibreEulerValue n I K t d χ) ∧
      projectiveFibreSectionsMatch n I K t P :=
  ProjectiveFibreEulerField.fieldPolynomial hE n I K t

#print axioms projectiveFibreEuler_fieldPolynomial_aux

theorem projectiveFibreEuler_affineChart_aux (hE : ProjectiveFibreEulerOnSpec.{0})
    (n d : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (W : S.left.Opens) (hW : IsAffineOpen W) :
    ∃ χ : W → ℤ, IsLocallyConstant χ ∧ ∀ x : W,
      projectiveFibreEulerValue n I (S.left.residueField x.1)
        (Over.homMk (S.left.fromSpecResidueField x.1) rfl :
          Over.mk (S.left.fromSpecResidueField x.1 ≫ S.hom) ⟶ S) d (χ x) :=
  ProjectiveFibreEulerChart.affineChart n d S I hflat W hW

#print axioms projectiveFibreEuler_affineChart_aux

theorem projectiveFibreEuler_locallyConstant_aux (hE : ProjectiveFibreEulerOnSpec.{0})
    (n d : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ χ : S.left → ℤ, IsLocallyConstant χ ∧ ∀ x : S.left,
      projectiveFibreEulerValue n I (S.left.residueField x)
        (Over.homMk (S.left.fromSpecResidueField x) rfl :
          Over.mk (S.left.fromSpecResidueField x ≫ S.hom) ⟶ S) d (χ x) :=
  by
    have hex : ∀ x : S.left, ∃ c : ℤ, projectiveFibreEulerValue n I (S.left.residueField x)
        (Over.homMk (S.left.fromSpecResidueField x) rfl :
          Over.mk (S.left.fromSpecResidueField x ≫ S.hom) ⟶ S) d c := by
      intro x
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
        S.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      let W : S.left.Opens := W
      obtain ⟨χW, -, hχW⟩ := projectiveFibreEuler_affineChart_aux hE n d S I hflat W hW
      exact ⟨χW ⟨x, hxW⟩, hχW ⟨x, hxW⟩⟩
    choose χ hχ using hex
    refine ⟨χ, ?_, hχ⟩
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      S.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let W : S.left.Opens := W
    obtain ⟨χW, hχWlc, hχW⟩ := projectiveFibreEuler_affineChart_aux hE n d S I hflat W hW
    refine ⟨Subtype.val '' {z : W | χW z = χW ⟨x, hxW⟩},
      W.isOpen.isOpenMap_subtype_val _ (hχWlc.isOpen_fiber _), ⟨⟨x, hxW⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : χW z = χW ⟨x, hxW⟩ := hz
    calc χ z.1 = χW z :=
          ProjectiveFibreEulerValues.projectiveFibreEulerValue_unique n I _ _ d (hχ z.1) (hχW z)
      _ = χW ⟨x, hxW⟩ := hz'
      _ = χ x := (ProjectiveFibreEulerValues.projectiveFibreEulerValue_unique n I _ _ d
          (hχ x) (hχW ⟨x, hxW⟩)).symm

#print axioms projectiveFibreEuler_locallyConstant_aux

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerProofs
