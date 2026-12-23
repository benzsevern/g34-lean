module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.UniformHilbertDegreeAssemblyProofs

/-! # Uniform Hilbert twist kernel degree from the field bound

Implication from the uniform field bound. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Step 1 on residue fibres, by applying the uniform field bound to the pulled-back family.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §5,
“Use of m-Regularity” (checked against source). -/
theorem uniformHilbertDegree_residueFibre (n : ℕ) (P : Polynomial ℚ)
    (hfield : UniformHilbertDegreeFieldBound n P) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D, ∀ y : T.left,
        let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
        let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
        let Jy := J.comap (productMap (degreeProjectiveSpace n) fy)
        let py := pullback.snd (degreeProjectiveSpace n).hom Ty.hom
        let qy := hilbertTwistRestriction Jy (projectiveDegreeTwist n d)
        let Fy := (Scheme.Modules.pushforward Jy.subschemeι).obj
          ((Scheme.Modules.pullback Jy.subschemeι).obj
            ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom Ty.hom)).obj
              (projectiveDegreeTwist n d)))
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction py).counit.app (kernel qy)) ∧
        (∀ (K : (pullback (degreeProjectiveSpace n).hom Ty.hom).OrderedAffineCover) (i : ℕ),
          Subsingleton ((toOModulePresheaf (R := T.left.residueField y) py (kernel qy)).HSucc K i) ∧
          Subsingleton ((toOModulePresheaf (R := T.left.residueField y) py Fy).HSucc K i)) ∧
        Module.finrank Γ(Ty.left, ⊤) Γ((Scheme.Modules.pushforward py).obj Fy, ⊤) =
          ⌊P.eval (d : ℚ)⌋₊ :=
  uniformHilbertDegree_residueFibre_aux n P hfield

/-- One degree works for relative generation, positive Čech vanishing and the residue rank.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §5,
“Use of m-Regularity” (checked against source). -/
theorem uniformHilbertTwistKernelDegree_of_fieldBound (n : ℕ) (P : Polynomial ℚ)
    (hfield : UniformHilbertDegreeFieldBound n P) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ∧
        (∀ (K : (pullback (degreeProjectiveSpace n).hom T.hom).OrderedAffineCover) (i : ℕ),
          Subsingleton ((toOModulePresheaf (p ≫ T.left.isoSpec.hom) (kernel q)).HSucc K i) ∧
          Subsingleton ((toOModulePresheaf (p ≫ T.left.isoSpec.hom)
            ((Scheme.Modules.pushforward J.subschemeι).obj
              ((Scheme.Modules.pullback J.subschemeι).obj
                ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
                  (projectiveDegreeTwist n d))))).HSucc K i)) ∧
        ∀ y : T.left, Module.finrank (Γ(Spec (T.left.residueField y), ⊤))
          Γ((Scheme.Modules.pullback (T.left.fromSpecResidueField y)).obj
            ((Scheme.Modules.pushforward p).obj
              ((Scheme.Modules.pushforward J.subschemeι).obj
                ((Scheme.Modules.pullback J.subschemeι).obj
                  ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
                    (projectiveDegreeTwist n d))))), ⊤) = ⌊P.eval (d : ℚ)⌋₊ :=
  uniformHilbertTwistKernelDegree_of_fieldBound_aux n P hfield

example (n : ℕ) (P : Polynomial ℚ) (hfield : UniformHilbertDegreeFieldBound n P) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D, ∀ y : T.left,
        let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
        let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
        let Jy := J.comap (productMap (degreeProjectiveSpace n) fy)
        let py := pullback.snd (degreeProjectiveSpace n).hom Ty.hom
        let qy := hilbertTwistRestriction Jy (projectiveDegreeTwist n d)
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction py).counit.app (kernel qy)) := by
  obtain ⟨D, hD⟩ := uniformHilbertDegree_residueFibre n P hfield
  exact ⟨D, fun T _ _ J hJ d hd y => (hD T J hJ d hd y).1⟩

example (n : ℕ) (P : Polynomial ℚ) (hfield : UniformHilbertDegreeFieldBound n P) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) := by
  obtain ⟨D, hD⟩ := uniformHilbertTwistKernelDegree_of_fieldBound n P hfield
  exact ⟨D, fun T _ _ J hJ d hd => (hD T J hJ d hd).1⟩

#print axioms uniformHilbertDegree_residueFibre
#print axioms uniformHilbertTwistKernelDegree_of_fieldBound

end HodgeLean.Foundations.Library.Hilbert
