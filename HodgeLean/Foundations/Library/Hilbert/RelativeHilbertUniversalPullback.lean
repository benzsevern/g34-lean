module

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Program.G34Native.RelativeHilbertRepresentative

/-- A map over the base pulls the universal ideal back to a flat family with the same
fixed geometric Hilbert polynomial.
Source: G34 v1.5, §6, proof of Lemma 6.1 (lem:locus), TeX lines 357 and 359, for the
use of the universal family (checked against source). -/
theorem isRelativeHilbertFamily_universal_comap {S X : Scheme.{0}} {f : X ⟶ S}
    {twist : ℕ → X.Modules} {P : Polynomial ℚ} (H : RelativeHilbertRepresentative f twist P)
    {T : Over S} (g : T ⟶ H.space) :
    IsRelativeHilbertFamily f T.hom twist P
      (H.universal.comap (pullback.map f T.hom f H.space.hom (𝟙 X) g.left (𝟙 S)
        (by simp) (by simp only [Category.comp_id, Over.w]))) :=
  ((H.represents T).2 _).2 ⟨g, rfl⟩

#print axioms isRelativeHilbertFamily_universal_comap

end HodgeLean.Foundations.Program.G34Native.RelativeHilbertRepresentative
