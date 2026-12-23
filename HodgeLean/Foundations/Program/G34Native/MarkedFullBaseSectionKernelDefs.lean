module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

/-- The lifts to the fibre of commutators of section elements with fibre images.
Source: `HodgeLean.Foundations.Library.Hurwitz.factor_of_range_eq_ker`. -/
def sectionRelators {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (s : C →* B) : Set A :=
  {r | ∃ a b, i r = s b * i a * (s b)⁻¹ * (i a)⁻¹}

example {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (s : C →* B) (r : A) :
    r ∈ sectionRelators i s ↔ ∃ a b, i r = s b * i a * (s b)⁻¹ * (i a)⁻¹ := Iff.rfl

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
