module

public import HodgeLean.Foundations.Abdulali.QuaternionCentralizerSimpleProofs

public section

/-! # The quaternionic skew centralizer in rank three has no proper ideal

The complexified skew centralizer of a twelve-dimensional rational quaternion
representation with a compatible alternating form is a form of `so(6)`. The
statement says that its ideals are zero and the whole space. It is written
with submodules of endomorphisms and commutators, so no Lie algebra instance
enters the interface. No other rank is claimed.
-/

open scoped TensorProduct Quaternion

namespace HodgeLean.Foundations.Abdulali

/-- In rational dimension twelve, a subspace of the complexified quaternionic
skew centralizer that is stable under commutators with it is zero or
everything.
Source: Abdulali, Internat. J. Math. 10 (1999), 667–675, §4, p. 673 (the group
is a form of `SO(6)`). The statement on ideals is shown here, from `pel_so6_isSimple_aux`. -/
theorem rational_quaternion_skew_centralizer_ideal
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hdim : Module.finrank ℚ V = 12) (b : ℚ) (hb : b ≠ 0)
    (ρ : ℍ[ℚ, -3, 0, b] →ₐ[ℚ] Module.End ℚ V)
    (E : LinearMap.BilinForm ℚ V) (hAlt : E.IsAlt) (hnd : E.Nondegenerate)
    (hadj : ∀ q z w, E (ρ q z) w = E z (ρ (star q) w))
    (I : Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] V)))
    (hI : I ≤ complexSpan (skewCentralizerOfFamily E
      fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i)))
    (hBracket : ∀ X ∈ complexSpan (skewCentralizerOfFamily E
        fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i)),
      ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ I = complexSpan (skewCentralizerOfFamily E
      fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i)) :=
  QuaternionCentralizerSimpleProofs.rational_quaternion_skew_centralizer_ideal_aux
    hdim b hb ρ E hAlt hnd hadj I hI hBracket

example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hdim : Module.finrank ℚ V = 12) (ρ : ℍ[ℚ, -3, 0, -1] →ₐ[ℚ] Module.End ℚ V)
    (E : LinearMap.BilinForm ℚ V) (hAlt : E.IsAlt) (hnd : E.Nondegenerate)
    (hadj : ∀ q z w, E (ρ q z) w = E z (ρ (star q) w))
    (I : Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] V)))
    (hI : I ≤ complexSpan (skewCentralizerOfFamily E
      fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)))
    (hBracket : ∀ X ∈ complexSpan (skewCentralizerOfFamily E
        fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)),
      ∀ Y ∈ I, X * Y - Y * X ∈ I) (hne : I ≠ ⊥) (Z : Module.End ℚ V)
    (hZ : Z ∈ skewCentralizerOfFamily E
      fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 (-1) i)) :
    Z.baseChange ℂ ∈ I := by
  rw [(rational_quaternion_skew_centralizer_ideal hdim (-1) (by norm_num) ρ E hAlt hnd hadj
    I hI hBracket).resolve_left hne]
  exact Submodule.subset_span ⟨Z, hZ, rfl⟩

#print axioms rational_quaternion_skew_centralizer_ideal

end HodgeLean.Foundations.Abdulali
