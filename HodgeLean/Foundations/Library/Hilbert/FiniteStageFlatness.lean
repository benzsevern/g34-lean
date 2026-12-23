module

public import HodgeLean.Foundations.Library.Hilbert.FiniteStageFlatnessProofs

/-! # Flatness of the test-base tensor product gives flatness over a finitely generated coefficient subalgebra. -/

@[expose] public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

/-- Flatness of the test-base tensor product gives flatness over a finitely generated coefficient subalgebra.
Source: Stacks Project (2026), Lemma 32.8.7 (Tag 04AI) and Lemma 10.168.1(3) (Tag 02JO), checked against source. -/
theorem exists_fg_subalgebra_flat_tensorProduct
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [IsNoetherianRing R]
    [Algebra.FinitePresentation R B] [Module.Flat A (A ⊗[R] B)] :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧ Module.Flat A₀ (A₀ ⊗[R] B) :=
  FiniteStageFlatnessProofs.exists_fg_subalgebra_flat_tensorProduct_aux (R := R) (A := A) (B := B)

#print axioms exists_fg_subalgebra_flat_tensorProduct

/-- The local flatness criterion for a proper ideal in a Noetherian local
base, with the first obstruction expressed by tensoring the ideal inclusion.
Source: Stacks Project (2026), Lemma 10.99.10 (Tag 00ML) and Remark 10.75.9,
checked against source. -/
theorem flat_of_ideal_rTensor_injective_of_quotient_flat
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] (I : Ideal R) (hI : I ≠ ⊤)
    (hinj : Function.Injective (I.subtype.rTensor S)) :
    let J := I.map (algebraMap R S)
    letI : Algebra (R ⧸ I) (S ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    Module.Flat (R ⧸ I) (S ⧸ J) → Module.Flat R S :=
  FiniteStageFlatnessProofs.flat_of_ideal_rTensor_injective_of_quotient_flat_aux I hI hinj

#print axioms flat_of_ideal_rTensor_injective_of_quotient_flat

end HodgeLean.Foundations.Library.Hilbert
