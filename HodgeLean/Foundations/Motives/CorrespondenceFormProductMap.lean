module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFormProduct

@[expose] public section

/-! # Algebra maps preserve actual form multiplication
-/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual de Rham map preserves products in their summed degree. -/
theorem deRhamFormProduct_map {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (p q : ℕ)
    (a : Algebra.DeRham.Form ℂ A p) (b : Algebra.DeRham.Form ℂ A q) :
    Algebra.DeRham.map ℂ f (p + q) (deRhamFormProduct A p q a b) =
      deRhamFormProduct B p q (Algebra.DeRham.map ℂ f p a)
        (Algebra.DeRham.map ℂ f q b) := by
  letI := f.toAlgebra
  haveI : IsScalarTower ℂ A B :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  apply Subtype.ext
  exact map_mul (Algebra.DeRham.extAlgMap ℂ A B) (a : Algebra.DeRham.ExtAlg ℂ A) (b : Algebra.DeRham.ExtAlg ℂ A)

end HodgeLean.Foundations.Motives
