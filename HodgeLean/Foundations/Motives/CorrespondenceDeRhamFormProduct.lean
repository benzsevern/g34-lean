module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFormProductDegree

@[expose] public section

/-! # The actual bilinear product of algebraic de Rham forms
-/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Multiplication of actual algebraic de Rham forms as a bilinear map over their function algebra. -/
def deRhamFormProduct (A : Type) [CommRing A] [Algebra ℂ A] (p q : ℕ) :
    Algebra.DeRham.Form ℂ A p →ₗ[A]
      Algebra.DeRham.Form ℂ A q →ₗ[A] Algebra.DeRham.Form ℂ A (p + q) where
  toFun a :=
    { toFun b := ⟨(a : Algebra.DeRham.ExtAlg ℂ A) * b, deRhamForm_mul_mem a b⟩
      map_add' b c := Subtype.ext (mul_add (a : Algebra.DeRham.ExtAlg ℂ A) b c)
      map_smul' c b := Subtype.ext (mul_smul_comm c (a : Algebra.DeRham.ExtAlg ℂ A) b) }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    exact Subtype.ext (add_mul (a : Algebra.DeRham.ExtAlg ℂ A) b c)
  map_smul' c a := by
    apply LinearMap.ext
    intro b
    exact Subtype.ext (smul_mul_assoc c (a : Algebra.DeRham.ExtAlg ℂ A) b)

end HodgeLean.Foundations.Motives
