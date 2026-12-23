module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Motives
set_option backward.isDefEq.respectTransparency false

/-- Descend an actual integer-bilinear map through two surjective linear maps that kill the corresponding kernels. -/
def integerBilinearDescendSurjective
    {A B A' B' C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A']
    [AddCommGroup B'] [AddCommGroup C]
    (qA : A →ₗ[ℤ] A') (qB : B →ₗ[ℤ] B')
    (hA : Function.Surjective qA) (hB : Function.Surjective qB)
    (F : A →ₗ[ℤ] B →ₗ[ℤ] C) (hkerA : qA.ker ≤ F.ker) (hkerB : qB.ker ≤ F.flip.ker) :
    A' →ₗ[ℤ] B' →ₗ[ℤ] C :=
  (F.liftQ₂ qA.ker qB.ker hkerA hkerB).compl₁₂
    (qA.quotKerEquivOfSurjective hA).symm.toLinearMap
    (qB.quotKerEquivOfSurjective hB).symm.toLinearMap

end HodgeLean.Foundations.Motives
