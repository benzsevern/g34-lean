module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerBilinearDescent

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Motives
set_option backward.isDefEq.respectTransparency false

/-- The descended actual bilinear map evaluates to the original bilinear map on quotient images. -/
theorem integerBilinearDescendSurjective_apply
    {A B A' B' C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A']
    [AddCommGroup B'] [AddCommGroup C]
    (qA : A →ₗ[ℤ] A') (qB : B →ₗ[ℤ] B')
    (hA : Function.Surjective qA) (hB : Function.Surjective qB)
    (F : A →ₗ[ℤ] B →ₗ[ℤ] C) (hkerA : qA.ker ≤ F.ker) (hkerB : qB.ker ≤ F.flip.ker)
    (a : A) (b : B) :
    integerBilinearDescendSurjective qA qB hA hB F hkerA hkerB (qA a) (qB b) = F a b := by
  simp [integerBilinearDescendSurjective]

end HodgeLean.Foundations.Motives
