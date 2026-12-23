module

public import HodgeLean.Foundations.Parabolic.TupleCoordinatePairing

@[expose] public section

/-! # The descended form under coordinate transport -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Parabolic
variable {K : Type*} [Field K] [StarRing K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

lemma coord_pairing (T U : Fin r → Matrix ι ι K) (P : (Matrix ι ι K)ˣ)
    (hP : ∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i)
    (hp : (List.ofFn T).prod = 1) (H J : Matrix ι ι K)
    (hH : Hᴴ = H) (hi : ∀ i, (T i)ᴴ * H * T i = H)
    (hJ : (P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K) = H)
    (x y : pc_Vpar T) :
    pc_SPar U J (coordEquiv P hP x) (coordEquiv P hP y) = pc_SPar T H x y := by
  induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
      change pc_SPar U J (Submodule.Quotient.mk (coordZ (P : Matrix ι ι K) hP a))
        (Submodule.Quotient.mk (coordZ (P : Matrix ι ι K) hP b)) = _
      rw [pc_SPar_mk U J (coord_product_one P hP hp) (coord_form_hermitian P H J hH hJ)
        (coord_form_invariant P hP H J hi hJ), pc_SPar_mk T H hp hH hi,
        pc_S_eq_invFree U J (coord_product_one P hP hp) (coord_form_invariant P hP H J hi hJ),
        pc_S_eq_invFree T H hp hi]
      exact coord_invFree P hP H J hJ a.1 b.1

end HodgeLean.Foundations.Parabolic
