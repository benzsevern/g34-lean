module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPairRelations
public import HodgeLean.Foundations.Program.G34Native.PeripheralCoxeterPermutationKernel

@[expose] public section

/-! # Adjacent involutions in the actual Hurwitz square quotient -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The positive retained generator at a natural index, or the identity beyond the range. -/
def peripheralHurwitzCoxeterGenerator (n i : ℕ) :
    peripheralHurwitzPairGroup n ⧸ peripheralHurwitzSquares n :=
  if hi : i + 1 < n then
    QuotientGroup.mk' (peripheralHurwitzSquares n)
      (peripheralHurwitzPairLetter (peripheralHurwitzPositiveLetter i hi))
  else 1

/-- Every retained positive generator is an involution in the actual square quotient. -/
theorem peripheral_hurwitz_coxeter_square {n i : ℕ} (hi : i < n - 1) :
    peripheralHurwitzCoxeterGenerator n i * peripheralHurwitzCoxeterGenerator n i = 1 := by
  simp only [peripheralHurwitzCoxeterGenerator, dif_pos (by omega : i + 1 < n)]
  exact peripheral_hurwitz_square_quotient_involution _

/-- Every retained quotient generator has its literal adjacent-swap permutation. -/
theorem peripheral_hurwitz_coxeter_permutation {n i : ℕ} (hi : i < n - 1) :
    peripheralHurwitzSquarePermutation n (peripheralHurwitzCoxeterGenerator n i) =
      Equiv.swap i (i + 1) := by
  simp only [peripheralHurwitzCoxeterGenerator, dif_pos (by omega : i + 1 < n)]
  rfl

/-- The actual quotient generators retain the adjacent braid relation. -/
theorem peripheral_hurwitz_coxeter_braid {n i : ℕ} (hi : i + 1 < n - 1) :
    peripheralHurwitzCoxeterGenerator n (i + 1) * peripheralHurwitzCoxeterGenerator n i *
      peripheralHurwitzCoxeterGenerator n (i + 1) =
    peripheralHurwitzCoxeterGenerator n i * peripheralHurwitzCoxeterGenerator n (i + 1) *
      peripheralHurwitzCoxeterGenerator n i := by
  simp only [peripheralHurwitzCoxeterGenerator, dif_pos (by omega : i + 1 < n),
    dif_pos (by omega : i + 1 + 1 < n)]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  exact peripheral_hurwitz_pair_braid i (by omega)

/-- The actual quotient generators retain distant commutation. -/
theorem peripheral_hurwitz_coxeter_distant {n i j : ℕ}
    (hi : i < n - 1) (hj : j < n - 1) (hij : i + 1 < j) :
    Commute (peripheralHurwitzCoxeterGenerator n i) (peripheralHurwitzCoxeterGenerator n j) := by
  simp only [peripheralHurwitzCoxeterGenerator, dif_pos (by omega : i + 1 < n),
    dif_pos (by omega : j + 1 < n)]
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  exact peripheral_hurwitz_pair_distant i j (by omega) (by omega) hij

/-- Sign reversal is the actual inverse already inside the generated pair group. -/
theorem peripheral_hurwitz_pair_letter_reverse {n : ℕ} (e : PeripheralHurwitzLetter n) :
    peripheralHurwitzPairLetter e.reverse = (peripheralHurwitzPairLetter e)⁻¹ := by
  apply Subtype.ext
  exact peripheral_hurwitz_pair_reverse e

/-- Both signs of every signed letter retain the same quotient generator. -/
theorem peripheral_hurwitz_quotient_letter {n : ℕ} (e : PeripheralHurwitzLetter n) :
    QuotientGroup.mk' (peripheralHurwitzSquares n) (peripheralHurwitzPairLetter e) =
      peripheralHurwitzCoxeterGenerator n e.left.val := by
  rcases e with ⟨⟨l, hl⟩, ⟨r, hr⟩, hadj, negative⟩
  dsimp at hadj
  subst r
  cases negative
  · simp only [peripheralHurwitzCoxeterGenerator, dif_pos hr]
    rfl
  · let e : PeripheralHurwitzLetter n := peripheralHurwitzPositiveLetter l hr
    change QuotientGroup.mk' (peripheralHurwitzSquares n) (peripheralHurwitzPairLetter e.reverse) = _
    rw [peripheral_hurwitz_pair_letter_reverse, map_inv]
    change ((QuotientGroup.mk' (peripheralHurwitzSquares n))
      (peripheralHurwitzPairLetter e))⁻¹ = peripheralHurwitzCoxeterGenerator n l
    have hq : QuotientGroup.mk' (peripheralHurwitzSquares n) (peripheralHurwitzPairLetter e) =
        peripheralHurwitzCoxeterGenerator n l := by
      simp only [peripheralHurwitzCoxeterGenerator, dif_pos hr]
      rfl
    rw [hq]
    have hs := peripheral_hurwitz_coxeter_square (by omega : l < n - 1)
    calc
      _ = (peripheralHurwitzCoxeterGenerator n l)⁻¹ *
          (peripheralHurwitzCoxeterGenerator n l * peripheralHurwitzCoxeterGenerator n l) := by
            rw [hs, mul_one]
      _ = _ := by group

end HodgeLean.Foundations.Program.G34Native
