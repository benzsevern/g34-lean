module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPureSquareKernel
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzNormalSquareWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWordEquiv
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPermutation
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzRelations

@[expose] public section

/-! # Retained square factors in the pure Hurwitz kernel -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An identity-permutation Hurwitz word is a finite product of squares conjugated
by actual signed Hurwitz words, retaining equality of the entire automorphism.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, generators for the
pure braid group, together with the adjacent braid presentation. -/
theorem peripheral_hurwitz_pure_square_factorization_aux {n : ℕ} (hn : 2 ≤ n)
    (w : List (PeripheralHurwitzLetter n))
    (hp : peripheralHurwitzPermutation w = Equiv.refl _) :
    ∃ f : List (List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n),
      peripheralHurwitzWordEquiv w =
        (f.map (fun (p : List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n) =>
          peripheralHurwitzWordEquiv p.1 * p.2.equiv * p.2.equiv *
            (peripheralHurwitzWordEquiv p.1)⁻¹)).prod := by
  obtain ⟨f, hf⟩ := peripheral_hurwitz_normal_square_words
    ((w.map peripheralHurwitzPairLetter).prod) (peripheral_hurwitz_pure_square_kernel w hp)
  refine ⟨f, ?_⟩
  rw [peripheral_hurwitz_pair_group_prod] at hf
  have hfst := congrArg Prod.fst hf
  rw [peripheral_hurwitz_pair_word_fst] at hfst
  rw [← hfst]
  clear hfst hf
  induction f with
  | nil => rfl
  | cons p f ih =>
      simp only [List.map_cons, List.prod_cons, Prod.fst_mul, ih,
        peripheralHurwitzPairSquareFactor, Prod.fst_inv,
        peripheral_hurwitz_pair_word_fst, peripheralHurwitzPair]

end HodgeLean.Foundations.Program.G34Native
