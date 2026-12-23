module

public import HodgeLean.Adapters.IntersectionProductSerreVanishing

@[expose] public section

/-! # Diagonal cone coefficient: `Tor` against a quotient by a regular sequence

If `x₁, …, xₖ` is weakly regular on the ring and on a module `M`, then
`Tor_i(R ⧸ (x₁, …, xₖ), M) = 0` for `i > 0`: the Koszul complex of `x` resolves `R ⧸ (x)` and stays
acyclic after tensoring with `M`. The proof peels off the last element with the long exact sequence
of `0 → Q → Q → Q ⧸ y Q → 0`, where the connecting map into `Tor_0(Q, M) = M ⧸ (x) M` is cut off by
the regularity of `y` on `M ⧸ (x) M`.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section
namespace HodgeLean.Adapters
universe u

section koszul
variable {R : Type u} [CommRing R]

/-- For `y` regular on `X`: if `Tor_{n+1}(X, N) = 0` and `y` is injective on `Tor_n(X, N)`, then
`Tor_{n+1}(X ⧸ y X, N) = 0`. -/
theorem a3b3_isZero_tor_quot_of_inj (X N : ModuleCat.{u} R) (y : R) (hy : IsSMulRegular X y)
    (n : ℕ) (h₂ : IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj X).obj N))
    (hinj : ∀ t : (a3c_tensC X (ProjectiveResolution.of N).complex).homology n, y • t = 0 → t = 0) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj (ModuleCat.of R (QuotSMulTop y X))).obj N) := by
  let Q := ProjectiveResolution.of N
  let S := X.smulShortComplex y
  have hS : S.ShortExact := hy.smulShortComplex_shortExact
  have hses := a3c_sesC_shortExact S hS Q.complex Q.projective
  have e1 := hses.homology_exact₁ (n + 1) n (by simp)
  have e3 := hses.homology_exact₃ (n + 1) n (by simp)
  have key : HomologicalComplex.homologyMap (a3c_tensMap S.f Q.complex) n =
      y • 𝟙 ((a3c_tensC X Q.complex).homology n) :=
    a3c_homologyMap_tensMap_smul X y Q.complex n
  have hinj' : ∀ t : (a3c_sesC S Q.complex).X₁.homology n, y • t = 0 → t = 0 := hinj
  have hmono : Mono (HomologicalComplex.homologyMap (a3c_sesC S Q.complex).f n) := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    erw [key] at hab
    change y • a = y • b at hab
    exact sub_eq_zero.1 (hinj' (a - b) (by rw [smul_sub]; exact sub_eq_zero.2 hab))
  have hδ : hses.δ (n + 1) n (by simp) = 0 := by
    have := hses.δ_comp (n + 1) n (by simp)
    exact (cancel_mono (HomologicalComplex.homologyMap (a3c_sesC S Q.complex).f n)).1
      (by rw [zero_comp]; exact this)
  have hepi := e3.epi_f hδ
  have h₂' : IsZero ((a3c_tensC X Q.complex).homology (n + 1)) :=
    h₂.of_iso (a3c_torIso X N Q (n + 1)).symm
  exact (IsZero.of_epi (HomologicalComplex.homologyMap (a3c_sesC S Q.complex).g (n + 1))
    h₂').of_iso (a3c_torIso _ N Q (n + 1))

/-- Regularity of an element transfers along a linear equivalence. -/
theorem a3b3_isSMulRegular_of_equiv {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (e : M ≃ₗ[R] M') (y : R) (h : IsSMulRegular M' y) : IsSMulRegular M y :=
  fun a b hab => e.injective (h (by
    change y • e a = y • e b
    rw [← map_smul, ← map_smul]
    exact congrArg e hab))

/-- `R ⧸ (x₁, …, xₖ)` as the iterated quotient of `R`. -/
def a3b3_iterQuotRingEquiv (xs : List R) :
    a3c_iterQuot xs (ModuleCat.of R R) ≃ₗ[R] R ⧸ Ideal.ofList xs :=
  a3c_iterQuotEquiv xs (ModuleCat.of R R) ≪≫ₗ Submodule.quotEquivOfEq _ _ (by
    change Ideal.ofList xs • (⊤ : Ideal R) = Ideal.ofList xs
    rw [Ideal.smul_eq_mul, Ideal.mul_top])

/-- If `x₁, …, xₖ` is weakly regular on `R` and on `M`, then `Tor_{n+1}(R ⧸ (x), M) = 0`.
Source: Matsumura, *Commutative Ring Theory*, Theorem 16.5 (the Koszul complex of a regular
sequence); Serre, *Algèbre locale, multiplicités*, Chapitre IV, A.2. -/
theorem a3b3_isZero_tor_iterQuot_regular (M : ModuleCat.{u} R) (xs : List R)
    (hR : RingTheory.Sequence.IsWeaklyRegular R xs)
    (hM : RingTheory.Sequence.IsWeaklyRegular M xs) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj (a3c_iterQuot xs (ModuleCat.of R R))).obj M) := by
  induction xs using List.reverseRecOn generalizing n with
  | nil => exact a3c_isZero_tor_self M n
  | append_singleton xs y ih =>
    rw [RingTheory.Sequence.isWeaklyRegular_append_iff] at hR hM
    have ih' := fun k => ih hR.1 hM.1 k
    have hyR : IsSMulRegular (R ⧸ (Ideal.ofList xs • ⊤ : Submodule R R)) y :=
      ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ y []).1 hR.2).1
    have hyM : IsSMulRegular (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) y :=
      ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ y []).1 hM.2).1
    have hyX : IsSMulRegular (a3c_iterQuot xs (ModuleCat.of R R)) y :=
      a3b3_isSMulRegular_of_equiv (a3c_iterQuotEquiv xs (ModuleCat.of R R)) y hyR
    rw [a3s_iterQuot_append]
    refine a3b3_isZero_tor_quot_of_inj _ M y hyX n (ih' n) fun t ht => ?_
    cases n with
    | zero =>
      let X := a3c_iterQuot xs (ModuleCat.of R R)
      let φ := (a3c_H0Iso (ProjectiveResolution.of M) X).toLinearEquiv ≪≫ₗ
        (TensorProduct.congr (a3b3_iterQuotRingEquiv xs) (LinearEquiv.refl R M) ≪≫ₗ
          TensorProduct.quotTensorEquivQuotSMul M (Ideal.ofList xs))
      apply φ.injective
      rw [map_zero]
      refine hyM ?_
      change y • φ t = y • 0
      rw [smul_zero, ← map_smul, ht, map_zero]
    | succ k =>
      have hz : IsZero ((a3c_tensC (a3c_iterQuot xs (ModuleCat.of R R))
          (ProjectiveResolution.of M).complex).homology (k + 1)) :=
        (ih' k).of_iso (a3c_torIso _ M _ (k + 1)).symm
      exact (ModuleCat.isZero_iff_subsingleton.1 hz).elim _ _

end koszul
end HodgeLean.Adapters
