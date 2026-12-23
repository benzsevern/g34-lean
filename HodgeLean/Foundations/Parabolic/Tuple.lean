module

public import HodgeLean.Foundations.Parabolic.TupleProofs

@[expose] public section

/-! # Tuple quotient transport

General coefficient and coordinate transport for the existing parameter quotient.
The statements concern algebraic tuple models and their cellular cup comparison.
-/

noncomputable section
open Matrix
open scoped TensorProduct
open HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Parabolic
/-- scalarExtension: transport on the existing quotient.
Source: TT §5, Lemma 5.2; QS3 §7, Lemma 7.2; exactness of field extension. -/
theorem scalarExtension {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    ∃ e : (L ⊗[K] pc_Vpar T) ≃ₗ[L] pc_Vpar (fun i => (T i).map (algebraMap K L)),
      ∀ (a : pc_Z T) (b : pc_Z (fun i => (T i).map (algebraMap K L))),
      (∀ i j, b.1 i j = algebraMap K L (a.1 i j)) →
      e (1 ⊗ₜ[K] (Submodule.Quotient.mk a : pc_Vpar T)) = Submodule.Quotient.mk b := by
  exact scalarExtension_aux T

/-- conjugationFunctor: transport on the existing quotient.
Source: TT §5, Lemma 5.2; transport of cocycles and coboundaries by an intertwiner. -/
theorem conjugationFunctor {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} :
    ∃ e : ∀ (T U : Fin r → Matrix ι ι K) (P : (Matrix ι ι K)ˣ),
        (∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i) →
        pc_Vpar T ≃ₗ[K] pc_Vpar U,
      (∀ T U (P : (Matrix ι ι K)ˣ) h (a : pc_Z T) (b : pc_Z U),
        (∀ i, b.1 i = (P : Matrix ι ι K) *ᵥ a.1 i) →
        e T U P h (Submodule.Quotient.mk a) = Submodule.Quotient.mk b) ∧
      (∀ T U V (P Q : (Matrix ι ι K)ˣ) hP hQ hQP,
        (e T U P hP).trans (e U V Q hQ) = e T V (Q * P) hQP) := by
  exact conjugationFunctor_aux

/-- scalarExtensionPairing: transport on the existing quotient.
Source: QI §6, Lemma 6.2; `Program.hg4_pcS_map` and `Program.pc_SPar_mk`. -/
theorem scalarExtensionPairing {K L : Type*} [Field K] [Field L] [Algebra K L] [StarRing K] [StarRing L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K)
    (hprod : (List.ofFn T).prod = 1) (H : Matrix ι ι K)
    (hHerm : Hᴴ = H) (hinv : ∀ i, (T i)ᴴ * H * T i = H)
    (hstar : ∀ z, algebraMap K L (star z) = star (algebraMap K L z)) :
    ∃ e : (L ⊗[K] pc_Vpar T) ≃ₗ[L] pc_Vpar (fun i => (T i).map (algebraMap K L)),
      (∀ (a : pc_Z T) (b : pc_Z (fun i => (T i).map (algebraMap K L))),
      (∀ i j, b.1 i j = algebraMap K L (a.1 i j)) →
      e (1 ⊗ₜ[K] (Submodule.Quotient.mk a : pc_Vpar T)) = Submodule.Quotient.mk b) ∧
      ∀ x y : pc_Vpar T,
        pc_SPar (fun i => (T i).map (algebraMap K L)) (H.map (algebraMap K L))
          (e (1 ⊗ₜ[K] x)) (e (1 ⊗ₜ[K] y)) = algebraMap K L (pc_SPar T H x y) := by
  exact scalarExtensionPairing_aux T hprod H hHerm hinv hstar

/-- conjugationPairing: transport on the existing quotient.
Source: QS3 §7, Lemma 7.2; invariant fibre-form transport in the tuple formula. -/
theorem conjugationPairing {K : Type*} [Field K] [StarRing K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T U : Fin r → Matrix ι ι K) (P : (Matrix ι ι K)ˣ)
    (hP : ∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i)
    (hprod : (List.ofFn T).prod = 1) (H J : Matrix ι ι K)
    (hHerm : Hᴴ = H) (hinv : ∀ i, (T i)ᴴ * H * T i = H)
    (hJ : (P : Matrix ι ι K)ᴴ * J * (P : Matrix ι ι K) = H) :
    ∃ e : pc_Vpar T ≃ₗ[K] pc_Vpar U,
      (∀ (a : pc_Z T) (b : pc_Z U),
        (∀ i, b.1 i = (P : Matrix ι ι K) *ᵥ a.1 i) →
        e (Submodule.Quotient.mk a) = Submodule.Quotient.mk b) ∧
      ∀ x y, pc_SPar U J (e x) (e y) = pc_SPar T H x y := by
  exact conjugationPairing_aux T U P hP hprod H J hHerm hinv hJ

/-- scalarExtensionCup: transport on the existing quotient.
Source: Brown III §5; Hatcher §3.2; `Program.hg4_cupH1_shapiro`, retaining the group order. -/
theorem scalarExtensionCup {G K L : Type*} [Group G] [Fintype G]
    [Field K] [Field L] [Algebra K L] [StarRing K] [StarRing L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (σ : G →* Matrix ι ι K) (τ : G →* Matrix ι ι L)
    (hτ : ∀ g, τ g = (σ g).map (algebraMap K L))
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1)
    (H : Matrix ι ι K) (hHerm : Hᴴ = H)
    (hinv : ∀ s, (σ s)ᴴ * H * σ s = H)
    (hstar : ∀ z, algebraMap K L (star z) = star (algebraMap K L z)) :
    ∃ e : (L ⊗[K] pc_Vpar (pc_tuple σ g)) ≃ₗ[L] pc_Vpar (pc_tuple τ g),
      (∀ (a : pc_Z (pc_tuple σ g)) (b : pc_Z (pc_tuple τ g)),
        (∀ i j, b.1 i j = algebraMap K L (a.1 i j)) →
        e (1 ⊗ₜ[K] (Submodule.Quotient.mk a : pc_Vpar (pc_tuple σ g))) =
          Submodule.Quotient.mk b) ∧
      ∀ x y : pc_Vpar (pc_tuple σ g),
        hg4_cupH1 τ g (H.map (algebraMap K L))
          (hg4_shapiroH1 τ g (e (1 ⊗ₜ[K] x)))
          (hg4_shapiroH1 τ g (e (1 ⊗ₜ[K] y))) =
        (Fintype.card G : L) * algebraMap K L (pc_SPar (pc_tuple σ g) H x y) := by
  exact scalarExtensionCup_aux σ τ hτ g hprod H hHerm hinv hstar

end HodgeLean.Foundations.Parabolic
