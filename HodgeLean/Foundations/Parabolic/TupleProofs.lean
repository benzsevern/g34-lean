module

public import HodgeLean.Foundations.Program.PrymParabolicCup
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import HodgeLean.Foundations.Parabolic.TupleCoordinateDescent
public import HodgeLean.Foundations.Parabolic.TupleScalarTransport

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
theorem scalarExtension_aux {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    ∃ e : (L ⊗[K] pc_Vpar T) ≃ₗ[L] pc_Vpar (fun i => (T i).map (algebraMap K L)),
      ∀ (a : pc_Z T) (b : pc_Z (fun i => (T i).map (algebraMap K L))),
      (∀ i j, b.1 i j = algebraMap K L (a.1 i j)) →
      e (1 ⊗ₜ[K] (Submodule.Quotient.mk a : pc_Vpar T)) = Submodule.Quotient.mk b := by
  refine ⟨(quotient_scalar_baseChange (L := L) T).equiv, ?_⟩
  intro a b hb
  rw [IsBaseChange.equiv_tmul, one_smul, coeffV_mk]
  congr 1
  apply Subtype.ext
  exact funext fun i => funext fun j => (hb i j).symm

/-- conjugationFunctor: transport on the existing quotient.
Source: TT §5, Lemma 5.2; transport of cocycles and coboundaries by an intertwiner. -/
theorem conjugationFunctor_aux {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} :
    ∃ e : ∀ (T U : Fin r → Matrix ι ι K) (P : (Matrix ι ι K)ˣ),
        (∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i) →
        pc_Vpar T ≃ₗ[K] pc_Vpar U,
      (∀ T U (P : (Matrix ι ι K)ˣ) h (a : pc_Z T) (b : pc_Z U),
        (∀ i, b.1 i = (P : Matrix ι ι K) *ᵥ a.1 i) →
        e T U P h (Submodule.Quotient.mk a) = Submodule.Quotient.mk b) ∧
      (∀ T U V (P Q : (Matrix ι ι K)ˣ) hP hQ hQP,
        (e T U P hP).trans (e U V Q hQ) = e T V (Q * P) hQP) := by
  refine ⟨fun _ _ P h => coordEquiv P h, ?_, ?_⟩
  · intro T U P h a b hb
    exact coordEquiv_mk P h a b hb
  · intro T U V P Q hP hQ hQP
    exact coordEquiv_comp P Q hP hQ hQP

/-- scalarExtensionPairing: transport on the existing quotient.
Source: QI §6, Lemma 6.2; `Program.hg4_pcS_map` and `Program.pc_SPar_mk`. -/
theorem scalarExtensionPairing_aux {K L : Type*} [Field K] [Field L] [Algebra K L] [StarRing K] [StarRing L]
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
  obtain ⟨e, he⟩ := scalarExtension_aux (L := L) T
  refine ⟨e, he, ?_⟩
  have heq (x : pc_Vpar T) : e (1 ⊗ₜ[K] x) = coeffV (L := L) T x := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
      exact he a (coeffZ T a) (fun _ _ => rfl)
  intro x y
  rw [heq, heq]
  exact coeff_pairing T hprod H hHerm hinv hstar x y

/-- conjugationPairing: transport on the existing quotient.
Source: QS3 §7, Lemma 7.2; invariant fibre-form transport in the tuple formula. -/
theorem conjugationPairing_aux {K : Type*} [Field K] [StarRing K]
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
  refine ⟨coordEquiv P hP, ?_, ?_⟩
  · intro a b hb
    exact coordEquiv_mk P hP a b hb
  · exact coord_pairing T U P hP hprod H J hHerm hinv hJ

/-- scalarExtensionCup: transport on the existing quotient.
Source: Brown III §5; Hatcher §3.2; `Program.hg4_cupH1_shapiro`, retaining the group order. -/
theorem scalarExtensionCup_aux {G K L : Type*} [Group G] [Fintype G]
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
  have hp : (List.ofFn (pc_tuple σ g)).prod = 1 := by
    have ht : List.ofFn (pc_tuple σ g) = (List.ofFn g).map σ := by
      rw [List.map_ofFn]
      rfl
    rw [ht, ← map_list_prod, hprod, map_one]
  have ht : (fun i => (pc_tuple σ g i).map (algebraMap K L)) = pc_tuple τ g :=
    funext fun i => (hτ (g i)).symm
  have hs := scalarExtensionPairing_aux (L := L) (pc_tuple σ g) hp H hHerm
    (fun i => hinv (g i)) hstar
  rw [ht] at hs
  obtain ⟨e, he, hpair⟩ := hs
  refine ⟨e, he, ?_⟩
  intro x y
  rw [hg4_cupH1_shapiro τ g hprod (H.map (algebraMap K L))
    (coeff_hermitian hstar H hHerm) (fun s => ?_), hpair]
  rw [hτ s]
  exact coeff_invariant hstar (σ s) H (hinv s)

end HodgeLean.Foundations.Parabolic
