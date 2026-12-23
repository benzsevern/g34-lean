module

public import HodgeLean.Foundations.Program.ThetaFrameRankUpperProofs

/-! # The upper bound on theta sections from a symplectic frame

For a lattice `Λ` with a weight-one filtration `F` and a Riemann form `Q` that has a symplectic
frame of type `D` (a basis `b (j, 0), b (j, 1)` of `Λ` with `Q l (b (j, 0)) = -D j · l_{(j,1)}`
and `Q l (b (j, 1)) = D j · l_{(j,0)}`), the `k`-th power theta sections `b5_sections Λ F hF Q k`
have dimension at most `k ^ |ι| · ∏ |D j|` for every `k > 0`, from
`b5_sections_classicalTheta` (sections embed into classical theta functions of level `k D`, filled)
and `classicalThetaSpace_coeff_injective` (classical theta functions are fixed by their Fourier
coefficients on `∏ |N j|` residues, filled), which comes from two statements on torus Fourier
coefficients of periodic entire functions: `torusFourierCoeff_translate` (translation by a complex
vector) and `torusFourierCoeff_eq_zero` (uniqueness), both filled. Together
with the filled lower bound `b5_sections_finrank_ge_of_frame` this is the analytic count
`h⁰(L^k) = k^g · d₁⋯d_g`. No algebraic line bundle and no comparison with an algebraic `H⁰` is
claimed. `k = 0` is excluded (the constants give dimension `1`). -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open ThetaFrameRankUpperProofs

/-- **Classical theta functions are fixed by finitely many Fourier coefficients.** For nonzero
levels `N j` and any periods `τ` and multipliers `C`, there is an injective linear map from the
classical theta functions of level `N` to `ℂ` on the residues `∏ j, Fin |N j|`: the Fourier
coefficients `a_m` of `g` (a `ℤ^ι`-periodic entire function) satisfy
`a_m · exp (2πi m·τ j) = C j · a_{m - N j e_j}`, so the coefficients on one residue system determine
all of them.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of
Thm. 3.2.7 (Fourier expansion of classical theta functions); Mumford, *Tata Lectures on Theta I*
(1983), §II.1, citation not checked against the text. -/
theorem classicalThetaSpace_coeff_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → ι → ℂ) (N : ι → ℤ) (C : ι → ℂ) (hN : ∀ j, N j ≠ 0) :
    ∃ L : classicalThetaSpace τ N C →ₗ[ℂ] (((j : ι) → Fin (N j).natAbs) → ℂ),
      Function.Injective L :=
  classicalThetaSpace_coeff_injective_aux τ N C hN

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → ι → ℂ) (N : ι → ℤ) (C : ι → ℂ) (hN : ∀ j, N j ≠ 0) :
    Module.Finite ℂ (classicalThetaSpace τ N C) := by
  obtain ⟨L, hL⟩ := classicalThetaSpace_coeff_injective τ N C hN
  exact Module.Finite.of_injective L hL

/-- **Theta sections in classical coordinates.** For a Riemann form with a symplectic frame of
type `D` (all `D j ≠ 0`) and `0 < k`, the `k`-th power theta sections embed linearly into the
classical theta functions of level `k D`: in the coordinates `w` with `z = Σ w_j b (j, 1)` (a
complex basis of the cover, the `b (j, 1)` spanning a Lagrangian, hence totally real, subspace),
multiplication by `exp (−(kπ/2) S(w, w) − 2πi c·w)`, with `S` the complex bilinear extension of
`H` on the `b (j, 1)` and `c` correcting the semicharacter, turns a section into a `ℤ^ι`-periodic
entire function with multiplier `C j · exp (2πi k D j w_j)` at the coordinates `τ j` of `b (j, 0)`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1 (the classical
factor of automorphy, normalized along a Lagrangian decomposition) and §3.2, citation not checked
against the text. -/
theorem b5_sections_classicalTheta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1)))
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0))
    (k : ℕ) (hk : 0 < k) (hD : ∀ j, D j ≠ 0) :
    ∃ (τ : ι → ι → ℂ) (C : ι → ℂ)
      (L : b5_sections Λ F hF Q k →ₗ[ℂ] classicalThetaSpace τ (fun j ↦ (k : ℤ) * D j) C),
      Function.Injective L :=
  b5_sections_classicalTheta_aux Λ F hF Q hQ b D hb₀ hb₁ k hk hD

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1)))
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0)) (hD : ∀ j, D j ≠ 0) :
    ∃ (τ : ι → ι → ℂ) (C : ι → ℂ)
      (L : b5_sections Λ F hF Q 1 →ₗ[ℂ] classicalThetaSpace τ (fun j ↦ ((1 : ℕ) : ℤ) * D j) C),
      Function.Injective L :=
  b5_sections_classicalTheta Λ F hF Q hQ b D hb₀ hb₁ 1 one_pos hD

/-- **Upper bound for theta sections from a symplectic frame.** If the Riemann form `Q` has the
standard symplectic shape of type `D` in a basis `b` of `Λ`, then the `k`-th power theta sections
have dimension at most `k ^ |ι| · ∏ |D j|` for `k > 0`. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §3.2, Thm. 3.2.7 (`h⁰(L) = d₁⋯d_g` for `H` positive definite of type
`(d₁, …, d_g)`, via the classical factor and Fourier expansion of §3.1–3.2), applied to `L^k` of
type `(k d₁, …, k d_g)`, citation not checked against the text. -/
theorem b5_sections_finrank_le_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1)))
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0))
    (k : ℕ) (hk : 0 < k) :
    Module.finrank ℂ (b5_sections Λ F hF Q k) ≤ k ^ Fintype.card ι * ∏ i, (D i).natAbs :=
  b5_sections_finrank_le_of_frame_aux Λ F hF Q hQ b D hb₀ hb₁ k hk

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1)))
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0)) :
    Module.finrank ℂ (b5_sections Λ F hF Q 1) ≤ ∏ i, (D i).natAbs := by
  simpa using b5_sections_finrank_le_of_frame Λ F hF Q hQ b D hb₀ hb₁ 1 one_pos

/-- **Translation of torus Fourier coefficients.** For a `ℤ^ι`-periodic entire function `g` on
`ι → ℂ` and any complex vector `v`, the `n`-th Fourier coefficient of `w ↦ g (w + v)` over the
real unit cube is `exp (2πi n·v)` times that of `g`: for real `v` this is the change of variables
on the torus, and for imaginary `v` it is Cauchy's theorem on the rectangles
`[0, 1] × [0, Im v_j]` in each coordinate, the vertical sides cancelling by periodicity.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of
Thm. 3.2.7 (independence of the Fourier coefficients from the imaginary part); Mumford, *Tata
Lectures on Theta I* (1983), §II.1, citation not checked against the text. -/
theorem torusFourierCoeff_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (v : ι → ℂ) (n : ι → ℤ) :
    torusFourierCoeff (fun w ↦ g (w + v)) n =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * v i) * torusFourierCoeff g n :=
  torusFourierCoeff_translate_aux g hg hper v n

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (n : ι → ℤ) :
    torusFourierCoeff (fun w ↦ g (w + 0)) n =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (0 : ι → ℂ) i) *
        torusFourierCoeff g n :=
  torusFourierCoeff_translate g hg hper 0 n

/-- **Uniqueness of torus Fourier coefficients.** A `ℤ^ι`-periodic entire function on `ι → ℂ`
whose Fourier coefficients over the real unit cube all vanish is zero: it vanishes on `ℝ^ι` by
density of the characters `exp (2πi n·x)` (uniform Fourier series on the torus), hence
everywhere by the identity theorem in each variable.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of
Thm. 3.2.7; Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed. (2004), §I.2 (uniqueness
of Fourier coefficients), citation not checked against the text. -/
theorem torusFourierCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (h0 : ∀ n, torusFourierCoeff g n = 0) : g = 0 :=
  torusFourierCoeff_eq_zero_aux g hg hper h0

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (h0 : ∀ n, torusFourierCoeff g n = 0) (w : ι → ℂ) : g w = 0 := by
  rw [torusFourierCoeff_eq_zero g hg hper h0, Pi.zero_apply]

#print axioms torusFourierCoeff_translate
#print axioms torusFourierCoeff_eq_zero
#print axioms classicalThetaSpace_coeff_injective
#print axioms b5_sections_classicalTheta
#print axioms b5_sections_finrank_le_of_frame

end HodgeLean.Foundations.Program
