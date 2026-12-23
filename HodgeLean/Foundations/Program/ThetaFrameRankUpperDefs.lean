module

public import HodgeLean.Foundations.Program.TorusAlgebraizationDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Classical theta functions of level `N`

The space of entire functions `g` on `ι → ℂ` that are periodic for `ℤ^ι` and satisfy
`g (w + τ j) = C j · exp (2πi N j w_j) · g w` for given period vectors `τ j`, multipliers `C j` and
levels `N j`: the classical theta functions of BL §3.1–3.2 in coordinates where one Lagrangian half
of the lattice is the standard `ℤ^ι`; and the Fourier coefficients of a function on `ι → ℂ` over
the real unit cube. -/

@[expose] public noncomputable section

namespace HodgeLean.Foundations.Program

/-- Classical theta functions of level `N` with periods `τ` and multipliers `C`: entire functions
`g` on `ι → ℂ` with `g (w + e_j) = g w` and `g (w + τ j) = C j · exp (2πi N j w_j) · g w`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1 (the classical factor
of automorphy) and §3.2 (classical theta functions); Mumford, *Tata Lectures on Theta I* (1983),
§II.1, citation not checked against the text. -/
def classicalThetaSpace {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ι → ℂ) (N : ι → ℤ)
    (C : ι → ℂ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {g | Differentiable ℂ g ∧ (∀ j w, g (w + Pi.single j 1) = g w) ∧
    ∀ j w, g (w + τ j) = C j * Complex.exp (2 * Real.pi * Complex.I * N j * w j) * g w}
  zero_mem' := ⟨differentiable_const 0, fun _ _ ↦ rfl, fun _ _ ↦ by
    simp only [Pi.zero_apply, mul_zero]⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, fun j w ↦ by
      simp only [Pi.add_apply, hf.2.1 j w, hg.2.1 j w],
    fun j w ↦ by
      simp only [Pi.add_apply, hf.2.2 j w, hg.2.2 j w]
      ring⟩
  smul_mem' := fun c f hf ↦ ⟨hf.1.const_smul c, fun j w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.1 j w],
    fun j w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.2 j w]
      ring⟩

example {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ι → ℂ) (N : ι → ℤ) (C : ι → ℂ) :
    (0 : (ι → ℂ) → ℂ) ∈ classicalThetaSpace τ N C := Submodule.zero_mem _

/-- The `n`-th Fourier coefficient of a function `g` on `ι → ℂ` over the real unit cube:
`∫_{[0,1]^ι} g(x) exp (-2πi n·x) dx`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of Thm. 3.2.7
(Fourier expansion of classical theta functions); Mumford, *Tata Lectures on Theta I* (1983),
§II.1, citation not checked against the text. -/
def torusFourierCoeff {ι : Type*} [Fintype ι] (g : (ι → ℂ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ x in Set.Icc (0 : ι → ℝ) 1, g (fun i ↦ (x i : ℂ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ)))

example {ι : Type*} [Fintype ι] (n : ι → ℤ) : torusFourierCoeff (0 : (ι → ℂ) → ℂ) n = 0 := by
  simp only [torusFourierCoeff, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero]

end HodgeLean.Foundations.Program
