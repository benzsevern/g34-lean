module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodIntegralModel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # The free inputs of the supplier at G34 (binders 1-6)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 and lem:locus l.354-360.

- `g34Delta = (3, …, 3)` and `g34N = 6560`: the theta type of `L³` on the G34 fibres and `N + 1 = 3⁸ = h⁰(L³)`;
  `g34Delta_neZero` and `g34Delta_prod` are binder 6 and the product identity `∏ δ = N + 1`.
- `g34FrameIndex`: a frame index `e : Fin (N + 1) ≃ ∏ ZMod (δ i)` at `δ = g34Delta`.
- `g34_riemannForm_diag`: the diagonal coefficients of G34's integral Riemann form are `±1`.
- `g34Delta_two_false`: type `(2, …, 2)` does not match `N + 1 = 6561`.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

namespace G34PaperModuliA2W

/-! ### U0: the free inputs (binders 1-6) -/

/-- U0: the theta type of `L³` on the G34 fibres, `δ = (3, …, 3)` (the Riemann form `E` at `weil_period_diag 3 1`
is unimodular, `g34_riemannForm_diag`). Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150
(the moduli space and its universal abelian scheme; checked against source); Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §3.1 (the type of a polarization: `L³` of a principal `L` has type `(3, …, 3)`;
citation not checked against the text). -/
abbrev g34Delta : Fin 8 → ℕ := fun _ ↦ 3

/-- U0: `N + 1 = 3⁸ = h⁰(L³)`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.6, Thm. 3.6.1 (Riemann–Roch:
`h⁰(L) = ∏ dᵢ` for `L` ample of type `(d₁, …, d_g)`; citation not checked against the text). -/
abbrev g34N : ℕ := 6560

/-- U0: binder 6, `NeZero (g34Delta i)`.
Source: Mathlib `NeZero`. -/
instance g34Delta_neZero (i : Fin 8) : NeZero (g34Delta i) := inferInstanceAs (NeZero (3 : ℕ))

/-- U0: `∏ δ = N + 1` at `δ = g34Delta`, `N = g34N`. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §3.6, Thm. 3.6.1 (citation not checked against the text). -/
theorem g34Delta_prod : ∏ i, g34Delta i = g34N + 1 := by
  simp [g34Delta, g34N]

/-- U0: the frame index `e` of FLT's theta-adapted frames at `δ = g34Delta`.
Source: FLT port at 6e837e75, `AlgebraicGeometry.FramedPolarisedAbelianScheme.IsThetaAdapted` (the index
`e : Fin (N + 1) ≃ ∏ ZMod (δ i)`; checked against source); Mumford, "On the equations defining abelian varieties I",
Invent. Math. 1 (1966), §1 (citation not checked against the text). -/
def g34FrameIndex : Fin (g34N + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i)) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_pi, ZMod.card, g34Delta, g34N])

/-- U0 check: every diagonal coefficient of G34's Riemann form is `±1`, so `E` is unimodular and `L³` has type
`(3, …, 3)`.
Source: van Geemen, LNM 1594 (1994), §5.10 (choice of an integral lattice), as cited by `weil_period_diag`. -/
theorem g34_riemannForm_diag (i : Fin 4 ⊕ Fin 4) :
    weil_period_diag 3 1 i = 1 ∨ weil_period_diag 3 1 i = -1 := by
  rcases i with i | i <;> simp [weil_period_diag]

/-- U0 falsifier: type `(2, …, 2)` does not match `N + 1 = 6561`. Source: Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §3.6, Thm. 3.6.1 (citation not checked against the text). -/
theorem g34Delta_two_false : ∏ _i : Fin 8, (2 : ℕ) ≠ g34N + 1 := by
  simp [g34N]

/- The frame index at `δ = g34Delta` is an equivalence onto `(ZMod 3)⁸`. -/
example (x : Fin 8 → ZMod 3) : g34FrameIndex (g34FrameIndex.symm x) = x := g34FrameIndex.apply_symm_apply x

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34Delta_prod
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34FrameIndex
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34_riemannForm_diag
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34Delta_two_false
