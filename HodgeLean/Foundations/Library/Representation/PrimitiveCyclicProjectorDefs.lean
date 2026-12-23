module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.IntegralGroupRingAction
public import HodgeLean.Foundations.RepFoundationsDefs

@[expose] public section

/-! # The primitive cyclic projector of a subgroup character: definitions

For a finite group `G` acting on an abelian group `Λ` through `σ : G →* AddMonoid.End Λ`, a
subgroup `H` and a character `χ : H →* ℂˣ` of order `m`, the integral coefficient `coeff H χ`
(the Ramanujan sum `c_m` read off `χ`, extended by zero off `H`) gives the integral endomorphism
`∑ g, coeff H χ g • σ g` of `Λ`. Here are its rational and complex extensions, and the exponent
set `{t < m | gcd(m, t) = 1}` of the primitive powers `χ ^ t`. Only Mathlib types and the
Mathlib-only modules `IntegralGroupRingAction` and `RepFoundationsDefs` are used.
-/

noncomputable section

namespace HodgeLean.Foundations.PrimitiveCyclicProjector

open scoped TensorProduct

/-- The integral coefficient of the primitive cyclic projector of `(H, χ)`: at `h ∈ H` it is
`∑_{d ∣ m, χ(h)^{m/d} = 1} d μ(m/d)` with `m = orderOf χ`, the Ramanujan sum `c_m(k)` for
`χ(h) = ζ_m^k`, and it is `0` off `H`. The term is the same as
`MarkedSupplierProjectors.cyclotomicCoefficient`, which lives in a G34 module; agreement is a `rfl`
example in `Papers/G34/PrimitiveCyclicProjectorChecks.lean`. Source: Serre, Linear Representations
of Finite Groups, §2.6 (the projection formula `p = (n/|G|) ∑ χ(s)⁻¹ ρ(s)`), citation not checked
against the text; Ramanujan's sum `c_m(k) = ∑_{d ∣ (m,k)} d μ(m/d)`, Hardy–Wright, An Introduction
to the Theory of Numbers, Theorem 271, citation not checked against the text. -/
def coeff {G : Type*} [Group G] (H : Subgroup G) (χ : H →* ℂˣ) (g : G) : ℤ := by
  classical
  exact if hg : g ∈ H then
    let m := orderOf χ
    ∑ d ∈ m.divisors, if χ ⟨g, hg⟩ ^ (m / d) = 1 then
      (d : ℤ) * ArithmeticFunction.moebius (m / d) else 0
  else 0

example {G : Type*} [Group G] (H : Subgroup G) (χ : H →* ℂˣ) (g : G) (hg : g ∉ H) :
    coeff H χ g = 0 := by
  simp only [coeff, dif_neg hg]

/-- The exponents `t` with `0 ≤ t < m` and `gcd(m, t) = 1`; the powers `χ ^ t` for these `t` are
the primitive powers (the Galois conjugates) of a character of order `m`. Their number is the
totient `φ(m)`, by Mathlib's definition of `Nat.totient`.
Source: Mathlib `Nat.totient` (`#{a ∈ range n | n.Coprime a}`). -/
def coprimeExponents (m : ℕ) : Finset ℕ := (Finset.range m).filter m.Coprime

example (m : ℕ) : (coprimeExponents m).card = m.totient := rfl

example : coprimeExponents 6 = {1, 5} := by decide

variable {G Λ : Type} [Group G] [AddCommGroup Λ]

/-- The complexified action `g ↦ (σ g) ⊗ ℂ` on `ℂ ⊗[ℤ] Λ`. For the integral periods of a Galois
cover (`σ := curvePeriodAction D`) this is `periodRep D` (definitionally).
Source: Mathlib `LinearMap.baseChange`; Serre, §12.1 (a representation realized over a subfield),
citation not checked against the text. -/
def complexAction (σ : G →* AddMonoid.End Λ) : Representation ℂ G (ℂ ⊗[ℤ] Λ) where
  toFun g := (AddMonoidHom.toIntLinearMap (σ g)).baseChange ℂ
  map_one' := by
    rw [map_one]
    exact LinearMap.baseChange_id
  map_mul' g h := by
    rw [map_mul, ← LinearMap.baseChange_mul]
    rfl

example (σ : G →* AddMonoid.End Λ) (g : G) (c : ℂ) (x : Λ) :
    complexAction σ g (c ⊗ₜ[ℤ] x) = c ⊗ₜ[ℤ] σ g x := rfl

/-- The rational extension `(∑ g, a g • σ g) ⊗ ℚ` of an integral group-ring element acting on `Λ`,
an endomorphism of `ℚ ⊗[ℤ] Λ`. Source: Serre, §6 (the group algebra acting on a representation),
citation not checked against the text; `G34Native.integralAction` and Mathlib
`LinearMap.baseChange`. -/
def rationalMap [Fintype G] (σ : G →* AddMonoid.End Λ) (a : G → ℤ) :
    (ℚ ⊗[ℤ] Λ) →ₗ[ℚ] (ℚ ⊗[ℤ] Λ) :=
  (AddMonoidHom.toIntLinearMap (Program.G34Native.integralAction σ a)).baseChange ℚ

example [Fintype G] (σ : G →* AddMonoid.End Λ) (a : G → ℤ) (q : ℚ) (x : Λ) :
    rationalMap σ a (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] Program.G34Native.integralAction σ a x := rfl

end HodgeLean.Foundations.PrimitiveCyclicProjector
