module

public import HodgeLean.Foundations.Library.AlgebraicTopology.NonzeroWindingProofs

/-!
The winding layer used by the plumbing twist winding of G34 (v1.5, Lemma 8.2). Two
statements, both general (any space, any number of labels):

* `nonzero_winding_hom`: a continuous map `f : X → ℂ \ {0}` gives a homomorphism
  `π₁(X, x) →* ℤ` whose value on a loop `γ` is the number `n` with
  `θ 1 - θ 0 = 2πi n` for any continuous logarithm `θ` of `f ∘ γ`;
* `cross_ratio_unit`: for four distinct labels `a b c d`, the cross-ratio
  `(z_a - z_c)(z_b - z_d) / ((z_a - z_d)(z_b - z_c))` extends to a continuous map from
  ordered configurations in `OnePoint ℂ` to `ℂ \ {0}`.

Scope: nothing is claimed about the value of the winding on any particular loop; the
G34 values along the plumbing turns are `marked_plumbing_cross_ratio_winding`.
Main's `LimitMixedHodgeTate.winding` on `e1_punctured` is the instance `f := inclusion`
(see the Checks module).
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.NonzeroWinding

/-- The winding homomorphism of a continuous map into `ℂ \ {0}`: its value on a loop is
the number of turns of any continuous logarithm along the loop.
Source: Hatcher, Algebraic Topology, §1.1 (`π₁(S¹) = ℤ`) and §1.3 (lifting along the
covering `exp : ℂ → ℂ \ {0}`, homotopy lifting). -/
theorem nonzero_winding_hom {X : Type*} [TopologicalSpace X]
    (f : C(X, {z : ℂ // z ≠ 0})) (x : X) :
    ∃ w : FundamentalGroup X x →* Multiplicative ℤ,
      ∀ (γ : Path x x) (θ : C(unitInterval, ℂ)) (n : ℤ),
        (∀ t, ((f (γ t) : {z : ℂ // z ≠ 0}) : ℂ) = Complex.exp (θ t)) →
        θ 1 - θ 0 = (n : ℂ) * (2 * Real.pi * Complex.I) →
        w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          Multiplicative.ofAdd n :=
  nonzero_winding_hom_aux f x

example (x : {z : ℂ // z ≠ 0}) :
    ∃ w : FundamentalGroup {z : ℂ // z ≠ 0} x →* Multiplicative ℤ,
      ∀ (γ : Path x x) (θ : C(unitInterval, ℂ)) (n : ℤ),
        (∀ t, ((γ t : {z : ℂ // z ≠ 0}) : ℂ) = Complex.exp (θ t)) →
        θ 1 - θ 0 = (n : ℂ) * (2 * Real.pi * Complex.I) →
        w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          Multiplicative.ofAdd n :=
  nonzero_winding_hom (ContinuousMap.id _) x

/-- The cross-ratio of four distinct labelled points is a continuous unit on ordered
configurations of `ℙ¹ = OnePoint ℂ`, given by the affine formula when every point is finite.
Source: F. Brown, "Multiple zeta values and periods of moduli spaces M̄₀,ₙ", Ann. Sci.
Éc. Norm. Supér. (4) 42 (2009), §2 (cross-ratios and dihedral coordinates on `M₀,ₙ`). -/
theorem cross_ratio_unit {n : ℕ} (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ u : C({p : Fin n → OnePoint ℂ // Function.Injective p}, {z : ℂ // z ≠ 0}),
      ∀ (p : {p : Fin n → OnePoint ℂ // Function.Injective p}) (z : Fin n → ℂ),
        (∀ i, p.val i = (z i : OnePoint ℂ)) →
        ((u p : {z : ℂ // z ≠ 0}) : ℂ) =
          (z a - z c) * (z b - z d) / ((z a - z d) * (z b - z c)) :=
  cross_ratio_unit_aux a b c d hab hac had hbc hbd hcd

example :
    ∃ u : C({p : Fin 4 → OnePoint ℂ // Function.Injective p}, {z : ℂ // z ≠ 0}),
      ∀ (p : {p : Fin 4 → OnePoint ℂ // Function.Injective p}) (z : Fin 4 → ℂ),
        (∀ i, p.val i = (z i : OnePoint ℂ)) →
        ((u p : {z : ℂ // z ≠ 0}) : ℂ) =
          (z 0 - z 2) * (z 1 - z 3) / ((z 0 - z 3) * (z 1 - z 2)) :=
  cross_ratio_unit 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

end HodgeLean.Foundations.NonzeroWinding
