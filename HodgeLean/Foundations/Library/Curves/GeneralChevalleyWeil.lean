module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.GeneralChevalleyWeilProofs

/-!
# Chevalley–Weil on `H₁` for an arbitrary finite-dimensional representation

For a Galois cover `D : GaloisCurveCover G r` of the sphere and any finite-dimensional complex
representation `ρ` of `G` (not necessarily irreducible or nontrivial), the dimension of the
`G`-maps from `ρ` into `ℂ ⊗ Λ_C ≅ H₁(C, ℂ)` is
`∑ᵢ rk (ρ (root i) − 1) − 2 dim ρ + 2 dim ρ^G`.

Claimed: that formula for every cover and every `ρ`; its trivial-representation case
`dim H₁(C, ℂ)^G = 0` (the quotient is the sphere) is the first example below. Not claimed: the holomorphic (age) formula
for reducible `ρ`, and any statement about a particular cover; `GaloisCurveCover.top_multiplicity`
is the irreducible nontrivial case. Used by `hLocal` and `hRH` in `P/G34/OrderedSupplierRankChecks.lean`.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native
namespace GaloisCurveCover

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- **Chevalley–Weil for an arbitrary representation (topological part).** For every
finite-dimensional `ρ`,
`dim Hom_G(ρ, H₁(C, ℂ)) = ∑ᵢ rk (ρ (root i) − 1) − 2 dim ρ + 2 dim ρ^G`.
Source: Chevalley–Weil, Abh. Math. Sem. Hamburg 10 (1934), 358–361 (title and pages checked
against the bibliography of FGP; the original is not in the local sources);
Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10, formula (2.3), checked against source (arXiv
1402.0973v3: the holomorphic multiplicity of an irreducible character, with `ε = 1` at the
trivial character; adding the formula for the conjugate character gives this count, with
`2 ε` becoming `2 dim ρ^G`); G34 v1.5, Proposition 3.1 (`prop:mult`, first formula, irreducible
nontrivial case), checked against source; Serre, Linear Representations of Finite Groups, GTM 42,
Springer 1977, §1.3, Theorem 1 (Maschke), citation not checked against the text. -/
theorem top_multiplicity_general {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    (Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) : ℤ) =
      (∑ i, (Module.finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) : ℤ)) -
        2 * Module.finrank ℂ V + 2 * Module.finrank ℂ ρ.invariants :=
  top_multiplicity_general_aux D ρ

-- Falsification check: at the trivial representation the rank terms vanish and the formula
-- reads `0 − 2 + 2 = 0`. Without the invariant term `+ 2 dim ρ^G` (a first form of
-- the irreducible formula applied verbatim) it would give `−2`, which no `finrank` equals.
example {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r) :
    (Module.finrank ℂ (b4_HomG (Representation.trivial ℂ G ℂ)
      (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) : ℤ) = 0 := by
  have h := top_multiplicity_general D (Representation.trivial ℂ G ℂ)
  have hr : ∀ g : G,
      Module.finrank ℂ (LinearMap.range (Representation.trivial ℂ G ℂ g - LinearMap.id)) = 0 := by
    intro g
    rw [Representation.isTrivial_def, sub_self, LinearMap.range_zero, finrank_bot]
  have h1 : (∑ i, (Module.finrank ℂ (LinearMap.range
      (Representation.trivial ℂ G ℂ (D.root i) - LinearMap.id)) : ℤ)) = 0 := by
    simp only [hr, Nat.cast_zero, Finset.sum_const_zero]
  have h2 : Module.finrank ℂ (Representation.trivial ℂ G ℂ).invariants = 1 := by
    rw [Representation.invariants_eq_top, finrank_top, Module.finrank_self]
  rw [h1, h2, Module.finrank_self] at h
  omega

-- Non-vacuity: `μ₃ = rootsOfUnity 3 ℂ` acting on a genus-one curve with three branch values
-- (for example `y² = x³ + 1`, `ζ · (x, y) = (ζ x, y)`). For the standard character `ζ ↦ ζ`
-- (the next example shows the line representation `h ↦ (h : ℂ) •` is one) each rank term is
-- `1`, because every retained root is `≠ 1`; its invariants are `0`; so the multiplicity is
-- `3 − 2 + 0 = 1`, a value the irreducible-only `top_multiplicity` also gives.
set_option maxHeartbeats 400000 in
example [Fintype (rootsOfUnity 3 ℂ)] (D : GaloisCurveCover (rootsOfUnity 3 ℂ) 3)
    (ρ : Representation ℂ (rootsOfUnity 3 ℂ) ℂ)
    (hval : ∀ (g : rootsOfUnity 3 ℂ) (x : ℂ), ρ g x = ((g : ℂˣ) : ℂ) * x) :
    Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) = 1 := by
  have hne : ∀ g : rootsOfUnity 3 ℂ, g ≠ 1 → ((g : ℂˣ) : ℂ) - 1 ≠ 0 := by
    intro g hg h
    apply hg
    apply Subtype.ext
    apply Units.ext
    rw [sub_eq_zero] at h
    exact h
  have hrange : ∀ i,
      Module.finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) = 1 := by
    intro i
    have h := hne _ (D.root_nontrivial i)
    have htop : LinearMap.range (ρ (D.root i) - LinearMap.id) = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun y => ⟨y / (((D.root i : ℂˣ) : ℂ) - 1), ?_⟩
      rw [LinearMap.sub_apply, LinearMap.id_apply, hval]
      field_simp
    rw [htop, finrank_top, Module.finrank_self]
  have hinv : Module.finrank ℂ ρ.invariants = 0 := by
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro v hv
    have h1 : ρ (D.root 0) v = v := hv (D.root 0)
    rw [hval] at h1
    have h2 : (((D.root 0 : ℂˣ) : ℂ) - 1) * v = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (hne _ (D.root_nontrivial 0))
    · rw [h3]
      exact Submodule.zero_mem _
  have hsum : (∑ i, (Module.finrank ℂ (LinearMap.range
      (ρ (D.root i) - LinearMap.id)) : ℤ)) = 3 := by
    simp only [hrange, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  have hf : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have h := top_multiplicity_general D ρ
  omega

-- The standard character of `μ₃` as a line representation satisfies the hypothesis above.
example (g : rootsOfUnity 3 ℂ) (x : ℂ) :
    ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
      ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)) g x = ((g : ℂˣ) : ℂ) * x :=
  rfl

#print axioms top_multiplicity_general

end GaloisCurveCover
end HodgeLean.Foundations.Program.G34Native
