module

public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticScalars
public import HodgeLean.Foundations.Program.G34Native.PrintedIsotypicRank
public import HodgeLean.Foundations.Program.G34Native.FactorProjectorAdjoint
public import HodgeLean.Foundations.Library.Representation.SimpleCharacterIndex
public import HodgeLean.Foundations.Library.Representation.SupplierSimpleSubrepresentations
public import HodgeLean.Foundations.Library.Representation.SupplierIrreducibleSimple

@[expose] public section

/-! # The primitive and quadratic numerators on the conjugate printed constituent

For a simple `τ` whose character is the complex conjugate of the printed character, the
primitive numerator (with inverted coefficients, the form in which it acts on `H¹`) has rank one on
`τ`, and every other simple representation is either killed by it or has a quadratic scalar
different from `i√3`. -/

noncomputable section

open CategoryTheory HodgeLean.Foundations

namespace HodgeLean.Foundations.Program.G34Native

namespace PrintedConjugateConstituent

/-- A simple finite-dimensional representation is irreducible.
Source: Mathlib `Representation.IsIrreducible` (`IsSimpleOrder` of subrepresentations);
`supplier_simple_subrepresentation`. -/
theorem isIrreducible_of_simple {G : Type} [Group G] (σ : FDRep ℂ G) [Simple σ] :
    Representation.IsIrreducible σ.ρ := by
  haveI := supplier_simple_nontrivial σ
  exact
  { exists_pair_ne := ⟨⊥, ⊤, by
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : σ)
      have hmem : v ∈ (⊥ : Subrepresentation σ.ρ).toSubmodule := by
        rw [h]
        trivial
      exact hv ((Submodule.mem_bot ℂ).mp hmem)⟩
    eq_bot_or_eq_top := fun S => by
      by_cases hS : S.toSubmodule = ⊥
      · left
        exact Subrepresentation.toSubmodule_injective hS
      · right
        exact Subrepresentation.toSubmodule_injective (supplier_simple_subrepresentation σ S hS) }

/-- A group-ring element acts on an isomorphic copy by the conjugate operator.
Source: `FDRep.Iso.conj_ρ`. -/
theorem groupRing_conj {G : Type} [Group G] [Fintype G] (σ τ : FDRep ℂ G) (e : σ ≅ τ)
    (a : G → ℂ) :
    (∑ g, a g • τ.ρ g) = (FDRep.isoToLinearEquiv e).conj (∑ g, a g • σ.ρ g) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, FDRep.Iso.conj_ρ e g]

/-- Conjugation by a linear equivalence keeps the rank.
Source: `LinearEquiv.finrank_map_eq`. -/
theorem finrank_range_conj {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (L : M ≃ₗ[ℂ] N) (A : Module.End ℂ M) :
    Module.finrank ℂ (LinearMap.range (L.conj A)) = Module.finrank ℂ (LinearMap.range A) := by
  rw [LinearEquiv.conj_apply, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq L (LinearMap.range A)

/-- The conjugate printed constituent as a finite-dimensional representation. Source:
`HurwitzPrymRex_barRep` (Fulton–Harris, GTM 129 (1991), §3.5, citation not checked against the
text); G34 v1.5 (weil-qsqrt3-v1.5), §3.2 "The Prym–Tyurin factor", the conjugate `σ̄` of `σ`, TeX
line 185 (checked against source). -/
abbrev barRep : FDRep ℂ PrintedReflectionGroup :=
  FDRep.of (HurwitzPrymRex_barRep printedRepresentation)

/-- The conjugate printed constituent is simple.
Source: `rfd_simple_conj`, `printedRepresentation_irreducible`. -/
theorem barRep_simple : Simple barRep :=
  rfd_simple_conj (FDRep.of printedRepresentation) barRep
    (supplier_simple_of_irreducible _ printedRepresentation_irreducible)
    (fun g => conjugateRepresentation_trace _ g)

/-- A simple representation with the conjugate printed character is isomorphic to `barRep`. Source:
Serre, *Linear representations of finite groups* (1977), §2.3, Theorem 4 (citation not checked
against the text); `simple_iso_of_character_eq`. -/
theorem iso_barRep (τ : FDRep ℂ PrintedReflectionGroup) [Simple τ]
    (hchar : ∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) :
    Nonempty (τ ≅ barRep) := by
  haveI := barRep_simple
  exact simple_iso_of_character_eq PrintedReflectionGroup τ barRep
    (funext fun g => (hchar g).trans (conjugateRepresentation_trace _ g).symm)

/-- **Rank one on the conjugate constituent.** The primitive numerator with inverted coefficients
has rank one on a simple `τ` with the conjugate printed character. Source: G34 v1.5
(weil-qsqrt3-v1.5), Lemma 9.1 and Appendix A (citation not checked against the text);
`printedBarPrimitive_rank`, `printedPrimitiveCoefficient_inverse`. -/
theorem primitive_rank (τ : FDRep ℂ PrintedReflectionGroup) [Simple τ]
    (hchar : ∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g)) :
    Module.finrank ℂ (LinearMap.range
      (∑ g, ((printedPrimitiveCoefficient g⁻¹ : ℤ) : ℂ) • τ.ρ g)) = 1 := by
  have hc : (∑ g, ((printedPrimitiveCoefficient g⁻¹ : ℤ) : ℂ) • τ.ρ g) =
      ∑ g, ((printedPrimitiveCoefficient g : ℤ) : ℂ) • τ.ρ g :=
    Finset.sum_congr rfl fun g _ => by rw [printedPrimitiveCoefficient_inverse]
  obtain ⟨e⟩ := iso_barRep τ hchar
  have h := groupRing_conj barRep τ e.symm (fun g => ((printedPrimitiveCoefficient g : ℤ) : ℂ))
  rw [hc, h, finrank_range_conj]
  exact printedBarPrimitive_rank

/-- On a simple representation the central quadratic element acts by a scalar. Source: Serre,
*Linear representations of finite groups* (1977), §2.2 (Schur's lemma) (citation not checked against
the text); `supplier_simple_intertwining_scalar`, `printedQuadraticScalar_central`. -/
theorem central_scalar (σ : FDRep ℂ PrintedReflectionGroup) [Simple σ]
    (c : PrintedReflectionGroup) (hc : ∀ g, c * g = g * c) :
    ∃ t : ℂ, σ.ρ c = t • LinearMap.id := by
  obtain ⟨t, ht⟩ := supplier_simple_intertwining_scalar σ
    (⟨σ.ρ c, fun g => by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hc]⟩ :
      Representation.IntertwiningMap σ.ρ σ.ρ)
  refine ⟨t, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun ψ : Representation.IntertwiningMap σ.ρ σ.ρ => ψ v) ht
  exact h

/-- The quadratic numerator with inverted coefficients is `ρ(z⁻¹) − ρ(z)`.
Source: `printedQuadraticCoefficient_inverse`, `printedQuadraticCoefficient_representation`. -/
theorem quadratic_inverse_representation {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ PrintedReflectionGroup V) :
    (∑ g, ((printedQuadraticCoefficient g⁻¹ : ℤ) : ℂ) • ρ g) =
      ρ printedQuadraticScalar⁻¹ - ρ printedQuadraticScalar := by
  simp only [printedQuadraticCoefficient_inverse, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]
  rw [printedQuadraticCoefficient_representation, neg_sub]

/-- **Other constituents.** A simple `σ` not isomorphic to the conjugate constituent `τ` is killed by
the primitive numerator or has a quadratic scalar different from `i√3`. Source: G34 v1.5
(weil-qsqrt3-v1.5), §3, Lemma 3.3 (citation not checked against the text); Serre, *Linear
representations of finite groups* (1977), §2.2 (Schur's lemma) (citation not checked against the text);
`printedPrimitiveCoefficient_kills_other`, `printedQuadratic_scalar`. -/
theorem other_constituent (τ : FDRep ℂ PrintedReflectionGroup) [Simple τ]
    (hchar : ∀ g, τ.character g = star ((FDRep.of printedRepresentation).character g))
    (σ : FDRep ℂ PrintedReflectionGroup) (hσ : Simple σ) (hne : ¬ Nonempty (σ ≅ τ)) :
    (∑ g, ((printedPrimitiveCoefficient g⁻¹ : ℤ) : ℂ) • σ.ρ g) = 0 ∨
      ∃ μ, μ ≠ HodgeBlocks.WeilAction.omegaC 3 ∧
        (∑ g, ((printedQuadraticCoefficient g⁻¹ : ℤ) : ℂ) • σ.ρ g) = μ • LinearMap.id := by
  obtain ⟨a, ha⟩ := central_scalar σ printedQuadraticScalar printedQuadraticScalar_central
  obtain ⟨b, hb⟩ := central_scalar σ printedQuadraticScalar⁻¹ fun g =>
    (show Commute printedQuadraticScalar g from printedQuadraticScalar_central g).inv_left.eq
  have hq : (∑ g, ((printedQuadraticCoefficient g⁻¹ : ℤ) : ℂ) • σ.ρ g) = (b - a) • LinearMap.id := by
    rw [quadratic_inverse_representation, ha, hb, sub_smul]
  by_cases hμ : b - a = HodgeBlocks.WeilAction.omegaC 3
  · left
    have hc : (∑ g, ((printedPrimitiveCoefficient g⁻¹ : ℤ) : ℂ) • σ.ρ g) =
        ∑ g, ((printedPrimitiveCoefficient g : ℤ) : ℂ) • σ.ρ g :=
      Finset.sum_congr rfl fun g _ => by rw [printedPrimitiveCoefficient_inverse]
    rw [hc]
    have hω : HodgeBlocks.WeilAction.omegaC 3 ≠ 0 :=
      HodgeBlocks.WeilAction.omegaC_ne_zero (by norm_num)
    have hP : printedRepresentation printedQuadraticScalar⁻¹ -
        printedRepresentation printedQuadraticScalar =
          (-HodgeBlocks.WeilAction.omegaC 3) • LinearMap.id := by
      rw [neg_smul, ← printedQuadratic_scalar, printedQuadraticCoefficient_representation, neg_sub]
    apply printedPrimitiveCoefficient_kills_other _ σ.ρ (isIrreducible_of_simple σ)
    · intro f
      apply Representation.IntertwiningMap.ext
      refine LinearMap.ext fun v => ?_
      have h1 : f (σ.ρ printedQuadraticScalar⁻¹ v - σ.ρ printedQuadraticScalar v) =
          HodgeBlocks.WeilAction.omegaC 3 • f v := by
        rw [hb, ha, ← hμ, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
          ← sub_smul, map_smul]
      have h2 : f (σ.ρ printedQuadraticScalar⁻¹ v - σ.ρ printedQuadraticScalar v) =
          (-HodgeBlocks.WeilAction.omegaC 3) • f v := by
        rw [map_sub, f.isIntertwining, f.isIntertwining, ← LinearMap.sub_apply, hP,
          LinearMap.smul_apply, LinearMap.id_apply]
      have h3 : (2 * HodgeBlocks.WeilAction.omegaC 3) • f v = 0 := by
        rw [two_mul, add_smul]
        nth_rewrite 2 [← h1]
        rw [h2, neg_smul, add_neg_cancel]
      rcases smul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero two_ne_zero hω)
      · exact h4
    · intro f
      haveI := barRep_simple
      obtain ⟨e⟩ := iso_barRep τ hchar
      have hβσ : ¬ Nonempty (barRep ≅ σ) := fun ⟨k⟩ => hne ⟨(e ≪≫ k).symm⟩
      exact rfd_intertwining_eq_zero σ barRep hβσ f
  · right
    exact ⟨b - a, hμ, hq⟩

#print axioms primitive_rank
#print axioms other_constituent

end PrintedConjugateConstituent

end HodgeLean.Foundations.Program.G34Native
