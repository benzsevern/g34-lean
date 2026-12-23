module

public import HodgeLean.Foundations.CMSplitting
public import HodgeLean.Foundations.PolynomialOperatorTransport
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section



/-! # Proofs for the G32 representation stages E and G

One auxiliary declaration per statement of `G32RepTransport.lean`: the restriction multiplicity
as an eigenspace dimension (stage E), and the transport of `U` to the primitive part of a
supplier with the complementary-line input `hco` of `g32c_gamma_invariant_of` (stage G).
-/

noncomputable section
set_option maxHeartbeats 400000

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations

namespace HodgeLean.Foundations

end HodgeLean.Foundations

namespace HodgeLean.Foundations.Program

variable {A : g32t_Sixfold}

/-! ### Base change of kernels -/

/-- Every element of `ℚ(μ_m)` is a polynomial in `ζ`. -/
theorem g32rep_exists_aeval_zeta (S : g32p_Supplier) (a : cyc_Field S.m) :
    ∃ p : Polynomial ℚ, Polynomial.aeval (g32p_zeta S) p = a := by
  have h := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ)
    (IsCyclotomicExtension.zeta_spec S.m ℚ (cyc_Field S.m))
  have ha : a ∈ Algebra.adjoin ℚ {g32p_zeta S} := by
    rw [g32p_zeta, h]
    exact Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨p, hp⟩ := ha
  exact ⟨p, hp⟩

/-- A generator of `H′` modulo `ker χ`. -/
theorem g32rep_exists_gen (S : g32p_Supplier) :
    ∃ h₀ : S.H, S.χ h₀ = Multiplicative.ofAdd 1 ∧ g32p_fieldValue S h₀ = g32p_zeta S := by
  obtain ⟨h₀, hh₀⟩ := S.surjective (Multiplicative.ofAdd 1)
  refine ⟨h₀, hh₀, ?_⟩
  have : Fact (1 < S.m) := ⟨by have := S.three_le; omega⟩
  rw [g32p_fieldValue, hh₀, toAdd_ofAdd, ZMod.val_one, pow_one]

section Char

variable (X : g32p_Cover A) (S : g32p_Supplier) (χc : S.H →* ℂˣ)
  (hχc : ∀ h, ((χc h : ℂˣ) : ℂ) = g32p_root S.m ^ (Multiplicative.toAdd (S.χ h)).val)

end Char

section Complement

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {m h : ℕ} [NeZero m]

/-- The eigenspaces of distinct embeddings are independent. -/
theorem g32rep_eigenspace_iSupIndep (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) :
    iSupIndep (cyc_eigenspace e) := by
  let ζ := IsCyclotomicExtension.zeta m ℚ (cyc_Field m)
  have hinj : Function.Injective (fun t : cyc_Field m →ₐ[ℚ] ℂ => t ζ) := by
    intro t s h1
    refine AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top
      (IsCyclotomicExtension.zeta_spec m ℚ (cyc_Field m))) ?_
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact h1
  exact ((Module.End.eigenspaces_iSupIndep ((cyc_scalar e ζ).baseChange ℂ)).comp hinj).mono
    fun t => iInf_le _ ζ

variable [Module.Finite ℚ V]

omit [NeZero m] in
theorem g32rep_finrank_eigenspace (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (t : cyc_Field m →ₐ[ℚ] ℂ) :
    Module.finrank ℂ ↥(cyc_eigenspace e t) = h := by
  have h1 := spec_a2a_finrank (cyc_rep e) t
  have h2 : Module.finrank ℚ V = h * Module.finrank ℚ (cyc_Field m) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    simp
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos (h1.trans h2)

theorem g32rep_finrank_field : Module.finrank ℚ (cyc_Field m) = m.totient :=
  IsCyclotomicExtension.finrank (cyc_Field m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))

theorem g32rep_finrank_coSum (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (t : cyc_Field m →ₐ[ℚ] ℂ) :
    Module.finrank ℂ ↥(⨆ (s) (_ : s ≠ t), cyc_eigenspace e s) = h * (m.totient - 1) := by
  classical
  have hind : iSupIndep fun s : {s : cyc_Field m →ₐ[ℚ] ℂ // s ≠ t} => cyc_eigenspace e s.1 :=
    (g32rep_eigenspace_iSupIndep e).comp Subtype.val_injective
  have e1 : (⨆ (s) (_ : s ≠ t), cyc_eigenspace e s) =
      ⨆ s : {s : cyc_Field m →ₐ[ℚ] ℂ // s ≠ t}, cyc_eigenspace e s.1 := iSup_subtype'
  rw [e1, Submodule.iSup_eq_range_dfinsupp_lsum,
    LinearMap.finrank_range_of_inj hind.dfinsupp_lsum_injective]
  have e2 : Module.finrank ℂ (Π₀ s : {s : cyc_Field m →ₐ[ℚ] ℂ // s ≠ t},
      ↥(cyc_eigenspace e s.1)) = ∑ s : {s : cyc_Field m →ₐ[ℚ] ℂ // s ≠ t},
        Module.finrank ℂ ↥(cyc_eigenspace e s.1) :=
    Module.finrank_directSum ℂ _
  rw [e2]
  simp only [g32rep_finrank_eigenspace, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : Fintype.card {s : cyc_Field m →ₐ[ℚ] ℂ // s ≠ t} = m.totient - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, AlgHom.card ℚ (cyc_Field m) ℂ, g32rep_finrank_field]
  rw [hcard, mul_comm]

end Complement

end HodgeLean.Foundations.Program
