module

public import HodgeLean.Foundations.Program.RelativeTorusThetaPeriodProofs
import HodgeLean.Foundations.Program.RelativeTorusAlg

/-! # Relative theta period

Implication from a nondegenerate alternating pairing to integral markings and from a flat marking to normalized periods.
The local coordinate construction is the consumer.
-/

@[expose] public section

noncomputable section

open Manifold
open scoped BigOperators ContDiff TensorProduct Topology

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

namespace RelativeTorusThetaPeriod

/-- Choose an integral basis for a nondegenerate alternating pairing.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.1–4.2. -/
theorem integral_polarization_marking
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (Q : LinearMap.BilinForm ℤ Λ)
    (hAlt : ∀ x, Q x x = 0)
    (hNondeg : ∀ x, (∀ y, Q x y = 0) → x = 0)
    (g : ℕ) (hg : Module.finrank ℤ Λ = 2 * g) :
    ∃ (d : Fin g → ℕ) (marking : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] Λ),
      (∀ i, 0 < d i) ∧ ∀ m n m' n',
        Q (marking (m, n)) (marking (m', n')) =
          ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i) :=
  integral_polarization_marking_aux Λ Q hAlt hNondeg g hg

example
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (Q : LinearMap.BilinForm ℤ Λ)
    (hAlt : ∀ x, Q x x = 0)
    (hNondeg : ∀ x, (∀ y, Q x y = 0) → x = 0)
    (g : ℕ) (hg : Module.finrank ℤ Λ = 2 * g) :
    ∃ (d : Fin g → ℕ) (marking : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] Λ),
      (∀ i, 0 < d i) ∧ ∀ m n m' n',
        Q (marking (m, n)) (marking (m', n')) =
          ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i) :=
  integral_polarization_marking Λ Q hAlt hNondeg g hg

/-- Normalize the periods along a flat integral marking.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.2. -/
theorem normalize_flat_polarization_marking
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    {g : ℕ} (U : TopologicalSpace.Opens B) (hU : IsSimplyConnected (U : Set B))
    (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (marking : ∀ b : U, ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] L.fiber b)
    (hFlat : ∀ (b₁ b₂ : U) v,
      L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (marking b₁ v) =
        marking b₂ v)
    (hPair : ∀ (b : U) m n m' n',
      Q b (marking b (m, n)) (marking b (m', n')) =
        ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i)) :
    ∃ P : b2_NormalizedThetaPeriods (E := E) L F Q g U, P.marking = marking :=
  normalize_flat_polarization_marking_aux L F Q hT U hU d hd marking hFlat hPair

example
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    {g : ℕ} (U : TopologicalSpace.Opens B) (hU : IsSimplyConnected (U : Set B))
    (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (marking : ∀ b : U, ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] L.fiber b)
    (hFlat : ∀ (b₁ b₂ : U) v,
      L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (marking b₁ v) =
        marking b₂ v)
    (hPair : ∀ (b : U) m n m' n',
      Q b (marking b (m, n)) (marking b (m', n')) =
        ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i)) :
    ∃ P : b2_NormalizedThetaPeriods (E := E) L F Q g U, P.marking = marking :=
  normalize_flat_polarization_marking L F Q hT U hU d hd marking hFlat hPair

/-- Evaluate the period columns, ordered pairing, and Riemann sign on the
standard square lattice. The period functional lifts through the Hodge quotient. -/
example :
    ∃ period : ((ℂ ⊗[ℤ] (Fin 2 → ℤ)) ⧸ b2_stdF) →ₗ[ℂ] ℂ,
      period (b2_latticeMap (Fin 2 → ℤ) b2_stdF (Pi.single 0 1)) = 1 ∧
      period (b2_latticeMap (Fin 2 → ℤ) b2_stdF (Pi.single 1 1)) = Complex.I ∧
      b2_stdForm (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
      let v := (-Complex.I) • b2a_stdVec
      b2a_pi v = ![-Complex.I, 1] ∧ v ∈ b2_stdF ∧
        (Complex.I * b2_stdForm.baseChange ℂ v (b2_conj _ v)).re = 2 := by
  let p : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.proj 0 + Complex.I • LinearMap.proj 1
  have hp : (p.comp b2a_pi.toLinearMap) b2a_stdVec = 0 := by
    change p (b2a_pi b2a_stdVec) = 0
    rw [b2a_stdVec_pi]
    change 1 + Complex.I * Complex.I = 0
    linear_combination Complex.I_sq
  let period : ((ℂ ⊗[ℤ] (Fin 2 → ℤ)) ⧸ b2_stdF) →ₗ[ℂ] ℂ :=
    b2_stdF.liftQ (p.comp b2a_pi.toLinearMap) (by
      exact (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hp))))
  refine ⟨period, ?_, ?_, ?_, ?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  · change (b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 0 1) 0) +
      Complex.I * (b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 0 1) 1) = 1
    simp [b2a_pi_tmul, Pi.single_apply]
  · change (b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 1 1) 0) +
      Complex.I * (b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 1 1) 1) = Complex.I
    simp [b2a_pi_tmul, Pi.single_apply]
  · simp [b2a_stdForm_apply, Pi.single_apply]
  · rw [map_smul, b2a_stdVec_pi]
    ext i
    fin_cases i
    · simp
    · simp [neg_mul, ← pow_two, Complex.I_sq]
  · have hpair : b2_stdForm.baseChange ℂ b2a_stdVec (b2_conj _ b2a_stdVec) =
        -2 * Complex.I := by
      rw [b2a_stdVec_conj]
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
        b2a_stdForm_apply]
      simp [Pi.single_apply]
      <;> ring
    rw [b2a_conj_smul, map_smul, map_smul, LinearMap.smul_apply, hpair]
    simp only [smul_eq_mul, map_neg, Complex.conj_I, neg_neg]
    rw [show Complex.I * (Complex.I * (-Complex.I * (-2 * Complex.I))) = (2 : ℂ) by
      linear_combination 2 * (Complex.I ^ 2 - 1) * Complex.I_sq]
    norm_num

/-- Evaluate the normalized period and pairing equations on the degree-two generators. -/
example :
    let p : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
      (2 : ℂ) • LinearMap.proj 0 + Complex.I • LinearMap.proj 1
    let F := LinearMap.ker (p.comp b2a_pi.toLinearMap)
    let coord := F.liftQ (p.comp b2a_pi.toLinearMap) le_rfl
    let q : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := (2 : ℤ) • b2_stdForm
    let e₀ := Pi.single (0 : Fin 2) (1 : ℤ)
    let e₁ := Pi.single (1 : Fin 2) (1 : ℤ)
    let d : Fin 1 → ℕ := fun _ ↦ 2
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ Complex.I
    let rhs (m n : Fin 1 → ℤ) := (d 0 : ℂ) * (m 0 : ℂ) + ∑ j, Ω 0 j * (n j : ℂ)
    coord (b2_latticeMap (Fin 2 → ℤ) F e₀) = rhs 1 0 ∧ rhs 1 0 = 2 ∧
      coord (b2_latticeMap (Fin 2 → ℤ) F e₁) = rhs 0 1 ∧ rhs 0 1 = Complex.I ∧
      q e₀ e₁ = (∑ i : Fin 1, (d i : ℤ) * (1 * 1 - 0 * 0)) ∧ q e₀ e₁ = 2 := by
  dsimp only
  refine ⟨?_, by simp, ?_, by simp, ?_, ?_⟩
  · change 2 * b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 0 1) 0 +
      Complex.I * b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 0 1) 1 = _
    simp [b2a_pi_tmul, Pi.single_apply]
  · change 2 * b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 1 1) 0 +
      Complex.I * b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] Pi.single 1 1) 1 = _
    simp [b2a_pi_tmul, Pi.single_apply]
  · simp [LinearMap.smul_apply, b2a_stdForm_apply, Pi.single_apply]
  · simp [LinearMap.smul_apply, b2a_stdForm_apply, Pi.single_apply]

/-- The type-two block has degree two in the standard marking. -/
example :
    let q : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := (2 : ℤ) • b2_stdForm
    q (Pi.single 0 1) (Pi.single 1 1) = 2 ∧
      q (Pi.single 1 1) (Pi.single 0 1) = -2 ∧
      (∀ v, q v v = 0) ∧ (∀ v, (∀ w, q v w = 0) → v = 0) := by
  simp only [LinearMap.smul_apply, smul_eq_mul, b2a_stdForm_apply]
  refine ⟨by simp [Pi.single_apply], by simp [Pi.single_apply], fun v ↦ by ring, ?_⟩
  intro v h
  have hm := h (Pi.single 1 1)
  have hn := h (Pi.single 0 1)
  simp only [Pi.single_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, sub_zero, zero_sub,
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hm hn
  funext i
  fin_cases i
  · exact hm
  · change v 1 = 0
    omega

end RelativeTorusThetaPeriod

end HodgeLean.Foundations.Program
