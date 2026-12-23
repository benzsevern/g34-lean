module

public import HodgeLean.Foundations.Program.PrymVariationCentreOrbit
public import HodgeLean.Foundations.Program.PrymVariationCentreCharacters
public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover

@[expose] public section

/-! # Chevalley–Weil on a sphere cover for an arbitrary finite group

The rotation, orbit-weight and finite-formula arguments retain the same cover and group.
-/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
variable {G : Type} [Group G] [Fintype G]

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_invariantForms_eq_bot (C : Type) [TopologicalSpace C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] [MulAction G C]
    [FaithfulSMul G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x))
    (p : C → OnePoint ℂ)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p)
    (hs : Function.Surjective p)
    (hgal : b4_IsGaloisCover G p) :
    b4_invariantForms ℂ C G = ⊥ := by
  letI : Nonempty C := ⟨Classical.choose (hs default)⟩
  letI : FiniteDimensional ℂ (b3_HolForm ℂ C) :=
    b3_holForm_finiteDimensional (C := C) (by simp)
  letI : FiniteDimensional ℂ (b4_invariantForms ℂ C G) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hfin : Module.finrank ℂ (b4_invariantForms ℂ C G) = 0 := by
    calc
      Module.finrank ℂ (b4_invariantForms ℂ C G) =
          Module.finrank ℂ (b3_HolForm ℂ (OnePoint ℂ)) := by
            exact b4_invariantForms_galois (by simp) (by simp) hG p hp hgal
      _ = 0 := b4b_sphere_genus
  exact Submodule.finrank_eq_zero.mp hfin

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
noncomputable def galoisCW_rotationGenerator (C : Type) [TopologicalSpace C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] [MulAction G C]
    [FaithfulSMul G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x))
    (x : C) : G :=
  Classical.choose (b4_exists_rotGen (by simp) hG x)

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_rotationGenerator_isRotGen (C : Type) [TopologicalSpace C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] [MulAction G C]
    [FaithfulSMul G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x))
    (x : C) : b4_IsRotGen ℂ x (galoisCW_rotationGenerator C hG x) :=
  Classical.choose_spec (b4_exists_rotGen (by simp) hG x)

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_rotationGenerator_eq (C : Type) [TopologicalSpace C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] [MulAction G C]
    [FaithfulSMul G C]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x))
    (x : C) (g : G) (hg : b4_IsRotGen ℂ x g) :
    galoisCW_rotationGenerator C hG x = g := by
  exact b4_rotGen_unique (by simp) hG x _ _
    (galoisCW_rotationGenerator_isRotGen C hG x) hg



section Surface
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [MulAction G C] [FaithfulSMul G C]
  (hG : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x))

include hG

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_der_mul_at (x : C) (g h : G) :
    b4cov_der ℂ x (g * h) =
      (b4cov_der ℂ (h • x) g).comp (b4cov_der ℂ x h) := by
  have hf : (fun z : C ↦ (g * h) • z) =
      (fun z : C ↦ g • z) ∘ (fun z : C ↦ h • z) := funext (mul_smul g h)
  rw [b4cov_der, hf]
  exact mfderiv_comp x (((hG g) _).mdifferentiableAt (by simp))
    (((hG h) _).mdifferentiableAt (by simp))

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_rotGen_conjugate (x : C) (h : G)
    (hh : b4_IsRotGen ℂ x h) (g : G) :
    b4_IsRotGen ℂ (g • x) (g * h * g⁻¹) := by
  have hord : orderOf (g * h * g⁻¹) = orderOf h := by
    simpa only [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq h
  have hcard : Nat.card (MulAction.stabilizer G (g • x)) =
      Nat.card (MulAction.stabilizer G x) :=
    Nat.card_congr (MulAction.stabilizerEquivStabilizer (g := g) rfl).toEquiv.symm
  refine ⟨?_, hord.trans (hh.2.1.trans hcard.symm), ?_⟩
  · simp only [mul_smul, inv_smul_smul, hh.1]
  · intro v
    rw [hord]
    let k := g * h * g⁻¹
    have hrel : k * g = g * h := by dsimp [k]; group
    have hchain : (b4cov_der ℂ (g • x) k).comp (b4cov_der ℂ x g) =
        (b4cov_der ℂ x g).comp (b4cov_der ℂ x h) := by
      rw [← galoisCW_der_mul_at C hG x k g, hrel, galoisCW_der_mul_at C hG x g h, hh.1]
    let c := b4cov_scal (by simp : Module.finrank ℂ ℂ = 1) g x
    have hc : c ≠ 0 := b4cov_scal_ne_zero (by simp) hG g x
    have hgv (u : ℂ) : b4cov_der ℂ x g u = c • u :=
      b4cov_mfderiv_smul_apply (by simp) g x u
    have he := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L v) hchain
    change b4cov_der ℂ (g • x) k (b4cov_der ℂ x g v) =
      b4cov_der ℂ x g (b4cov_der ℂ x h v) at he
    have he' : c • b4cov_der ℂ (g • x) k v =
        c • (Complex.exp (2 * Real.pi * Complex.I / (orderOf h : ℂ)) • v) := by
      calc
        c • b4cov_der ℂ (g • x) k v = b4cov_der ℂ (g • x) k (c • v) :=
          (map_smul _ c v).symm
        _ = b4cov_der ℂ (g • x) k (b4cov_der ℂ x g v) := by rw [hgv]
        _ = b4cov_der ℂ x g (b4cov_der ℂ x h v) := he
        _ = c • (Complex.exp (2 * Real.pi * Complex.I / (orderOf h : ℂ)) • v) := by
          rw [hgv]
          exact congrArg (fun u : ℂ ↦ c • u) (hh.2.2 v)
    exact (smul_right_injective _ hc) he'

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_rotationGenerator_smul (x : C) (g : G) :
    galoisCW_rotationGenerator C hG (g • x) =
      g * galoisCW_rotationGenerator C hG x * g⁻¹ := by
  exact galoisCW_rotationGenerator_eq C hG (g • x) _
    (galoisCW_rotGen_conjugate C hG x _ (galoisCW_rotationGenerator_isRotGen C hG x) g)

end Surface

section Surface
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [MulAction G C] [FaithfulSMul G C]
  (hG : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x))
  (p : C → OnePoint ℂ) (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p)
  (hgal : b4_IsGaloisCover G p)
include hp hgal

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_rotation_ne_one_mem_branch (x : C)
    (hx : galoisCW_rotationGenerator C hG x ≠ 1) : p x ∈ b4_branchSet ℂ ℂ p := by
  have hr := galoisCW_rotationGenerator_isRotGen C hG x
  have ho : 2 ≤ orderOf (galoisCW_rotationGenerator C hG x) := by
    have hpos := orderOf_pos (galoisCW_rotationGenerator C hG x)
    have hne : orderOf (galoisCW_rotationGenerator C hG x) ≠ 1 := by
      exact fun he ↦ hx (orderOf_eq_one_iff.mp he)
    omega
  refine ⟨x, ?_, rfl⟩
  change 2 ≤ b4_ramIndex ℂ ℂ p x
  rw [b4cov_ramIndex_galois (by simp) (by simp) hG p hp hgal x, ← hr.2.1]
  exact ho

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_branch_weighted_sum {n : ℕ} (q : Fin n → OnePoint ℂ)
    (hq : Function.Injective q) (r : Fin n → G)
    (hbranch : b4_branchSet ℂ ℂ p = Set.range q)
    (hrot : ∀ i, ∃ x : C, p x = q i ∧ b4_IsRotGen ℂ x (r i))
    (a : G → ℝ) (ha1 : a 1 = 0)
    (hac : ∀ g h : G, a (g * h * g⁻¹) = a h) :
    (∑ᶠ x : C, (Nat.card (MulAction.stabilizer G x) : ℝ) /
      Fintype.card G * a (galoisCW_rotationGenerator C hG x)) = ∑ i, a (r i) := by
  classical
  choose x hpx hrx using hrot
  have hxrot (i : Fin n) : galoisCW_rotationGenerator C hG (x i) = r i :=
    galoisCW_rotationGenerator_eq C hG (x i) (r i) (hrx i)
  have hd : Pairwise (fun i j ↦ Disjoint (MulAction.orbit G (x i)) (MulAction.orbit G (x j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨g, rfl⟩ := hyi
    obtain ⟨h, hh⟩ := hyj
    apply hij
    apply hq
    calc
      q i = p (x i) := (hpx i).symm
      _ = p (g • x i) := (hgal.1 g (x i)).symm
      _ = p (h • x j) := congrArg p hh.symm
      _ = p (x j) := hgal.1 h (x j)
      _ = q j := hpx j
  have hs : Function.support (fun y : C ↦ a (galoisCW_rotationGenerator C hG y)) ⊆
      ⋃ i, MulAction.orbit G (x i) := by
    intro y hy
    have hyne : galoisCW_rotationGenerator C hG y ≠ 1 := by
      intro he
      apply hy
      change a (galoisCW_rotationGenerator C hG y) = 0
      rw [he, ha1]
    have hb := galoisCW_rotation_ne_one_mem_branch C hG p hp hgal y hyne
    rw [hbranch] at hb
    obtain ⟨i, hi⟩ := hb
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    exact hgal.2 (x i) y ((hpx i).trans hi)
  have h := b63d_weighted_orbits_sum
    (fun y : C ↦ a (galoisCW_rotationGenerator C hG y))
    (fun g y ↦ by rw [galoisCW_rotationGenerator_smul C hG y g, hac]) x hd hs
  simpa only [hxrot] using h

end Surface

section Cover
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [MulAction G C] [FaithfulSMul G C]
  (hG : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x))
  (p : C → OnePoint ℂ) (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p)
  (hs : Function.Surjective p) (hgal : b4_IsGaloisCover G p)
  {n : ℕ} (q : Fin n → OnePoint ℂ) (hq : Function.Injective q) (r : Fin n → G)
  (hbranch : b4_branchSet ℂ ℂ p = Set.range q)
  (hrot : ∀ i, ∃ x : C, p x = q i ∧ b4_IsRotGen ℂ x (r i))
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G W) [ρ.IsIrreducible]
  (hρ : ∃ (g : G) (v : W), ρ g v ≠ v)
include hG hp hs hgal hq hbranch hrot hρ

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_finite_holoCW :
    (Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_formAct ℂ (C := C) g)
      (b3_HolForm ℂ C)) : ℝ) = ∑ i, b4_age (ρ (r i)) - Module.finrank ℂ W := by
  rw [b4_chevalleyWeil_holo (by simp) hG
    (galoisCW_invariantForms_eq_bot C hG p hp hs hgal)
    (galoisCW_rotationGenerator C hG) (galoisCW_rotationGenerator_isRotGen C hG) ρ hρ]
  rw [galoisCW_branch_weighted_sum C hG p hp hgal q hq r hbranch hrot
    (fun g ↦ b4_age (ρ g)) (HurwitzPrymRex_age_one ρ).1
    (b63d_rep_age_conjugate ρ)]

/-- Finite-group sphere-cover Chevalley–Weil comparison.
Source: Chevalley–Weil (1934); Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem galoisCW_finite_topCW :
    (Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := C) g) ⊤) : ℝ) =
      (∑ i, (Module.finrank ℂ (LinearMap.range (ρ (r i) - LinearMap.id)) : ℝ)) -
        2 * Module.finrank ℂ W := by
  rw [b4_chevalleyWeil_top (by simp) hG
    (galoisCW_invariantForms_eq_bot C hG p hp hs hgal)
    (galoisCW_rotationGenerator C hG) (galoisCW_rotationGenerator_isRotGen C hG) ρ hρ]
  apply congrArg (fun z : ℝ ↦ z - 2 * Module.finrank ℂ W)
  refine galoisCW_branch_weighted_sum C hG p hp hgal q hq r hbranch hrot
    (fun g ↦ (Module.finrank ℂ (LinearMap.range (ρ g - LinearMap.id)) : ℝ)) ?_ ?_
  · change (Module.finrank ℂ (LinearMap.range (ρ 1 - LinearMap.id)) : ℝ) = 0
    have he : ρ 1 - LinearMap.id = 0 := by rw [map_one]; exact sub_self _
    have hz := congrArg (fun f : W →ₗ[ℂ] W ↦ (Module.finrank ℂ (LinearMap.range f) : ℝ)) he
    exact hz.trans (by simp)
  · intro g h
    rw [b63d_rep_rank_conjugate]

end Cover

#print axioms galoisCW_invariantForms_eq_bot
#print axioms galoisCW_rotationGenerator
#print axioms galoisCW_rotationGenerator_isRotGen
#print axioms galoisCW_rotationGenerator_eq
#print axioms galoisCW_der_mul_at
#print axioms galoisCW_rotGen_conjugate
#print axioms galoisCW_rotationGenerator_smul
#print axioms galoisCW_rotation_ne_one_mem_branch
#print axioms galoisCW_branch_weighted_sum
#print axioms galoisCW_finite_holoCW
#print axioms galoisCW_finite_topCW
end HodgeLean.Foundations.Program.G34Native
