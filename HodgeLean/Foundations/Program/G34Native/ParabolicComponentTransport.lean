module

public import HodgeLean.Foundations.Parabolic.Tuple
public import HodgeLean.Foundations.Program.HurwitzPrym

@[expose] public section

/-! # Transport along the retained Hurwitz component -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Foundations.Parabolic
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type*} [Group G] [Field K] [StarRing K]
  [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- Simultaneous conjugation of the based tuple transports the actual parabolic cup pairing.
Source: Dettweiler–Wewers, Variation of local systems and parabolic cohomology,
Israel J. Math. 156 (2006), §2; `conjugationPairing`. -/
theorem parabolic_conjugation_isometry (σ : G →* Matrix ι ι K)
    (hu : ∀ x, (σ x)ᴴ * 1 * σ x = 1) (g : Fin r → G)
    (hp : (List.ofFn g).prod = 1) (a : G) :
    ∃ e : pc_Vpar (pc_tuple σ g) ≃ₗ[K] pc_Vpar (pc_tuple σ (b4_conjTuple a g)),
      ∀ x y, pc_SPar (pc_tuple σ (b4_conjTuple a g)) 1 (e x) (e y) =
        pc_SPar (pc_tuple σ g) 1 x y := by
  let P : (Matrix ι ι K)ˣ := {
    val := σ a
    inv := σ a⁻¹
    val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
    inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
  have hP : ∀ i, pc_tuple σ (b4_conjTuple a g) i * (P : Matrix ι ι K) =
      (P : Matrix ι ι K) * pc_tuple σ g i := by
    intro i
    change σ (a * g i * a⁻¹) * σ a = σ a * σ (g i)
    rw [← map_mul, ← map_mul]
    congr 1
    group
  have hprod : (List.ofFn (pc_tuple σ g)).prod = 1 := by
    change (List.ofFn (fun i => σ (g i))).prod = 1
    have h := congrArg σ hp
    simp only [map_list_prod, List.map_ofFn, map_one] at h
    exact h
  obtain ⟨e, _, he⟩ := conjugationPairing _ _ P hP hprod 1 1
    (by simp only [Matrix.conjTranspose_one]) (fun i => hu (g i)) (hu a)
  exact ⟨e, he⟩

/-- Adjacent-braid isometries and simultaneous conjugation extend to the equivalence relation
of Hurwitz components. The adjacent-braid comparison is an explicit input of its exact shape.
Source: Völklein, Groups as Galois Groups, Ch. 10; Dettweiler–Wewers (2006), §2. -/
theorem parabolic_component_isometry (σ : G →* Matrix ι ι K)
    (hu : ∀ x, (σ x)ᴴ * 1 * σ x = 1)
    (hbraid : ∀ (g : Fin r → G), b4_Nielsen g →
      ∀ a b : Fin r, b.val = a.val + 1 →
        ∃ e : pc_Vpar (pc_tuple σ g) ≃ₗ[K] pc_Vpar (pc_tuple σ (b4_braid a b g)),
          ∀ x y, pc_SPar (pc_tuple σ (b4_braid a b g)) 1 (e x) (e y) =
            pc_SPar (pc_tuple σ g) 1 x y)
    {g g' : Fin r → G} (h : b4_SameComponent g g') (hg : b4_Nielsen g) :
    ∃ e : pc_Vpar (pc_tuple σ g) ≃ₗ[K] pc_Vpar (pc_tuple σ g'),
      ∀ x y, pc_SPar (pc_tuple σ g') 1 (e x) (e y) = pc_SPar (pc_tuple σ g) 1 x y := by
  induction h with
  | rel g g' h =>
    rcases h with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact parabolic_conjugation_isometry σ hu g hg.1 a
    · exact hbraid g hg a b hab
  | refl g => exact ⟨LinearEquiv.refl K _, fun _ _ => rfl⟩
  | symm g g' h ih =>
    have hgn := b4_nielsen_of_sameComponent (Relation.EqvGen.symm _ _ h) hg
    obtain ⟨e, he⟩ := ih hgn
    refine ⟨e.symm, ?_⟩
    intro x y
    simpa only [LinearEquiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
  | trans g g' g'' h h' ih ih' =>
    obtain ⟨e, he⟩ := ih hg
    obtain ⟨e', he'⟩ := ih' (b4_nielsen_of_sameComponent h hg)
    refine ⟨e.trans e', ?_⟩
    intro x y
    exact (he' (e x) (e y)).trans (he x y)

#print axioms parabolic_conjugation_isometry
#print axioms parabolic_component_isometry
end HodgeLean.Foundations.Program.G34Native
