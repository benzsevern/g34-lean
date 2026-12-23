module

public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidParameters

@[expose] public section

/-! # Braid transport on the parabolic quotient -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι] {r : ℕ}

lemma braid_c_other (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (x : Fin r → ι → K) (i : Fin r)
    (hia : i ≠ a) (hib : i ≠ b) :
    pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) i =
      pc_c (pc_tuple σ g) x i := by
  simp only [pc_c_unfold, pc_tuple_unfold, braid_entry_other g a b i hia hib,
    braidParameters_other σ g a b hne x i hia hib]

lemma braid_c_right (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (x : Fin r → ι → K) :
    pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) b =
      pc_c (pc_tuple σ g) x a := by
  simp only [pc_c_unfold, pc_tuple_unfold, braid_entry_right g a b hne, braidParameters_right]

lemma braid_localPart_iff (T : Fin r → Matrix ι ι K) (x : Fin r → ι → K) :
    x ∈ pc_localPart T ↔ ∀ i, pc_c T x i = 0 := by
  change (∀ i, i ∈ Set.univ → (T i - 1) *ᵥ x i = 0) ↔ _
  simp only [Set.mem_univ, forall_const, pc_c_unfold, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero]
  exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩

/-- The update identifies the full local null spaces in both directions.
Source: Dettweiler–Wewers (2006), §2; invertibility of the local monodromy. -/
theorem braidParameters_local_iff (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (x : Fin r → ι → K) :
    braidParameters σ g a b hne x ∈ pc_localPart (pc_tuple σ (b4_braid a b g)) ↔
      x ∈ pc_localPart (pc_tuple σ g) := by
  rw [braid_localPart_iff, braid_localPart_iff]
  constructor
  · intro h
    have ha : pc_c (pc_tuple σ g) x a = 0 := by
      simpa only [braid_c_right] using h b
    have hb : pc_c (pc_tuple σ g) x b = 0 := by
      have hp := braidParameters_pair σ g a b hne x
      rw [h a, h b, ha, Matrix.mulVec_zero, add_zero, zero_add] at hp
      apply (braidCoefficientAction σ (g a)).injective
      change σ (g a) *ᵥ pc_c (pc_tuple σ g) x b = σ (g a) *ᵥ 0
      rw [← hp, Matrix.mulVec_zero]
    intro i
    by_cases hia : i = a
    · subst i; exact ha
    by_cases hib : i = b
    · subst i; exact hb
    simpa only [braid_c_other σ g a b hne x i hia hib] using h i
  · intro h
    have hb : pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) b = 0 := by
      rw [braid_c_right, h a]
    have ha : pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) a = 0 := by
      have hp := braidParameters_pair σ g a b hne x
      simpa only [hb, h a, h b, Matrix.mulVec_zero, add_zero] using hp
    intro i
    by_cases hia : i = a
    · subst i; exact ha
    by_cases hib : i = b
    · subst i; exact hb
    rw [braid_c_other σ g a b hne x i hia hib, h i]

lemma braid_submodule_map {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (p : Submodule K M)
    (q : Submodule K N) (h : ∀ x, e x ∈ q ↔ x ∈ p) : p.map e.toLinearMap = q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mpr hx
  · intro hy
    exact ⟨e.symm y, (h _).mp (by simpa only [e.apply_symm_apply] using hy),
      e.apply_symm_apply y⟩

lemma braidParameters_trivial_map (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) :
    (pc_trivialPart (pc_tuple σ g)).map (braidParameters σ g a b hne).toLinearMap =
      pc_trivialPart (pc_tuple σ (b4_braid a b g)) := by
  simp only [pc_trivialPart_unfold]
  rw [Submodule.map_sup]
  congr 1
  · apply braid_submodule_map
    intro x
    constructor
    · rintro ⟨v, hv⟩
      have he : braidParameters σ g a b hne x = fun _ => v := hv.symm
      have hx : x = fun _ => v := (braidParameters σ g a b hne).injective
        (he.trans (braidParameters_constant σ g a b hne v).symm)
      exact ⟨v, hx.symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, (braidParameters_constant σ g a b hne v).symm⟩
  · exact braid_submodule_map _ _ _ (braidParameters_local_iff σ g a b hne)

/-- Restriction of the parameter update to the actual cocycle kernels.
Source: `braidParameters_relation`. -/
def braidCocycles (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b) :
    pc_Z (pc_tuple σ g) ≃ₗ[K] pc_Z (pc_tuple σ (b4_braid a b g)) :=
  (braidParameters σ g a b hne).ofSubmodules _ _ (braid_submodule_map _ _ _ (by
    intro x
    change pc_relation _ _ = 0 ↔ pc_relation _ _ = 0
    rw [braidParameters_relation σ g a b hab hne]))

/-- The induced equivalence on the original parabolic quotients.
Source: Dettweiler–Wewers (2006), §2; passage through the coboundary and local null spaces. -/
def braidQuotient (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b) :
    pc_Vpar (pc_tuple σ g) ≃ₗ[K] pc_Vpar (pc_tuple σ (b4_braid a b g)) :=
  Submodule.Quotient.equiv _ _ (braidCocycles σ g a b hab hne)
    (braid_submodule_map _ _ _ (by
      intro x
      change braidParameters σ g a b hne x.1 ∈ pc_trivialPart _ ↔ x.1 ∈ pc_trivialPart _
      rw [← braidParameters_trivial_map σ g a b hne,
        Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]))

lemma braidQuotient_mk (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b) (x : pc_Z (pc_tuple σ g)) :
    braidQuotient σ g a b hab hne (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (braidCocycles σ g a b hab hne x) := rfl

#print axioms braidParameters_local_iff
#print axioms braidCocycles
#print axioms braidQuotient
end HodgeLean.Foundations.Program.G34Native
