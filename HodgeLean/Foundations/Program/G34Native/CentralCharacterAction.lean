module

public import HodgeLean.Foundations.RepFoundationsCharacters

@[expose] public section

/-! # Central character sums on irreducible complex representations -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {G V W : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The unnormalized central character selector in a specified representation.
Source: Serre, Linear Representations of Finite Groups, §§2.6, 6. -/
def centralCharacterAction (ρ : Representation ℂ G V) (τ : Representation ℂ G W) : W →ₗ[ℂ] W :=
  ∑ g, LinearMap.trace ℂ V (ρ g⁻¹) • τ g

/-- Trace of the selected inverse matrix is invariant under conjugation.
Source: invariance of trace under conjugation; Serre, §2.6. -/
theorem inverseCharacter_conj (ρ : Representation ℂ G V) (g h : G) :
    LinearMap.trace ℂ V (ρ (h⁻¹ * g * h)⁻¹) = LinearMap.trace ℂ V (ρ g⁻¹) := by
  simp only [mul_inv_rev, inv_inv, map_mul]
  rw [← mul_assoc, LinearMap.trace_mul_cycle, ← map_mul, ← map_mul, mul_inv_cancel, one_mul]

/-- The central character sum commutes with the entire group action.
Source: conjugation invariance of the character; Serre, §§2.6, 6. -/
def centralCharacterIntertwiner (ρ : Representation ℂ G V) (τ : Representation ℂ G W) :
    Representation.IntertwiningMap τ τ where
  toLinearMap := centralCharacterAction ρ τ
  isIntertwining' h := by
    ext w
    simp only [centralCharacterAction, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul]
    let e : G ≃ G := (Equiv.mulLeft h⁻¹).trans (Equiv.mulRight h)
    refine Fintype.sum_equiv e _ _ fun g ↦ ?_
    change _ = LinearMap.trace ℂ V (ρ (h⁻¹ * g * h)⁻¹) •
      (τ h (τ (h⁻¹ * g * h) w))
    rw [inverseCharacter_conj]
    congr 1
    change (τ g * τ h) w = (τ h * τ (h⁻¹ * g * h)) w
    rw [← map_mul, ← map_mul]
    congr 2
    group

/-- Schur's scalar, with its normalization determined by the character inner product.
Source: Serre, §§2.6, 6; Schur's lemma and character orthogonality. -/
theorem centralCharacterAction_scalar (ρ : Representation ℂ G V)
    (τ : Representation ℂ G W) [τ.IsIrreducible] :
    ∃ c : ℂ, centralCharacterAction ρ τ = c • LinearMap.id ∧
      c * (Module.finrank ℂ W : ℂ) =
        (Fintype.card G : ℂ) *
          (Module.finrank ℂ (Representation.IntertwiningMap ρ τ) : ℂ) := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := τ)).surjective (centralCharacterIntertwiner ρ τ)
  have he : centralCharacterAction ρ τ = c • LinearMap.id := by
    have := congrArg Representation.IntertwiningMap.toLinearMap hc
    exact this.symm
  refine ⟨c, he, ?_⟩
  have ht := congrArg (LinearMap.trace ℂ W) he
  simp only [centralCharacterAction, map_sum, map_smul, LinearMap.trace_id,
    smul_eq_mul] at ht
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hi := HodgeLean.Foundations.rfd_finrank_intertwiningMap ρ τ
  rw [Finset.sum_congr rfl (fun g _ ↦ mul_comm _ _), ht] at hi
  calc c * (Module.finrank ℂ W : ℂ) =
      (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ *
        (c * (Module.finrank ℂ W : ℂ))) := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    _ = _ := by rw [← hi]

/-- The central character selector annihilates an inequivalent irreducible representation.
Source: Serre, §§2.6, 6; character orthogonality. -/
theorem centralCharacterAction_eq_zero (ρ : Representation ℂ G V)
    (τ : Representation ℂ G W) [τ.IsIrreducible]
    (h : ∀ f : Representation.IntertwiningMap ρ τ, f = 0) :
    centralCharacterAction ρ τ = 0 := by
  have : Subsingleton (Representation.IntertwiningMap ρ τ) :=
    ⟨fun f g ↦ (h f).trans (h g).symm⟩
  obtain ⟨c, hc, hn⟩ := centralCharacterAction_scalar ρ τ
  have hzero : Module.finrank ℂ (Representation.IntertwiningMap ρ τ) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hzero, Nat.cast_zero, mul_zero] at hn
  have hd : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    have hW : Nontrivial W := by
      by_contra hh
      have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hh
      have hs : (⊥ : Subrepresentation τ) = ⊤ := by
        apply Subrepresentation.ext
        exact Submodule.eq_top_iff'.mpr fun x ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _
      exact bot_ne_top hs
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos))
  rw [(mul_eq_zero.mp hn).resolve_right hd, zero_smul] at hc
  exact hc

/-- Orthogonality stated in the direction used by the primitive-factor consumer.
Source: Serre, §§2.6, 6; Schur's lemma.
-/
theorem centralCharacterAction_eq_zero_of_reverse (ρ : Representation ℂ G V)
    (τ : Representation ℂ G W) [ρ.IsIrreducible] [τ.IsIrreducible]
    (h : ∀ f : Representation.IntertwiningMap τ ρ, f = 0) :
    centralCharacterAction ρ τ = 0 := by
  apply centralCharacterAction_eq_zero
  intro f
  by_contra hf
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  let e := f.ofBijective hb
  have hz := h e.symm.toIntertwiningMap
  have hv (v : V) : v = 0 := by
    have he := congrArg (fun F : Representation.IntertwiningMap τ ρ ↦ F (e v)) hz
    change e.symm (e v) = 0 at he
    simpa using he
  apply hf
  ext v
  rw [hv v, map_zero]
  rfl

/-- Multiplying the selector by its irreducible representation dimension gives group order times identity.
Source: Serre, §§2.6, 6; Schur orthogonality.
-/
theorem centralCharacterAction_self (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    (Module.finrank ℂ V : ℂ) • centralCharacterAction ρ ρ =
      (Fintype.card G : ℂ) • LinearMap.id := by
  obtain ⟨c, hc, hn⟩ := centralCharacterAction_scalar ρ ρ
  rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one, mul_one] at hn
  rw [hc, smul_smul, mul_comm, hn]

#print axioms centralCharacterAction_eq_zero
#print axioms centralCharacterAction_self
end HodgeLean.Foundations.Program.G34Native
