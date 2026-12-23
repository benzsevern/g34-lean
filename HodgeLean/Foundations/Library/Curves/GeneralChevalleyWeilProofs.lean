module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CoverChevalleyWeil
public import HodgeLean.Foundations.Program.PrymSelectedRealizationCharactersInterfaces

@[expose] public section

noncomputable section
open scoped Manifold ContDiff TensorProduct
open Module

namespace HodgeLean.Foundations.Program.G34Native

namespace GeneralChevalleyWeilProofs

/-- The trace of an endomorphism preserving two complementary subspaces is the sum of the
traces of its restrictions. -/
theorem trace_eq_add_of_isCompl {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {p q : Submodule ℂ V} (h : IsCompl p q) (f : V →ₗ[ℂ] V)
    (hp : ∀ v ∈ p, f v ∈ p) (hq : ∀ v ∈ q, f v ∈ q) :
    LinearMap.trace ℂ V f =
      LinearMap.trace ℂ p (f.restrict hp) + LinearMap.trace ℂ q (f.restrict hq) := by
  have hc : (Submodule.prodEquivOfIsCompl p q h).conj
      (LinearMap.prodMap (f.restrict hp) (f.restrict hq)) = f := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (Submodule.prodEquivOfIsCompl p q h).surjective v
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change ((f.restrict hp x.1 : p) : V) + ((f.restrict hq x.2 : q) : V) =
      f ((x.1 : V) + (x.2 : V))
    rw [map_add]
    rfl
  have ht := congrArg (LinearMap.trace ℂ V) hc
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap'] at ht
  exact ht.symm

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
/-- Characters add over a pair of complementary subrepresentations. -/
theorem char_add_of_isCompl {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (W W' : Subrepresentation ρ)
    (h : IsCompl W.toSubmodule W'.toSubmodule) (g : G) :
    ρ.character g = W.toRepresentation.character g + W'.toRepresentation.character g :=
  trace_eq_add_of_isCompl h (ρ g) (W.apply_mem_toSubmodule g) (W'.apply_mem_toSubmodule g)

/-- The fixed space of one element is the invariants of the cyclic subgroup it generates, so
its dimension is the average of the character over that subgroup. -/
theorem finrank_ker_sub_one_eq {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (τ : Representation ℂ G X) (g : G) :
    (finrank ℂ (LinearMap.ker (τ g - LinearMap.id)) : ℂ) =
      (Nat.card (Subgroup.zpowers g) : ℂ)⁻¹ *
        ∑ z : Subgroup.zpowers g, τ.character (z : G) := by
  classical
  have : Invertible (Nat.card (Subgroup.zpowers g) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hk : LinearMap.ker (τ g - LinearMap.id) =
      Representation.invariants (τ.comp (Subgroup.zpowers g).subtype) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      Representation.mem_invariants_iff_of_forall_mem_zpowers _ ⟨g, Subgroup.mem_zpowers g⟩]
    · exact Iff.rfl
    · intro x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [hk])⟩
  rw [hk, ← Representation.card_inv_mul_sum_char_eq_finrank]
  rfl

theorem finrank_ker_add {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (W W' : Subrepresentation ρ)
    (h : IsCompl W.toSubmodule W'.toSubmodule) (g : G) :
    finrank ℂ (LinearMap.ker (ρ g - LinearMap.id)) =
      finrank ℂ (LinearMap.ker (W.toRepresentation g - LinearMap.id)) +
        finrank ℂ (LinearMap.ker (W'.toRepresentation g - LinearMap.id)) := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add, finrank_ker_sub_one_eq, finrank_ker_sub_one_eq, finrank_ker_sub_one_eq,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun z _ => char_add_of_isCompl ρ W W' h z

theorem finrank_range_add {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (W W' : Subrepresentation ρ)
    (h : IsCompl W.toSubmodule W'.toSubmodule) (g : G) :
    finrank ℂ (LinearMap.range (ρ g - LinearMap.id)) =
      finrank ℂ (LinearMap.range (W.toRepresentation g - LinearMap.id)) +
        finrank ℂ (LinearMap.range (W'.toRepresentation g - LinearMap.id)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (ρ g - LinearMap.id)
  have h2 := LinearMap.finrank_range_add_finrank_ker (W.toRepresentation g - LinearMap.id)
  have h3 := LinearMap.finrank_range_add_finrank_ker (W'.toRepresentation g - LinearMap.id)
  have h4 := finrank_ker_add ρ W W' h g
  have h5 := Submodule.finrank_add_eq_of_isCompl h
  omega

theorem finrank_invariants_add {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (W W' : Subrepresentation ρ)
    (h : IsCompl W.toSubmodule W'.toSubmodule) :
    finrank ℂ ρ.invariants =
      finrank ℂ W.toRepresentation.invariants + finrank ℂ W'.toRepresentation.invariants := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add, ← Representation.card_inv_mul_sum_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_eq_finrank, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun g _ => char_add_of_isCompl ρ W W' h g

theorem finrank_homG_top_add {V M : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G M) (W W' : Subrepresentation ρ)
    (h : IsCompl W.toSubmodule W'.toSubmodule) :
    finrank ℂ (b4_HomG ρ (fun g ↦ σ g) ⊤) =
      finrank ℂ (b4_HomG W.toRepresentation (fun g ↦ σ g) ⊤) +
        finrank ℂ (b4_HomG W'.toRepresentation (fun g ↦ σ g) ⊤) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [g32x_homG_top_finrank, g32x_homG_top_finrank, g32x_homG_top_finrank]
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add, ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [char_add_of_isCompl ρ W W' h g⁻¹, mul_add]

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A trivially acting representation has multiplicity `0` in `H₁(C, ℂ)` over the sphere. -/
theorem top_finrank_eq_zero_of_trivial {r : ℕ} (D : GaloisCurveCover G r) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ G W) (hτ : ∀ g w, τ g w = w) :
    finrank ℂ (b4_HomG τ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) = 0 := by
  have key : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G W),
      (∀ g w, τ g w = w) →
      b4_HomG τ (fun g ↦ b4_formAct ℂ (C := D.C) g) (b3_HolForm ℂ D.C) = ⊥ := by
    intro W _ _ τ hτ
    rw [eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_bot]
    ext w
    have hmem : φ w ∈ b4_invariantForms ℂ D.C G := by
      show φ w ∈ b3_HolForm ℂ D.C ⊓
        ⨅ g : G, LinearMap.ker (b4_formAct ℂ (C := D.C) g - LinearMap.id)
      refine Submodule.mem_inf.mpr ⟨hφ.1 w, (Submodule.mem_iInf _).mpr fun g => ?_⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      have h := hφ.2 g w
      rw [hτ] at h
      exact h.symm
    rw [galoisCW_invariantForms_eq_bot D.C D.holomorphic_action D.map D.holomorphic_map
      D.surjective D.galois, Submodule.mem_bot] at hmem
    rw [hmem, LinearMap.zero_apply]
  have e2 : finrank ℂ (b4_HomG τ
      (fun g ↦ b4_cplxAct ℂ (C := D.C) g) (b2_conjSubmodule _ (b3_periodF ℂ D.C))) =
      finrank ℂ (b4_HomG (HurwitzPrymRex_barRep τ)
        (fun g ↦ b4_cplxAct ℂ (C := D.C) g) (b3_periodF ℂ D.C)) :=
    HurwitzPrymRex_finrank_homG_bar (fun g ↦ b4_latticeAct ℂ (C := D.C) g) (b3_periodF ℂ D.C) τ
  have hbar : ∀ (g : G) (x : HurwitzPrymRex_Bar W), HurwitzPrymRex_barRep τ g x = x := by
    intro g x
    apply HurwitzPrymRex_Bar.val_injective
    rw [HurwitzPrymRex_barRep_val, hτ]
  rw [b4_homG_split (by simp) D.holomorphic_action, e2,
    b4_hodge_eq_holo (by simp) D.holomorphic_action,
    b4_hodge_eq_holo (by simp) D.holomorphic_action,
    key τ hτ, key _ hbar, finrank_bot, finrank_bot]

set_option maxHeartbeats 400000 in
/-- Strong induction on the dimension for the general topological Chevalley–Weil count. -/
theorem top_multiplicity_general_of_finrank {r : ℕ} (D : GaloisCurveCover G r) (n : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), finrank ℂ V = n →
      (finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) : ℤ) =
        (∑ i, (finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) : ℤ)) -
          2 * finrank ℂ V + 2 * finrank ℂ ρ.invariants := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  by_cases htriv : ∀ g v, ρ g v = v
  · -- trivially acting: every term but the dimension vanishes
    have hid : ∀ g, ρ g = LinearMap.id := fun g => LinearMap.ext (htriv g)
    have hr : ∀ i, finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) = 0 := by
      intro i
      rw [hid, sub_self, LinearMap.range_zero, finrank_bot]
    have hinv : ρ.invariants = ⊤ := by
      rw [eq_top_iff]
      intro v _ g
      exact htriv g v
    rw [top_finrank_eq_zero_of_trivial D ρ htriv, hinv, finrank_top]
    simp only [hr, Nat.cast_zero, Finset.sum_const_zero]
    ring
  have hρ : ∃ g v, ρ g v ≠ v := by
    by_contra hcon
    exact htriv fun g v => by_contra fun hne => hcon ⟨g, v, hne⟩
  have hnt : Nontrivial (Subrepresentation ρ) := by
    obtain ⟨g, v, hv⟩ := hρ
    refine ⟨⊥, ⊤, fun hbt => hv ?_⟩
    have hv0 : v ∈ (⊥ : Subrepresentation ρ).toSubmodule := by
      rw [hbt]
      exact Submodule.mem_top
    rw [(Submodule.mem_bot ℂ).mp hv0, map_zero]
  by_cases hirr : IsSimpleOrder (Subrepresentation ρ)
  · -- irreducible and nontrivial: the retained formula, with no invariants
    have : ρ.IsIrreducible := hirr
    have hR := GaloisCurveCover.top_multiplicity D ρ hρ
    have hinv : finrank ℂ ρ.invariants = 0 := by
      rw [b4_nontrivial_irreducible_invariants_eq_bot ρ hρ, finrank_bot]
    rw [hinv]
    have hZ : ((finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) : ℤ) : ℝ) =
        (((∑ i, (finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) : ℤ)) -
          2 * finrank ℂ V + 2 * ((0 : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hZ
  -- reducible: split off a proper subrepresentation and its Maschke complement
  have hW : ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra hcon
    apply hirr
    refine { toNontrivial := hnt, eq_bot_or_eq_top := fun W => ?_ }
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      by_contra ht
      exact hcon ⟨W, hb, ht⟩
  obtain ⟨W, hWb, hWt⟩ := hW
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨W', hW'⟩ := exists_isCompl W
  have h : IsCompl W.toSubmodule W'.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hW'.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hW'.sup_eq_top)⟩
  have hW0 : W.toSubmodule ≠ ⊥ := fun h0 =>
    hWb (Subrepresentation.toSubmodule_injective h0)
  have hW'0 : W'.toSubmodule ≠ ⊥ := by
    intro h0
    apply hWt
    apply Subrepresentation.toSubmodule_injective
    have hs := h.codisjoint.eq_top
    rw [h0, sup_bot_eq] at hs
    exact hs
  have hdim := Submodule.finrank_add_eq_of_isCompl h
  have hp : 0 < finrank ℂ W.toSubmodule :=
    Nat.pos_of_ne_zero fun h0 => hW0 (Submodule.finrank_eq_zero.mp h0)
  have hp' : 0 < finrank ℂ W'.toSubmodule :=
    Nat.pos_of_ne_zero fun h0 => hW'0 (Submodule.finrank_eq_zero.mp h0)
  have ihW := ih (finrank ℂ W.toSubmodule) (by omega) W.toRepresentation rfl
  have ihW' := ih (finrank ℂ W'.toSubmodule) (by omega) W'.toRepresentation rfl
  have : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
  let σ : Representation ℂ G (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C) :=
    { toFun := b4_cplxAct ℂ
      map_one' := by
        change b2_cplxMap (b4_latticeAct ℂ (C := D.C) 1) = LinearMap.id
        rw [b4_latticeAct_one D.holomorphic_action, b2_cplxMap_id]
      map_mul' := fun g k => by
        apply LinearMap.ext
        intro v
        induction v using TensorProduct.inductionOn with
        | tmul c x =>
          change c ⊗ₜ[ℤ] b4_latticeAct ℂ (g * k) x =
            c ⊗ₜ[ℤ] b4_latticeAct ℂ g (b4_latticeAct ℂ k x)
          rw [b4_latticeAct_mul D.holomorphic_action]
          rfl
        | add x y hx hy => simp only [map_add, mul_apply_eq_comp, hx, hy] }
  have hhom : finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) =
      finrank ℂ (b4_HomG W.toRepresentation (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) +
        finrank ℂ (b4_HomG W'.toRepresentation (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) :=
    finrank_homG_top_add ρ σ W W' h
  have hinv := finrank_invariants_add ρ W W' h
  have hrk : ∀ i, finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) =
      finrank ℂ (LinearMap.range (W.toRepresentation (D.root i) - LinearMap.id)) +
        finrank ℂ (LinearMap.range (W'.toRepresentation (D.root i) - LinearMap.id)) :=
    fun i => finrank_range_add ρ W W' h (D.root i)
  rw [hhom, hinv, ← hdim]
  simp only [hrk, Nat.cast_add, Finset.sum_add_distrib]
  linarith

end GeneralChevalleyWeilProofs

namespace GaloisCurveCover

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

theorem top_multiplicity_general_aux {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    (Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) : ℤ) =
      (∑ i, (Module.finrank ℂ (LinearMap.range (ρ (D.root i) - LinearMap.id)) : ℤ)) -
        2 * Module.finrank ℂ V + 2 * Module.finrank ℂ ρ.invariants :=
  GeneralChevalleyWeilProofs.top_multiplicity_general_of_finrank D _ ρ rfl

end GaloisCurveCover
end HodgeLean.Foundations.Program.G34Native
