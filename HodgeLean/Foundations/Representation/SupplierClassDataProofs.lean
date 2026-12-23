module

public import HodgeLean.Foundations.Representation.SupplierClassDataDefs
public import HodgeLean.Papers.PapersSupplyProofs
public import HodgeLean.Foundations.Representation.SupplierClassDataConjugation

@[expose] public section

/-! # Supplier class data proof obligations

Finite supplier class data, retaining the existing exponent and multiplicity definitions.
-/

namespace HodgeLean.SupplierClassData

open HodgeLean.Papers

/-- Exponent multisets are invariant under independent conjugation and branch permutation.
Source: TT v0.16, Lemma 3.3; G34 v1.5, Lemma 4.2; QI, Lemma 4.5.
Existing definitions: HodgeLean.Papers.papersExpsTuple. -/
theorem exponents_invariant_aux {G : Type*} [Group G] [Finite G] {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (gs us ts : List G)
    (hc : List.Forall₂ IsConj gs us) (hp : ts.Perm us) :
    papersExpsTuple H χ gs = papersExpsTuple H χ ts := by
  have he : papersExpsTuple H χ gs = papersExpsTuple H χ us := by
    clear hp
    induction hc with
    | nil => rfl
    | @cons g u gs us hgu hrest ih =>
      obtain ⟨w, hw⟩ := isConj_iff.mp hgu
      rw [papersExpsTuple_cons, papersExpsTuple_cons,
        exps_conjugate H χ g u w hw, ih]
  exact he.trans (hp.map (papersExps H χ)).sum_eq.symm

example : papersExpsTuple (⊤ : Subgroup Unit)
    (1 : (⊤ : Subgroup Unit) →* Multiplicative (ZMod 3)) [()] = 0 := by
  simp [papersExpsTuple, papersExps, Multiset.filter_eq_nil, Multiset.mem_replicate]

/-- Sums, reduced orders, branch counts and the numerical genus expression are invariant.
Source: TT v0.16, Lemma 3.3 and its Riemann–Hurwitz calculation; QI, Lemma 4.5. -/
theorem numerical_data_invariant_aux {G : Type*} [Group G] [Finite G] {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (gs us ts : List G)
    (hc : List.Forall₂ IsConj gs us) (hp : ts.Perm us) (b : ℕ) (q : ℕ) :
    (papersExpsTuple H χ gs).sum = (papersExpsTuple H χ ts).sum ∧
      reducedOrders m (papersExpsTuple H χ gs) = reducedOrders m (papersExpsTuple H χ ts) ∧
      (papersExpsTuple H χ gs).card = (papersExpsTuple H χ ts).card ∧
      quotientGenus H b gs = quotientGenus H b ts ∧
      supplierH q (papersExpsTuple H χ gs).card =
        supplierH q (papersExpsTuple H χ ts).card := by
  have he := exponents_invariant_aux H χ gs us ts hc hp
  refine ⟨congrArg Multiset.sum he, congrArg (reducedOrders m) he,
    congrArg Multiset.card he, ?_, congrArg (fun a => supplierH q a.card) he⟩
  let f : G → ℚ := fun g => (H.index : ℚ) -
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)))
  have hf : (gs.map f).sum = (us.map f).sum := by
    clear hp he
    induction hc with
    | nil => rfl
    | @cons g u gs us hgu hrest ih =>
      obtain ⟨w, hw⟩ := isConj_iff.mp hgu
      have hn := Nat.card_congr (conjugateOrbitEquiv H g u w hw)
      simp only [List.map_cons, List.sum_cons]
      dsimp [f] at *
      rw [hn, ih]
  unfold quotientGenus
  change 1 + ((H.index : ℚ) * (2 * (b : ℚ) - 2) + (gs.map f).sum) / 2 =
    1 + ((H.index : ℚ) * (2 * (b : ℚ) - 2) + (ts.map f).sum) / 2
  rw [hf, (hp.map f).sum_eq]

example : reducedOrders 6 {2, 3} = reducedOrders 6 {3, 2} ∧
    supplierH 0 2 = 0 := by decide

/-- Admissibility, including its positive h requirement, is invariant for product-one tuples.
Both product relations are explicit: arbitrary branch permutations need not preserve them.
Source: TT v0.16, Lemma 3.3 and Definition 3.1; G34 v1.5, Theorem 5.1.
Existing predicate: HodgeLean.Papers.SupplierAdmissible. -/
theorem admissibility_invariant_aux {G : Type*} [Group G] [Finite G] {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (gs us ts : List G)
    (hc : List.Forall₂ IsConj gs us) (hp : ts.Perm us) [NeZero m] (q : ℕ)
    (hg : gs.prod = 1) (ht : ts.prod = 1) :
    (SupplierAdmissible m q (papersExpsList H χ gs) ↔
      SupplierAdmissible m q (papersExpsList H χ ts)) ∧
      (0 < supplierH q (papersExpsTuple H χ gs).card ↔
        0 < supplierH q (papersExpsTuple H χ ts).card) := by
  have he := exponents_invariant_aux H χ gs us ts hc hp
  have hl : papersExpsList H χ gs = papersExpsList H χ ts := by
    unfold papersExpsList
    rw [he]
  rw [hl, he]
  exact ⟨Iff.rfl, Iff.rfl⟩

example : ¬ SupplierAdmissible 3 0 [] := by
  intro h
  norm_num [SupplierAdmissible] at h

/-- Field automorphisms transport pairings and preserve transported representation multiplicities.
The target representation and its character identity are supplied explicitly.
Source: G32 v0.16, Lemma 4.4; PapersSupply.papers_g32_galois_inner,
PapersSupply.papers_g32_galois_mult_swap; Serre, Linear representations, §2.2. -/
theorem field_automorphism_compatibility_aux {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] (γ : k ≃+* k)
    (χ ψ : H →* kˣ) (hχ : ∀ h, γ (χ h : k) = (ψ h : k))
    (f : H → k) (V W : FDRep k G)
    (hV : ∀ g, γ (V.character g) = W.character g) :
    γ (papersInner f (papersLinChar χ)) =
      papersInner (fun h => γ (f h)) (papersLinChar ψ) ∧
      papersMult H W ψ = papersMult H V χ := by
  have pairing : ∀ f : H → k,
      γ (papersInner f (papersLinChar χ)) =
        papersInner (fun h => γ (f h)) (papersLinChar ψ) := by
    intro f
    simp only [papersInner, papersLinChar, map_mul, map_inv₀, map_natCast,
      map_sum, hχ]
  refine ⟨pairing f, ?_⟩
  apply Nat.cast_injective (R := k)
  rw [← papers_g32_mult_eq_inner_aux, ← papers_g32_mult_eq_inner_aux]
  have h := pairing (papersRes H V.character)
  simp only [papersRes, hV] at h
  change papersInner (fun h : H => W.character h) (papersLinChar ψ) = _
  rw [← h, papers_g32_mult_eq_inner_aux, map_natCast]

example : papersInner (H := Unit) (fun _ => (2 : ℚ))
    (papersLinChar (1 : Unit →* ℚˣ)) = 2 := by
  norm_num [papersInner, papersLinChar]

/-- Dual characters reverse free signs and preserve the mod-two coordinates.
Self-duality suffices here. Quaternionic parity requires an invariant nondegenerate
alternating form and remains the separate existing papers_g34_quat_mult_even API.
Source: TT v0.16, Lemma 3.5; PapersSupply.papers_tt_conj. -/
theorem dual_character_sign_aux {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G]
    {ι κ : Type*} (τ τbar : ι → FDRep k G) (η : κ → FDRep k G)
    (hbar : ∀ i g, (τbar i).character g = (τ i).character g⁻¹)
    (hη : ∀ j g, (η j).character g⁻¹ = (η j).character g)
    (H : Subgroup G) [Fintype H] (χ : H →* kˣ) :
    (papersA τ τbar η H χ⁻¹).1 = -(papersA τ τbar η H χ).1 ∧
      (papersA τ τbar η H χ⁻¹).2 = (papersA τ τbar η H χ).2 := by
  exact papers_tt_conj_aux τ τbar η hbar hη H χ

example : let V := FDRep.of (Representation.trivial ℚ Unit ℚ)
    let τ : Unit → FDRep ℚ Unit := fun _ => V
    (papersA τ τ τ ⊤ (1 : (⊤ : Subgroup Unit) →* ℚˣ)⁻¹).1 =
        -(papersA τ τ τ ⊤ 1).1 ∧
      (papersA τ τ τ ⊤ (1 : (⊤ : Subgroup Unit) →* ℚˣ)⁻¹).2 =
        (papersA τ τ τ ⊤ 1).2 := by
  dsimp
  simp [papersA, funext_iff]


end HodgeLean.SupplierClassData
