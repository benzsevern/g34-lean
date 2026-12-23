module

public import HodgeLean.Foundations.Library.Representation.SupplierInductionOperations

/-! Reindexing identities for induction through nested subgroups. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers

variable {k G : Type*} [Field k] [Group G] [Fintype G]

/-- Induction produces a class function even from an arbitrary subgroup function.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_induction_conjugate (H : Subgroup G) [Fintype H]
    (ψ : H → k) (g y : G) :
    papersIndCF H ψ (y * g * y⁻¹) = papersIndCF H ψ g := by
  classical
  unfold papersIndCF
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun x => ?_
  change (if h : x * (y * g * y⁻¹) * x⁻¹ ∈ H then ψ ⟨_, h⟩ else 0) =
    (if h : (x * y) * g * (x * y)⁻¹ ∈ H then ψ ⟨_, h⟩ else 0)
  have he : x * (y * g * y⁻¹) * x⁻¹ = (x * y) * g * (x * y)⁻¹ := by group
  simp only [he]

/-- Averaging a supported function inside a subgroup and then inducing cancels
exactly one subgroup-order factor.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12
(the finite-sum computation for transitivity). -/
theorem supplier_induction_supported_average [CharZero k]
    (H : Subgroup G) [Fintype H] (F : G → k)
    (hF : ∀ x, x ∉ H → F x = 0) (g : G) :
    papersIndCF H (fun h => ∑ y : H, F ((y : G) * h * (y : G)⁻¹)) g =
      ∑ x : G, F (x * g * x⁻¹) := by
  classical
  have hi (x : G) :
      (if hx : x * g * x⁻¹ ∈ H then
        ∑ y : H, F ((y : G) * (x * g * x⁻¹) * (y : G)⁻¹) else 0) =
      ∑ y : H, F ((y : G) * (x * g * x⁻¹) * (y : G)⁻¹) := by
    split_ifs with hx
    · rfl
    · symm
      apply Finset.sum_eq_zero
      intro y _
      apply hF
      intro hh
      apply hx
      have hm := H.mul_mem (H.mul_mem (H.inv_mem y.property) hh) y.property
      simpa only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] using hm
  have hs (y : H) :
      (∑ x : G, F ((y : G) * (x * g * x⁻¹) * (y : G)⁻¹)) =
        ∑ x : G, F (x * g * x⁻¹) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (y : G)) _ _ fun x => ?_
    change F ((y : G) * (x * g * x⁻¹) * (y : G)⁻¹) =
      F (((y : G) * x) * g * ((y : G) * x)⁻¹)
    congr 1
    group
  unfold papersIndCF
  simp_rw [hi]
  rw [Finset.sum_comm]
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Transitivity for supported functions, with the inner subgroup viewed inside H.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12
(transitivity of induction). -/
theorem supplier_induction_supported_transitivity [CharZero k]
    (K H : Subgroup G) [Fintype K] [Fintype H] [Fintype (K.subgroupOf H)]
    (hKH : K ≤ H) (F : G → k) (hF : ∀ x, x ∉ K → F x = 0) (g : G) :
    papersIndCF H (papersIndCF (K.subgroupOf H) (fun z => F (z.val : G))) g =
      papersIndCF K (fun z => F z) g := by
  classical
  have hc : Fintype.card (K.subgroupOf H) = Fintype.card K :=
    Fintype.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  have hi : papersIndCF (K.subgroupOf H) (fun z => F (z.val : G)) =
      fun h : H => (Fintype.card K : k)⁻¹ *
        ∑ y : H, F ((y : G) * h * (y : G)⁻¹) := by
    funext h
    unfold papersIndCF
    rw [hc]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    change (if hz : (y : G) * h * (y : G)⁻¹ ∈ K then
      F ((y : G) * h * (y : G)⁻¹) else 0) = _
    split_ifs with hz
    · rfl
    · exact (hF _ hz).symm
  rw [hi]
  have hFH : ∀ x, x ∉ H → F x = 0 := by
    intro x hx
    exact hF x (fun hk => hx (hKH hk))
  change (supplierInductionLinear H)
    ((Fintype.card K : k)⁻¹ • (fun h : H => ∑ y : H, F ((y : G) * h * (y : G)⁻¹))) g = _
  rw [map_smul]
  change (Fintype.card K : k)⁻¹ *
    papersIndCF H (fun h : H => ∑ y : H, F ((y : G) * h * (y : G)⁻¹)) g = _
  rw [supplier_induction_supported_average H F hFH]
  unfold papersIndCF
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · rfl
  · exact hF _ hx

/-- Induction through a nested subgroup agrees with direct induction.
The inner character is transported by the actual subgroup equivalence.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12
(transitivity of induction). -/
theorem supplier_induction_transitivity [CharZero k]
    (K H : Subgroup G) [Fintype K] [Fintype H] [Fintype (K.subgroupOf H)]
    (hKH : K ≤ H) (ψ : K → k) (g : G) :
    papersIndCF H (papersIndCF (K.subgroupOf H)
      (fun z => ψ (Subgroup.subgroupOfEquivOfLe hKH z))) g = papersIndCF K ψ g := by
  classical
  let F : G → k := fun x => if hx : x ∈ K then ψ ⟨x, hx⟩ else 0
  have hF : ∀ x, x ∉ K → F x = 0 := by
    intro x hx
    exact dif_neg hx
  have hf (z : K) : F z = ψ z := by
    dsimp only [F]
    rw [dif_pos z.property]
  have hi : (fun z : K.subgroupOf H => F (z.val : G)) =
      (fun z => ψ (Subgroup.subgroupOfEquivOfLe hKH z)) := by
    funext z
    exact hf (Subgroup.subgroupOfEquivOfLe hKH z)
  have ho : (fun z : K => F z) = ψ := funext hf
  simpa only [hi, ho] using
    supplier_induction_supported_transitivity K H hKH F hF g

/-- A finite integral sum of inner induction terms can be induced term by term.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12
(linearity and transitivity). -/
theorem supplier_induction_nested_sum [CharZero k]
    {ι : Type*} [Fintype ι] (H : Subgroup G) [Fintype H]
    (Ks : ι → Subgroup G) [∀ i, Fintype (Ks i)]
    [∀ i, Fintype ((Ks i).subgroupOf H)] (hle : ∀ i, Ks i ≤ H)
    (ψ : (i : ι) → Ks i → k) (n : ι → ℤ) (g : G) :
    papersIndCF H (fun h => ∑ i, (n i : k) *
      papersIndCF ((Ks i).subgroupOf H)
        (fun z => ψ i (Subgroup.subgroupOfEquivOfLe (hle i) z)) h) g =
      ∑ i, (n i : k) * papersIndCF (Ks i) (ψ i) g := by
  classical
  let fs : ι → H → k := fun i => papersIndCF ((Ks i).subgroupOf H)
    (fun z => ψ i (Subgroup.subgroupOfEquivOfLe (hle i) z))
  have he : (fun h => ∑ i, (n i : k) * fs i h) = ∑ i, (n i : k) • fs i := by
    funext h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change papersIndCF H (fun h => ∑ i, (n i : k) * fs i h) g = _
  rw [he]
  change (supplierInductionLinear H) (∑ i, (n i : k) • fs i) g = _
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact supplier_induction_transitivity (Ks i) H (hle i) (ψ i) g

end HodgeLean.Foundations.Program.G34Native
