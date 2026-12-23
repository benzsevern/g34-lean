module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffinePresentation
public import HodgeLean.Foundations.Program.G34Native.PeripheralOrderedEnumeration
public import HodgeLean.Foundations.Program.G34Native.ReversedBasedPresentation

@[expose] public section

/-! # The actual outer circle of the standard affine tuple -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The inverse reversed product of the actual finite tuple is the clockwise outer
circle, with a radius and bound suitable for the infinity coordinate disk.
Source: `RiemannRochTop_cut_family_outer_relation`. -/
theorem peripheral_standard_affine_outer_circle (n : ℕ) :
    ∃ R L : ℝ, 0 < R ∧ 2 * R < L ∧
      (∀ z ∈ Set.range (peripheralStandardAffineMark n), ‖z‖ ≤ R) ∧
      ∃ (x : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)})
        (k : Path (peripheralStandardAffineBase n) x) (c : Path x x),
        (∀ t, (c t : ℂ) =
          Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (L : ℂ)) ∧
        FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ =
          ((List.ofFn (peripheralStandardAffineTuple n)).reverse.prod)⁻¹ := by
  let A := Set.range (peripheralStandardAffineMark n)
  let e := Equiv.ofInjective (peripheralStandardAffineMark n)
    (peripheral_standard_affine_mark_injective n)
  let γ : A → FundamentalGroup {z : ℂ // z ∉ A} (peripheralStandardAffineBase n) :=
    fun a => (peripheralStandardAffineTuple n (e.symm a))⁻¹
  have hre : Set.InjOn Complex.re A := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg (peripheralStandardAffineMark n) (peripheral_standard_affine_re_injective n h)
  have ho : ∀ b ∈ A, (peripheralStandardAffineBase n : ℂ).re = b.re →
      (peripheralStandardAffineBase n : ℂ).im < b.im := by
    rintro _ ⟨j, rfl⟩ _
    rw [peripheral_standard_affine_mark_im]
    norm_num [peripheralStandardAffineBase, mr_basePoint, mr_centre]
  have hiso (a : A) (b : ℂ) (hb : b ∈ A)
      (hd : |b.re - (a : ℂ).re| < (3 / 4 : ℝ)) : b = a := by
    have he : peripheralStandardAffineMark n (e.symm a) = a :=
      congrArg Subtype.val (e.apply_symm_apply a)
    rw [← he] at hd ⊢
    exact peripheral_standard_affine_strip_isolates n (e.symm a) b hb hd
  obtain ⟨m, E, R, L, hR, hRL, hbound, hmono, x, k, c, _, hc, hclass⟩ :=
    RiemannRochTop_cut_family_outer_relation A (Set.finite_range _)
      ⟨peripheralStandardAffineMark n ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩ hre
      (fun _ => (3 / 4 : ℝ)) (fun _ => by norm_num) hiso (peripheralStandardAffineBase n) ho γ
      (fun a => by
        have he : peripheralStandardAffineMark n (e.symm a) = a :=
          congrArg Subtype.val (e.apply_symm_apply a)
        simpa only [he] using peripheral_standard_cut_representatives n (e.symm a))
  have hmn : m + 1 = n + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (E.trans e.symm)
  have hmn' : m = n := by omega
  subst m
  let S : Fin (n + 1) ≃ A := Fin.revPerm.trans e
  have hS : StrictMono (fun j => (S j : ℂ).re) := by
    intro i j hij
    have hr : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hv : (j.rev.val : ℝ) < i.rev.val := by exact_mod_cast hr
    change -(peripheralStandardMark n i.rev) < -(peripheralStandardMark n j.rev)
    dsimp [peripheralStandardMark]
    change ((n + 1 - (j.val + 1) : ℕ) : ℝ) < ((n + 1 - (i.val + 1) : ℕ) : ℝ) at hv
    linarith
  have heq : E = S := peripheral_ordered_enumeration_unique E S
    (fun a : A => (a : ℂ).re) (fun a b h => Subtype.ext (hre a.2 b.2 h)) hmono hS
  have htuple : (fun j => γ (E j)) =
      (fun j : Fin (n + 1) => (peripheralStandardAffineTuple n j.rev)⁻¹) := by
    funext j
    rw [heq]
    change (peripheralStandardAffineTuple n (e.symm (e j.rev)))⁻¹ = _
    rw [e.symm_apply_apply]
  have hprod : (List.ofFn (fun j => γ (E j))).reverse.prod =
      ((List.ofFn (peripheralStandardAffineTuple n)).reverse.prod)⁻¹ := by
    rw [htuple, based_ofFn_rev (fun j => (peripheralStandardAffineTuple n j)⁻¹), List.reverse_reverse]
    rw [List.prod_inv_reverse, List.map_reverse, List.reverse_reverse, List.map_ofFn]
    rfl
  exact ⟨R, L, hR, hRL, hbound, x, k, c, hc, hclass.trans hprod⟩

#print axioms peripheral_standard_affine_outer_circle
end HodgeLean.Foundations.Program.G34Native
