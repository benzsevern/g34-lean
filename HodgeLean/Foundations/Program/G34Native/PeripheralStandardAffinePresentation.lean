module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardCutRepresentatives
public import HodgeLean.Foundations.Program.G34Native.PeripheralCutFamilyUniversal

@[expose] public section

/-! # Freeness and positive circles for the finite standard affine cuts -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The real affine mark coordinate retains every index. -/
theorem peripheral_standard_affine_mark_injective (n : ℕ) :
    Function.Injective (peripheralStandardAffineMark n) := by
  intro i j h
  exact peripheral_standard_affine_re_injective n (congrArg Complex.re h)

/-- The actual finite adjacent arcs have the free universal property. -/
theorem peripheral_standard_affine_universal (n : ℕ) :
    ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      ∃! φ : FundamentalGroup {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)}
        (peripheralStandardAffineBase n) →* H,
        ∀ i, φ (peripheralStandardAffineTuple n i) = v i := by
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
  have hgeom (a : A) := peripheral_standard_cut_representatives n (e.symm a)
  have hu := peripheral_cut_family_universal A (Set.finite_range _) hre
    (fun _ => (3 / 4 : ℝ)) (fun _ => by norm_num) hiso (peripheralStandardAffineBase n) ho γ
    (fun a => by
      have he : peripheralStandardAffineMark n (e.symm a) = a :=
        congrArg Subtype.val (e.apply_symm_apply a)
      simpa only [he] using hgeom a)
  intro H _ v
  obtain ⟨φ, hφ, huniq⟩ := hu H (fun a => (v (e.symm a))⁻¹)
  refine ⟨φ, ?_, ?_⟩
  · intro i
    have h := hφ (e i)
    change φ ((peripheralStandardAffineTuple n (e.symm (e i)))⁻¹) = (v (e.symm (e i)))⁻¹ at h
    rw [e.symm_apply_apply, map_inv] at h
    exact inv_injective h
  · intro ψ hψ
    apply huniq ψ
    intro a
    change ψ ((peripheralStandardAffineTuple n (e.symm a))⁻¹) = _
    rw [map_inv, hψ]

/-- Each actual finite affine class retains a positive circle in an isolated disk.
Source: `RiemannRochTop_cut_inverse_positive_circle`. -/
theorem peripheral_standard_affine_positive_circle (n : ℕ) (i : Fin (n + 1)) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < (3 / 4 : ℝ) ∧
      (∀ z : ℂ, ‖z‖ < (3 / 4 : ℝ) → z ≠ 0 →
        peripheralStandardAffineMark n i + z ∉ Set.range (peripheralStandardAffineMark n)) ∧
      ∃ (y : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)})
        (k : Path (peripheralStandardAffineBase n) y) (c : Path y y),
        (∀ t, (c t : ℂ) = peripheralStandardAffineMark n i +
          Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
        FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ = peripheralStandardAffineTuple n i := by
  obtain ⟨p, q, α, d, β, hα, hd, hβ, hp, hq, hc⟩ := peripheral_standard_cut_representatives n i
  obtain ⟨w, hw, hnorm, hiso, y, k, c, _, hcircle, hclass⟩ :=
    RiemannRochTop_cut_inverse_positive_circle (Set.range (peripheralStandardAffineMark n))
      (Set.finite_range _) (peripheralStandardAffineMark n i) ⟨i, rfl⟩ (3 / 4) (by norm_num)
      (peripheral_standard_affine_strip_isolates n i) α d β hα hd hβ hp hq
  refine ⟨w, hw, hnorm, hiso, y, k, c, hcircle, ?_⟩
  rw [hclass, hc, inv_inv]

#print axioms peripheral_standard_affine_mark_injective
#print axioms peripheral_standard_affine_universal
#print axioms peripheral_standard_affine_positive_circle
end HodgeLean.Foundations.Program.G34Native
