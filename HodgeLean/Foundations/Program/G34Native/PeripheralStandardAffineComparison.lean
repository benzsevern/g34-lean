module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffinePresentation
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedLoopMap

@[expose] public section

/-! # Exact based comparison of the affine and sphere standard tuples -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The affine comparison sends the actual base point to the actual standard base. -/
theorem peripheral_standard_affine_base_map (n : ℕ)
    (J : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} ≃ₜ
      {z : OnePoint ℂ // z ∉ Set.range (peripheralStandardBranch n)})
    (hJ : ∀ z, (J z : OnePoint ℂ) = ((-(z : ℂ) : ℂ) : OnePoint ℂ)) :
    J (peripheralStandardAffineBase n) = peripheralStandardBase n := by
  apply Subtype.ext
  rw [hJ]
  change ((- -mr_basePoint : ℂ) : OnePoint ℂ) = (mr_basePoint : OnePoint ℂ)
  rw [neg_neg]

/-- The same comparison sends the other actual regular endpoint to its standard value. -/
theorem peripheral_standard_affine_other_map (n : ℕ)
    (J : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} ≃ₜ
      {z : OnePoint ℂ // z ∉ Set.range (peripheralStandardBranch n)})
    (hJ : ∀ z, (J z : OnePoint ℂ) = ((-(z : ℂ) : ℂ) : OnePoint ℂ)) :
    J (peripheralStandardAffineOther n) = peripheralStandardOther n := by
  apply Subtype.ext
  rw [hJ]
  change ((- -hg3_bottom : ℂ) : OnePoint ℂ) = (hg3_bottom : OnePoint ℂ)
  rw [neg_neg]

/-- Every affine path maps to its literal standard path with both endpoints retained. -/
theorem peripheral_standard_affine_path_map (n : ℕ)
    (J : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} ≃ₜ
      {z : OnePoint ℂ // z ∉ Set.range (peripheralStandardBranch n)})
    (hJ : ∀ z, (J z : OnePoint ℂ) = ((-(z : ℂ) : ℂ) : OnePoint ℂ))
    (hb : J (peripheralStandardAffineBase n) = peripheralStandardBase n)
    (ho : J (peripheralStandardAffineOther n) = peripheralStandardOther n)
    (i : Fin (n + 2)) :
    ((peripheralStandardAffinePath n i).map J.continuous).cast hb.symm ho.symm =
      peripheralStandardPath n i := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (J (peripheralStandardAffinePath n i t) : OnePoint ℂ) =
    (peripheralStandardPath n i t : OnePoint ℂ)
  rw [hJ]
  exact peripheral_standard_affine_arc_projection n i t

/-- No cyclic shift is introduced when a finite adjacent affine class maps to the sphere. -/
theorem peripheral_standard_affine_tuple_map (n : ℕ)
    (J : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} ≃ₜ
      {z : OnePoint ℂ // z ∉ Set.range (peripheralStandardBranch n)})
    (hJ : ∀ z, (J z : OnePoint ℂ) = ((-(z : ℂ) : ℂ) : OnePoint ℂ))
    (hb : J (peripheralStandardAffineBase n) = peripheralStandardBase n) (i : Fin (n + 1)) :
    FundamentalGroup.mapOfEq ⟨J, J.continuous⟩ hb (peripheralStandardAffineTuple n i) =
      peripheralStandardTuple n i.castSucc := by
  have ho := peripheral_standard_affine_other_map n J hJ
  have hrot : finRotate (n + 2) i.castSucc = i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega)]
    rfl
  unfold peripheralStandardAffineTuple
  rw [← peripheral_adjacent_class_mapOfEq_cast
    (peripheralStandardAffinePath n i.castSucc) (peripheralStandardAffinePath n i.succ)
    ⟨J, J.continuous⟩ hb ho]
  rw [peripheral_standard_affine_path_map n J hJ hb ho,
    peripheral_standard_affine_path_map n J hJ hb ho]
  change FundamentalGroup.fromPath ⟦(peripheralStandardPath n i.castSucc).trans
    (peripheralStandardPath n i.succ).symm⟧ =
    FundamentalGroup.fromPath ⟦(peripheralStandardPath n i.castSucc).trans
      (peripheralStandardPath n (finRotate (n + 2) i.castSucc)).symm⟧
  rw [hrot]

/-- The literal finite standard sphere tuple has the free universal property. -/
theorem peripheral_standard_finite_universal (n : ℕ) :
    ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      ∃! φ : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n) →* H,
        ∀ j, φ (peripheralStandardTuple n j.castSucc) = v j := by
  obtain ⟨J, hJ⟩ := peripheral_standard_affine_homeomorph n
  have hb := peripheral_standard_affine_base_map n J hJ
  obtain ⟨g, hg⟩ := peripheral_pi1_equivOfEq J (peripheralStandardAffineBase n)
    (peripheralStandardBase n) hb
  have hu := peripheral_free_family_map (peripheralStandardAffineTuple n)
    (peripheral_standard_affine_universal n) g
  have ht : (fun i => g (peripheralStandardAffineTuple n i)) =
      (fun i => peripheralStandardTuple n i.castSucc) := by
    funext i
    change g.toMonoidHom (peripheralStandardAffineTuple n i) = _
    rw [hg]
    exact peripheral_standard_affine_tuple_map n J hJ hb i
  have ht' (i : Fin (n + 1)) := congrFun ht i
  simpa only [ht'] using hu

#print axioms peripheral_standard_affine_base_map
#print axioms peripheral_standard_affine_other_map
#print axioms peripheral_standard_affine_path_map
#print axioms peripheral_standard_affine_tuple_map
#print axioms peripheral_standard_finite_universal
end HodgeLean.Foundations.Program.G34Native
