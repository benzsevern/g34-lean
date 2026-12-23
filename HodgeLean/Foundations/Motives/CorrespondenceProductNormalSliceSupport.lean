module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphNormalSliceSupport

@[expose] public section

/-! # Literal product supports pulled back by parametrized normal disks -/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Every original product support projecting into a flattened target support
pulls back to its exact marked-point fibre and the zero disk parameter.
Source: Fulton, Intersection Theory, §19.1, transverse normal-disk calculation. -/
theorem product_support_preimage_parametrized_normal_disk
    {A M D : Type} [TopologicalSpace M] (r p : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : M) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (κ : D → (Fin p → ℂ)) (d0 : D) (hκ : ∀ d, κ d = 0 ↔ d = d0)
    (hκtarget : ∀ d, ((e x).1, κ d) ∈ e.target)
    (T : Set (A × M)) (hTS : ∀ a ∈ T, a.2 ∈ S) :
    (fun a : A × D => (a.1, e.symm ((e x).1, κ a.2))) ⁻¹' T =
      {a : A | (a, x) ∈ T} ×ˢ ({d0} : Set D) := by
  have hzero : e.symm ((e x).1, (0 : Fin p → ℂ)) = x := by
    have he : ((e x).1, (0 : Fin p → ℂ)) = e x := Prod.ext rfl hx0.symm
    rw [he, e.left_inv hx]
  ext a
  change (a.1, e.symm ((e x).1, κ a.2)) ∈ T ↔ (a.1, x) ∈ T ∧ a.2 = d0
  constructor
  · intro ha
    have hbase := hTS _ ha
    have hnormal := (hS _ (e.map_target (hκtarget a.2))).mp hbase
    rw [e.right_inv (hκtarget a.2)] at hnormal
    have hk : κ a.2 = 0 := hnormal
    exact ⟨(by simpa only [hk, hzero] using ha), (hκ a.2).mp hk⟩
  · rintro ⟨ha, hd⟩
    have hk : κ a.2 = 0 := (hκ a.2).mpr hd
    simpa only [hk, hzero] using ha

end HodgeLean.Foundations.Motives
