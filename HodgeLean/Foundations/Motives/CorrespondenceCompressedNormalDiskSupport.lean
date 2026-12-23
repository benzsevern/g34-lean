module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskMap
public import HodgeLean.Foundations.Motives.CorrespondenceProductNormalSliceSupport

@[expose] public section

/-! # Exact original product supports under actual compressed normal disks -/
noncomputable section
open AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original compressed normal-disk map pulls an original product
support back to exactly its original marked-point fibre at zero disk coordinate.
Source: Fulton, Intersection Theory, §19.1; Bott--Tu, §6. -/
theorem compressedNormalDiskMap_product_support_preimage
    {A M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : M) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (V : Set (Fin c → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin c → ℂ) ρ ⊆ V)
    (T : Set (A × M)) (hTS : ∀ a ∈ T, a.2 ∈ S) :
    (fun a : A × (Fin c → ℂ) => (a.1, compressedNormalDiskMap r c e S hS x V hV ρ hρ hball a.2)) ⁻¹' T =
      {a : A | (a, x) ∈ T} ×ˢ ({0} : Set (Fin c → ℂ)) := by
  let κ := fun v : Fin c → ℂ => OpenPartialHomeomorph.univBall (0 : Fin c → ℂ) ρ (v + 0)
  have hκ : ∀ v, κ v = 0 ↔ v = 0 := by
    intro v
    constructor
    · intro hv
      have hzero : OpenPartialHomeomorph.univBall (0 : Fin c → ℂ) ρ 0 = 0 :=
        OpenPartialHomeomorph.univBall_apply_zero _ _
      have hi := injective_complexUnivBall c (0 : Fin c → ℂ) ρ (hv.trans hzero.symm)
      simpa only [add_zero] using hi
    · rintro rfl
      simpa only [κ, zero_add] using OpenPartialHomeomorph.univBall_apply_zero (0 : Fin c → ℂ) ρ
  have hκV : ∀ v, κ v ∈ V := by
    intro v
    apply hball
    rw [← OpenPartialHomeomorph.univBall_target (0 : Fin c → ℂ) hρ]
    exact (OpenPartialHomeomorph.univBall (0 : Fin c → ℂ) ρ).map_source (by simp)
  have hκtarget : ∀ v, ((e x).1, κ v) ∈ e.target := fun v => hV _ (hκV v)
  exact product_support_preimage_parametrized_normal_disk r c e x hx hx0 S hS κ 0 hκ hκtarget T hTS

end HodgeLean.Foundations.Motives
