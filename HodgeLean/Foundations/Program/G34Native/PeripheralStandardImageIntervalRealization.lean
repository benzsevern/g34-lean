module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardImageCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPositiveIntervalRealization
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedImage
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedLoopMap
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalTransport

@[expose] public section

/-! # Positive interval twists on the explicit standard image frame -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A positive interval action on the actual image of the explicit standard
cell frame has an actual based sphere representative and one common conjugator.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §§9.1–9.3,
annular Dehn twists and their action on a cut basis. -/
theorem peripheral_standard_image_positive_interval_realization_aux {n : ℕ} (hn : 1 ≤ n)
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (s : PeripheralIntervalAction (peripheralStandardImageTuple n e))
    (hs : s.negative = false) :
    ∃ (E : PeripheralBasedHomeomorph (e ∘ peripheralStandardBranch n)
        (peripheralComplementHomeomorph (peripheralStandardBranch n) e (peripheralStandardBase n)))
      (g : FundamentalGroup
        ((Set.range (e ∘ peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralComplementHomeomorph (peripheralStandardBranch n) e (peripheralStandardBase n))),
      ∀ x, s.hom x = g * E.induced x * g⁻¹ := by
  let eB := peripheralComplementHomeomorph (peripheralStandardBranch n) e
  obtain ⟨q, hq⟩ := peripheral_pi1_equiv eB (peripheralStandardBase n)
  have htuple (j : Fin (n + 2)) :
      q (peripheralStandardTuple n j) = peripheralStandardImageTuple n e j := by
    change q.toMonoidHom (peripheralStandardTuple n j) = _
    rw [hq]
    rfl
  have hback (j : Fin (n + 2)) :
      q.symm (peripheralStandardImageTuple n e j) = peripheralStandardTuple n j := by
    rw [← htuple, q.symm_apply_apply]
  let t := s.map q.symm hback
  obtain ⟨F, g, hF⟩ := peripheral_standard_positive_interval_realization_aux hn t hs
  refine ⟨F.image e, q g, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := q.surjective x
  have ht : q (t.hom a) = s.hom (q a) := q.apply_symm_apply _
  have hi : (F.image e).induced (q a) = q (F.induced a) := by
    have hh := DFunLike.congr_fun (F.image_induced e) a
    change (F.image e).induced ((FundamentalGroup.map ⟨eB, eB.continuous⟩
      (peripheralStandardBase n)) a) =
      (FundamentalGroup.map ⟨eB, eB.continuous⟩ (peripheralStandardBase n)) (F.induced a) at hh
    rw [← hq] at hh
    exact hh
  rw [← ht, hF, map_mul, map_mul, map_inv, hi]

end HodgeLean.Foundations.Program.G34Native
