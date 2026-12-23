module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedInverse
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalTransport

@[expose] public section

/-! # Transporting actual interval representatives through a based sphere map -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A based comparison retaining every generator transports positive interval
representatives with one common image conjugator and the actual sphere composition. -/
theorem peripheral_positive_interval_realization_transport {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    (δ ε : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (E : PeripheralBasedHomeomorph b y) (he : ∀ j, E.induced (δ j) = ε j)
    (hreal : ∀ t : PeripheralIntervalAction ε, t.negative = false →
      ∃ (F : PeripheralBasedHomeomorph b y)
        (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
        ∀ x, t.hom x = g * F.induced x * g⁻¹)
    (s : PeripheralIntervalAction δ) (hs : s.negative = false) :
    ∃ (H : PeripheralBasedHomeomorph b y)
      (a : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, s.hom x = a * H.induced x * a⁻¹ := by
  let t := s.map E.inducedEquiv he
  obtain ⟨F, g, hF⟩ := hreal t hs
  let H := (E.trans F).trans E.symm
  refine ⟨H, E.symm.induced g, ?_⟩
  intro x
  have hx : E.symm.induced (E.induced x) = x :=
    DFunLike.congr_fun E.symm_induced_inverse.1 x
  have hmap : t.hom (E.induced x) = E.induced (s.hom x) := by
    change E.induced (s.hom (E.symm.induced (E.induced x))) = E.induced (s.hom x)
    rw [hx]
  have hback := congrArg E.symm.induced hmap
  have hcancel : E.symm.induced (E.induced (s.hom x)) = s.hom x :=
    DFunLike.congr_fun E.symm_induced_inverse.1 (s.hom x)
  rw [hcancel] at hback
  rw [← hback, hF, map_mul, map_mul, map_inv]
  dsimp only [H]
  rw [PeripheralBasedHomeomorph.trans_induced, PeripheralBasedHomeomorph.trans_induced]
  rfl

end HodgeLean.Foundations.Program.G34Native
