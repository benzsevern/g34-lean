module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedMapNaturality

@[expose] public section

/-! # Transporting an actual based sphere representative to its ambient image -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Conjugate the actual sphere map through one retained ambient homeomorphism.
Source: Hatcher, Algebraic Topology, §1.3, transport of based maps. -/
def PeripheralBasedHomeomorph.image {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (F : PeripheralBasedHomeomorph b y)
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    PeripheralBasedHomeomorph (e ∘ b) (peripheralComplementHomeomorph b e y) where
  sphere := e.symm.trans (F.sphere.trans e)
  branch i := by
    change e (F.sphere (e.symm (e (b i)))) = e (b i)
    rw [e.symm_apply_apply, F.branch]
  base := by
    change e (F.sphere (e.symm (e (y : OnePoint ℂ)))) = e y
    rw [e.symm_apply_apply, F.base]

/-- The restricted maps commute pointwise before taking fundamental groups. -/
theorem PeripheralBasedHomeomorph.image_punctured {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (F : PeripheralBasedHomeomorph b y)
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (z : {w : OnePoint ℂ // w ∉ Set.range b}) :
    (F.image e).punctured (peripheralComplementHomeomorph b e z) =
      peripheralComplementHomeomorph b e (F.punctured z) := by
  apply Subtype.ext
  change e (F.sphere (e.symm (e (z : OnePoint ℂ)))) = e (F.sphere z)
  rw [e.symm_apply_apply]

/-- The actual ambient conjugation retains the commuting square on based classes. -/
theorem PeripheralBasedHomeomorph.image_induced {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (F : PeripheralBasedHomeomorph b y)
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    (F.image e).induced.comp
        (FundamentalGroup.map ⟨peripheralComplementHomeomorph b e,
          (peripheralComplementHomeomorph b e).continuous⟩ y) =
      (FundamentalGroup.map ⟨peripheralComplementHomeomorph b e,
          (peripheralComplementHomeomorph b e).continuous⟩ y).comp F.induced := by
  exact peripheral_based_map_naturality
    ⟨peripheralComplementHomeomorph b e, (peripheralComplementHomeomorph b e).continuous⟩
    ⟨F.punctured, F.punctured.continuous⟩
    ⟨(F.image e).punctured, (F.image e).punctured.continuous⟩ y
    F.punctured_base (F.image e).punctured_base (F.image_punctured e)

end HodgeLean.Foundations.Program.G34Native
