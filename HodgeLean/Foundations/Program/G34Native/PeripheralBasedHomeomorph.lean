module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCellsDefs
public import HodgeLean.Foundations.Program.G34Native.PeripheralArcTransport

@[expose] public section

/-! # Based homeomorphisms retaining the labelled punctures -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Actual sphere homeomorphism fixing each labelled puncture and the regular base point.
Source: Hatcher, Algebraic Topology, §1.3, based maps of punctured surfaces. -/
structure PeripheralBasedHomeomorph {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b}) where
  sphere : OnePoint ℂ ≃ₜ OnePoint ℂ
  branch : ∀ i, sphere (b i) = b i
  base : sphere (y : OnePoint ℂ) = y

/-- Restrict the actual homeomorphism to the same punctured sphere. -/
def PeripheralBasedHomeomorph.punctured {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (E : PeripheralBasedHomeomorph b y) :
    {z : OnePoint ℂ // z ∉ Set.range b} ≃ₜ {z : OnePoint ℂ // z ∉ Set.range b} :=
  E.sphere.subtype (fun z => by
    constructor
    · rintro hz ⟨i, hi⟩
      exact hz ⟨i, E.sphere.injective ((E.branch i).trans hi)⟩
    · rintro hz ⟨i, hi⟩
      exact hz ⟨i, (E.branch i).symm.trans (congrArg E.sphere hi)⟩)

/-- The restriction fixes the chosen point as an equality of subtypes. -/
theorem PeripheralBasedHomeomorph.punctured_base {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (E : PeripheralBasedHomeomorph b y) :
    E.punctured y = y := Subtype.ext E.base

/-- The induced homomorphism uses the retained equality at the actual base point. -/
def PeripheralBasedHomeomorph.induced {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (E : PeripheralBasedHomeomorph b y) :
    FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →*
      FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y :=
  FundamentalGroup.mapOfEq ⟨E.punctured, E.punctured.continuous⟩ E.punctured_base

/-- The identity fixes both the labelled punctures and the specified base point. -/
def PeripheralBasedHomeomorph.refl {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b}) : PeripheralBasedHomeomorph b y :=
  ⟨Homeomorph.refl _, fun _ => rfl, rfl⟩

/-- The identity sphere map induces the identity on the actual based fundamental group. -/
theorem PeripheralBasedHomeomorph.refl_induced {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b}) :
    (PeripheralBasedHomeomorph.refl b y).induced =
      MonoidHom.id (FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y) := by
  ext p
  obtain ⟨a, ha⟩ := Quotient.exists_rep p.toPath
  have hp : FundamentalGroup.fromPath ⟦a⟧ = p := congrArg FundamentalGroup.fromPath ha
  rw [← hp, PeripheralBasedHomeomorph.induced, FundamentalGroup.mapOfEq_apply]
  rfl

#print axioms PeripheralBasedHomeomorph.refl
#print axioms PeripheralBasedHomeomorph.refl_induced
#print axioms PeripheralBasedHomeomorph.punctured
#print axioms PeripheralBasedHomeomorph.punctured_base
#print axioms PeripheralBasedHomeomorph.induced

end HodgeLean.Foundations.Program.G34Native
