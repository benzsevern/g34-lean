module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedComposition

@[expose] public section

/-! # Inverting actual based sphere representatives -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Inversion retains every labelled puncture and the actual regular base point.
Source: Hatcher, Algebraic Topology, §1.3, based homeomorphisms. -/
def PeripheralBasedHomeomorph.symm {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (E : PeripheralBasedHomeomorph b y) :
    PeripheralBasedHomeomorph b y where
  sphere := E.sphere.symm
  branch i := by
    apply E.sphere.injective
    rw [E.sphere.apply_symm_apply, E.branch]
  base := by
    apply E.sphere.injective
    rw [E.sphere.apply_symm_apply, E.base]

/-- Equality of the actual sphere maps determines the based representatives. -/
theorem PeripheralBasedHomeomorph.sphere_ext {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} {E F : PeripheralBasedHomeomorph b y}
    (h : E.sphere = F.sphere) : E = F := by
  cases E
  cases F
  cases h
  rfl

/-- Inverting the sphere map gives both literal inverse equations on the actual
based fundamental group. -/
theorem PeripheralBasedHomeomorph.symm_induced_inverse {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (E : PeripheralBasedHomeomorph b y) :
    E.symm.induced.comp E.induced = MonoidHom.id _ ∧
      E.induced.comp E.symm.induced = MonoidHom.id _ := by
  have hE : E.trans E.symm = PeripheralBasedHomeomorph.refl b y := by
    apply PeripheralBasedHomeomorph.sphere_ext
    apply Homeomorph.ext
    intro z
    exact E.sphere.symm_apply_apply z
  have hF : E.symm.trans E = PeripheralBasedHomeomorph.refl b y := by
    apply PeripheralBasedHomeomorph.sphere_ext
    apply Homeomorph.ext
    intro z
    exact E.sphere.apply_symm_apply z
  constructor
  · rw [← PeripheralBasedHomeomorph.trans_induced, hE,
      PeripheralBasedHomeomorph.refl_induced]
  · rw [← PeripheralBasedHomeomorph.trans_induced, hF,
      PeripheralBasedHomeomorph.refl_induced]

/-- The actual based sphere map induces an automorphism with its actual inverse map.
Source: Hatcher, Algebraic Topology, §1.3, functoriality of based fundamental groups. -/
def PeripheralBasedHomeomorph.inducedEquiv {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (E : PeripheralBasedHomeomorph b y) :
    FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y ≃*
      FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y where
  toFun := E.induced
  invFun := E.symm.induced
  left_inv x := DFunLike.congr_fun E.symm_induced_inverse.1 x
  right_inv x := DFunLike.congr_fun E.symm_induced_inverse.2 x
  map_mul' := E.induced.map_mul

/-- The automorphism retains the original induced homomorphism literally. -/
theorem PeripheralBasedHomeomorph.inducedEquiv_toMonoidHom {r : ℕ}
    {b : Fin r → OnePoint ℂ} {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    (E : PeripheralBasedHomeomorph b y) : E.inducedEquiv.toMonoidHom = E.induced := rfl

end HodgeLean.Foundations.Program.G34Native
