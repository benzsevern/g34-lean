module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlasDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingAtlasDefs

@[expose] public section

/-! # Coordinates on a moving punctured sphere -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The complement of the branch graphs in the parameter space times the sphere.
Source: `GaloisCurveCover.puncturedBase` and G34 v1.5, Lemma 8.2. -/
abbrev PuncturedCoverConfiguration {B G : Type} [Group G] {r : ℕ}
    (D : B → GaloisCurveCover G r) :=
  {z : B × OnePoint ℂ // z.2 ∈ (D z.1).puncturedBase}

example {B G : Type} [Group G] {r : ℕ} (D : B → GaloisCurveCover G r)
    (b : B) (y : (D b).puncturedBase) : PuncturedCoverConfiguration D :=
  ⟨(b, y.val), y.property⟩

/-- Inclusion of an actual punctured cover base at its own parameter.
Source: `PuncturedCoverConfiguration`. -/
def puncturedCoverConfigurationFibre {B G : Type} [TopologicalSpace B] [Group G]
    {r : ℕ} (D : B → GaloisCurveCover G r) (b : B) :
    C((D b).puncturedBase, PuncturedCoverConfiguration D) :=
  ⟨fun y ↦ ⟨(b, y.val), y.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    (D : B → GaloisCurveCover G r) (b : B) (y : (D b).puncturedBase) :
    (puncturedCoverConfigurationFibre D b y).val.1 = b := rfl

/-- A jointly continuous trivialization of the moving complements, normalized at the
reference parameter. The fibre homeomorphisms express its restriction to each parameter.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `PuncturedCoverConfiguration`. -/
structure CoverConfigurationTrivialization {B G : Type} [TopologicalSpace B] [Group G]
    {r : ℕ} (D : B → GaloisCurveCover G r) (b₀ : B) where
  chart : (B × (D b₀).puncturedBase) ≃ₜ PuncturedCoverConfiguration D
  move : ∀ b, (D b₀).puncturedBase ≃ₜ (D b).puncturedBase
  chart_fibre : ∀ b y, chart (b, y) = puncturedCoverConfigurationFibre D b (move b y)
  move_reference : ∀ y, move b₀ y = y

example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    (D : GaloisCurveCover G r) (b₀ : B) :
    CoverConfigurationTrivialization (fun _ : B ↦ D) b₀ where
  chart :=
    { toFun := fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
      invFun := fun p ↦ (p.val.1, ⟨p.val.2, p.property⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  move := fun _ ↦ Homeomorph.refl _
  chart_fibre := fun _ _ ↦ rfl
  move_reference := fun _ ↦ rfl

end HodgeLean.Foundations.Program.G34Native
