module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCoherenceDefs
public import HodgeLean.Foundations.Library.Hurwitz.CoverFamily

/-! The punctured projection of a topological family of the literal marked covers. -/
@[expose] public section

noncomputable section
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native

/-- Restrict the total family projection and sphere map to the moving branch complement.
Source: `TopologicalCoverFamily.sphere_fibre` and `PuncturedCoverConfiguration`. -/
def puncturedConfigurationMap {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} (F : TopologicalCoverFamily D) :
    {z : F.Total // F.sphere z ∈ (D (F.projection z)).puncturedBase} →
      PuncturedCoverConfiguration D :=
  fun z ↦ ⟨(F.projection z.val, F.sphere z.val), z.property⟩

example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} (F : TopologicalCoverFamily D)
    (z : {z : F.Total // F.sphere z ∈ (D (F.projection z)).puncturedBase}) :
    (puncturedConfigurationMap F z).val.1 = F.projection z.val := rfl

end HodgeLean.Foundations.Program.G34Native
