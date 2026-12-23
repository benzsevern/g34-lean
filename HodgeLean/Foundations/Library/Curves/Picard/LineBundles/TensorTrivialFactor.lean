module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorSymmetrySections
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarTensorActions

@[expose] public section

/-! # Actual tensor cancellation with a specified trivial factor

The right unit comparison transports module morphisms and their monicity.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- A specified trivial factor gives the actual right tensor comparison. -/
def tensorRightTrivialIso {X : Scheme} (M : X.Modules) {P : X.Modules}
    (e : P ≅ unit X) : tensor M P ≅ M :=
  tensorIso (Iso.refl M) e ≪≫ tensorRightUnit M

/-- The actual trivial-factor comparison is natural in module morphisms. -/
theorem tensorRightTrivialIso_naturality {X : Scheme} {M N P : X.Modules}
    (e : P ≅ unit X) (h : M ⟶ N) :
    tensorMap h (𝟙 P) ≫ (tensorRightTrivialIso N e).hom =
      (tensorRightTrivialIso M e).hom ≫ h := by
  have ht := tensorMap_interchange h e.hom
  change tensorMap h (𝟙 P) ≫ (tensorMap (𝟙 N) e.hom ≫ (tensorRightUnit N).hom) =
    (tensorMap (𝟙 M) e.hom ≫ (tensorRightUnit M).hom) ≫ h
  calc
    _ = (tensorMap h (𝟙 P) ≫ tensorMap (𝟙 N) e.hom) ≫ (tensorRightUnit N).hom := by
      simp only [Category.assoc]
    _ = (tensorMap (𝟙 M) e.hom ≫ tensorMap h (𝟙 (unit X))) ≫
        (tensorRightUnit N).hom := by rw [ht]
    _ = _ := by
      rw [Category.assoc, tensorRightUnit_naturality]
      simp only [Category.assoc]

/-- Tensoring by a specified actual trivial factor preserves monomorphisms. -/
theorem tensorMap_right_trivial_mono {X : Scheme} {M N P : X.Modules}
    (e : P ≅ unit X) (h : M ⟶ N) [Mono h] : Mono (tensorMap h (𝟙 P)) := by
  constructor
  intro Z a b hab
  apply (cancel_mono (tensorRightTrivialIso M e).hom).mp
  apply (cancel_mono h).mp
  simpa only [Category.assoc, tensorRightTrivialIso_naturality e h] using
    congrArg (fun k => k ≫ (tensorRightTrivialIso N e).hom) hab

/-- Tensoring by a specified actual trivial factor detects equality of morphisms. -/
theorem tensorMap_right_trivial_injective {X : Scheme} {M N P : X.Modules}
    (e : P ≅ unit X) (h k : M ⟶ N)
    (hh : tensorMap h (𝟙 P) = tensorMap k (𝟙 P)) : h = k := by
  have he := congrArg (fun z => z ≫ (tensorRightTrivialIso N e).hom) hh
  rw [tensorRightTrivialIso_naturality, tensorRightTrivialIso_naturality] at he
  exact (cancel_epi (tensorRightTrivialIso M e).hom).mp he

end HodgeLean.Foundations.Curves.Picard.LineBundles
