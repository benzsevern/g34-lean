module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A degree cutoff preserves injectivity of the images of individual terms under an additive functor. -/
theorem functor_stupidTrunc_X_injective {C D I I' : Type*}
    [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {c : ComplexShape I} {c' : ComplexShape I'} (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff]
    [∀ i, Injective (F.obj (K.X i))] (i' : I') :
    Injective (F.obj ((K.stupidTrunc e).X i')) := by
  classical
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    exact Injective.of_iso (F.mapIso (K.stupidTruncXIso e hi)).symm inferInstance
  · apply CategoryTheory.Limits.IsZero.injective
    exact F.map_isZero (K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi))

end HodgeLean.Foundations.Motives
