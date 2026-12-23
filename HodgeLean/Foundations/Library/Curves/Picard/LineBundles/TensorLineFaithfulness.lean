module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorTrivialFactor
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalModuleMorphisms
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LinePullbackTensor

@[expose] public section

/-! # Actual tensor cancellation on line module morphisms

Local trivial factors detect morphisms after the actual pullback tensor comparison.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Equality of actual line tensor maps persists in pulled-back tensor coordinates. -/
theorem pullback_tensorMap_right_eq {X Y : Scheme} (f : X ⟶ Y) (M N P : Line Y)
    (h k : M.module ⟶ N.module)
    (hh : tensorMap h (𝟙 P.module) = tensorMap k (𝟙 P.module)) :
    tensorMap ((Scheme.Modules.pullback f).map h) (𝟙 ((Scheme.Modules.pullback f).obj P.module)) =
      tensorMap ((Scheme.Modules.pullback f).map k) (𝟙 ((Scheme.Modules.pullback f).obj P.module)) := by
  have hn := pullbackTensorHom_naturality f h (𝟙 P.module)
  have hk := pullbackTensorHom_naturality f k (𝟙 P.module)
  simp only [CategoryTheory.Functor.map_id] at hn hk
  letI := pullbackTensorHom_isIso_line f M P
  apply (cancel_epi (pullbackTensorHom f M.module P.module)).mp
  rw [← hn, ← hk, (Scheme.Modules.pullback f).congr_map hh]

/-- Tensoring actual line module morphisms by a line on the right detects equality. -/
theorem tensorMap_right_line_injective {X : Scheme} (M N P : Line X)
    (h k : M.module ⟶ N.module)
    (hh : tensorMap h (𝟙 P.module) = tensorMap k (𝟙 P.module)) : h = k := by
  apply module_hom_ext_local (X := X) (M := M.module) (N := N.module) h k
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := P.trivial x
  let f := U.ι
  let eP : (Scheme.Modules.pullback f).obj P.module ≅ unit U.toScheme :=
    ((Scheme.Modules.restrictFunctorIsoPullback f).app P.module).symm ≪≫ e
  have hp := pullback_tensorMap_right_eq f M N P h k hh
  have he := tensorMap_right_trivial_injective eP
    ((Scheme.Modules.pullback f).map h) ((Scheme.Modules.pullback f).map k) hp
  exact ⟨U, hx, eq_map_natIso (Scheme.Modules.restrictFunctorIsoPullback f).symm h k he⟩

/-- Tensoring actual line module morphisms by a line on the left detects equality. -/
theorem tensorMap_left_line_injective {X : Scheme} (M N P : Line X)
    (h k : M.module ⟶ N.module)
    (hh : tensorMap (𝟙 P.module) h = tensorMap (𝟙 P.module) k) : h = k := by
  have he := congrArg (fun z => z ≫ (tensorSymmetry P.module N.module).hom) hh
  rw [tensorSymmetry_naturality, tensorSymmetry_naturality] at he
  have ht := (cancel_epi (tensorSymmetry P.module M.module).hom).mp he
  exact tensorMap_right_line_injective M N P h k ht

end HodgeLean.Foundations.Curves.Picard.LineBundles
