module

public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifferenceEvaluationProofs
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensorCoherence
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullbackComposition

/-! # Evaluation on the fibre of an actual tensor-difference lift -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion

namespace HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference

local notation "tensorModule" => HodgeLean.Foundations.Curves.Picard.LineBundles.tensor

private def fixedPullbackAlign {Y T : Scheme} (i : Y ⟶ Y) (x : T ⟶ Y) (hx : x ≫ i = x)
    (A : Y.Modules) : (Scheme.Modules.pullback x).obj A ≅
        (Scheme.Modules.pullback x).obj ((Scheme.Modules.pullback i).obj A) :=
  ((Scheme.Modules.pullbackCongr hx).app A).symm ≪≫ ((Scheme.Modules.pullbackComp x i).app A).symm

private theorem pullbackTensorHom_congr_inv {Y T : Scheme} {x y : T ⟶ Y} (h : x = y)
    (A B : Y.Modules) :
    ((Scheme.Modules.pullbackCongr h).app (tensorModule A B)).inv ≫ pullbackTensorHom x A B =
      pullbackTensorHom y A B ≫ tensorMap ((Scheme.Modules.pullbackCongr h).app A).inv
        ((Scheme.Modules.pullbackCongr h).app B).inv := by
  cases h
  change 𝟙 _ ≫ _ = _ ≫ tensorMap (𝟙 _) (𝟙 _)
  simp only [Category.id_comp, tensorMap_id, Category.comp_id]

private theorem fixedPullbackAlign_tensor {Y T : Scheme} (i : Y ⟶ Y) (x : T ⟶ Y)
    (hx : x ≫ i = x) (A B : Y.Modules) :
    (fixedPullbackAlign i x hx (tensorModule A B)).hom ≫
        (Scheme.Modules.pullback x).map (pullbackTensorHom i A B) ≫
        pullbackTensorHom x ((Scheme.Modules.pullback i).obj A)
          ((Scheme.Modules.pullback i).obj B) =
      pullbackTensorHom x A B ≫ tensorMap (fixedPullbackAlign i x hx A).hom
        (fixedPullbackAlign i x hx B).hom := by
  simp only [fixedPullbackAlign, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← pullbackTensorHom_composition, ← Category.assoc ((Scheme.Modules.pullbackCongr hx).app
    (tensorModule A B)).inv, pullbackTensorHom_congr_inv]
  simp only [Category.assoc, tensorMap_comp]

private theorem pullbackUnit_congr_inv {Y T : Scheme} {x y : T ⟶ Y} (h : x = y) :
    ((Scheme.Modules.pullbackCongr h).app (unit Y)).inv ≫ (pullbackUnit x).hom =
      (pullbackUnit y).hom := by
  cases h
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

private theorem fixedPullbackAlign_unit {Y T : Scheme} (i : Y ⟶ Y) (x : T ⟶ Y)
    (hx : x ≫ i = x) :
    (fixedPullbackAlign i x hx (unit Y)).hom ≫
        (Scheme.Modules.pullback x).map (pullbackUnit i).hom ≫ (pullbackUnit x).hom =
      (pullbackUnit x).hom := by
  simp only [fixedPullbackAlign, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackUnit_composition, pullbackUnit_congr_inv]

private theorem fixedPullbackAlign_naturality {Y T : Scheme} (i : Y ⟶ Y) (x : T ⟶ Y)
    (hx : x ≫ i = x) {A B : Y.Modules} (k : A ⟶ B) :
    (fixedPullbackAlign i x hx A).hom ≫
        (Scheme.Modules.pullback x).map ((Scheme.Modules.pullback i).map k) =
      (Scheme.Modules.pullback x).map k ≫ (fixedPullbackAlign i x hx B).hom := by
  let C := (Scheme.Modules.pullbackCongr hx).inv
  let D := (Scheme.Modules.pullbackComp x i).inv
  change (C.app A ≫ D.app A) ≫ ((Scheme.Modules.pullback i) ⋙
    (Scheme.Modules.pullback x)).map k = (Scheme.Modules.pullback x).map k ≫
      C.app B ≫ D.app B
  rw [Category.assoc, ← D.naturality, ← Category.assoc, ← C.naturality, Category.assoc]

/-- The fixed action of the actual tensor lift commutes with the fibre tensor comparison. -/
theorem fixedLineAction_tensor {Y T : Scheme} (A B : Line Y) (i : Y ⟶ Y)
    (x : T ⟶ Y) (hx : x ≫ i = x)
    (φ : (Scheme.Modules.pullback i).obj A.module ≅ A.module)
    (ψ : (Scheme.Modules.pullback i).obj B.module ≅ B.module) :
    fixedLineAction (A.tensor B) i x hx (pullbackTensorIso i A B ≪≫ tensorIso φ ψ) ≪≫
        pullbackTensorIso x A B =
      pullbackTensorIso x A B ≪≫ tensorIso (fixedLineAction A i x hx φ)
        (fixedLineAction B i x hx ψ) := by
  apply Iso.ext
  let F := Scheme.Modules.pullback x
  let G := Scheme.Modules.pullback i
  let a := fixedPullbackAlign i x hx
  change ((a (tensorModule A.module B.module)).hom ≫
      F.map ((pullbackTensorIso i A B ≪≫ tensorIso φ ψ).hom)) ≫
        pullbackTensorHom x A.module B.module =
      pullbackTensorHom x A.module B.module ≫
        tensorMap ((a A.module).hom ≫ F.map φ.hom) ((a B.module).hom ≫ F.map ψ.hom)
  have h₁ : (pullbackTensorIso i A B).hom = pullbackTensorHom i A.module B.module := rfl
  have hn : F.map (tensorMap φ.hom ψ.hom) ≫ pullbackTensorHom x A.module B.module =
      pullbackTensorHom x (G.obj A.module) (G.obj B.module) ≫
        tensorMap (F.map φ.hom) (F.map ψ.hom) := pullbackTensorHom_naturality x φ.hom ψ.hom
  have ha : (a (tensorModule A.module B.module)).hom ≫
      F.map (pullbackTensorHom i A.module B.module) ≫
        pullbackTensorHom x (G.obj A.module) (G.obj B.module) =
      pullbackTensorHom x A.module B.module ≫ tensorMap (a A.module).hom (a B.module).hom :=
    fixedPullbackAlign_tensor i x hx A.module B.module
  simp only [Iso.trans_hom, h₁, tensorIso_hom, Functor.map_comp, Category.assoc]
  rw [hn, ← Category.assoc (F.map (pullbackTensorHom i A.module B.module)),
    ← Category.assoc ((a (tensorModule A.module B.module)).hom), ha,
    Category.assoc, tensorMap_comp]

/-- A lift compatible with an evaluation has identity action on its fixed fibre. -/
private theorem fixedLineAction_eq_refl_of_evaluation {Y T : Scheme} (A : Line Y)
    (i : Y ⟶ Y) (x : T ⟶ Y) (hx : x ≫ i = x)
    (φ : (Scheme.Modules.pullback i).obj A.module ≅ A.module) (v : A.module ≅ unit Y)
    (hφ : φ.hom ≫ v.hom = (Scheme.Modules.pullback i).map v.hom ≫ (pullbackUnit i).hom) :
    fixedLineAction A i x hx φ = Iso.refl _ := by
  let F := Scheme.Modules.pullback x
  let a := fixedPullbackAlign i x hx
  apply Iso.ext
  apply (cancel_mono (F.mapIso v ≪≫ pullbackUnit x).hom).1
  change ((a A.module).hom ≫ F.map φ.hom) ≫ F.map v.hom ≫ (pullbackUnit x).hom =
      𝟙 _ ≫ F.map v.hom ≫ (pullbackUnit x).hom
  calc
    _ = (a A.module).hom ≫ F.map (φ.hom ≫ v.hom) ≫ (pullbackUnit x).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (a A.module).hom ≫ F.map ((Scheme.Modules.pullback i).map v.hom) ≫
        F.map (pullbackUnit i).hom ≫ (pullbackUnit x).hom := by
      simp only [hφ, Functor.map_comp, Category.assoc]
    _ = (F.map v.hom ≫ (a (unit Y)).hom) ≫ F.map (pullbackUnit i).hom ≫
        (pullbackUnit x).hom := by
      rw [← fixedPullbackAlign_naturality i x hx v.hom, Category.assoc]
    _ = _ := by
      have hu : (a (unit Y)).hom ≫ F.map (pullbackUnit i).hom ≫ (pullbackUnit x).hom =
          (pullbackUnit x).hom := fixedPullbackAlign_unit i x hx
      simp only [Category.assoc, hu, Category.id_comp]

/-- The fixed actions of the two denominator factors preserve the fibre evaluation. -/
theorem tensorDifference_denominator_fixed_actions {Y T : Scheme} (M : Line Y)
    (i : Y ⟶ Y) (x : T ⟶ Y) (hx : x ≫ i = x)
    (φ : (Scheme.Modules.pullback i).obj M.module ≅ M.module) :
    let A := M.dual.pullback i
    let v := tensorSymmetry M.dual.module M.module ≪≫ M.contraction
    let ψ := cancelTensorRight A M.dual M
      (tensorIso (Iso.refl A.module) φ.symm ≪≫ M.pullbackDualContraction i ≪≫ v.symm)
    tensorIso (fixedLineAction M.dual i x hx ψ) (fixedLineAction M i x hx φ) = Iso.refl _ := by
  intro A v ψ
  let s := pullbackTensorIso i M.dual M
  let k := s ≪≫ tensorIso ψ φ
  have h := tensorDifference_denominator_respects_evaluation M i φ
  change tensorIso ψ φ ≪≫ v = M.pullbackDualContraction i at h
  let w := (Scheme.Modules.pullback i).mapIso v ≪≫ pullbackUnit i
  have hk : k ≪≫ v = w :=
    (Iso.trans_assoc s (tensorIso ψ φ) v).trans
      ((congrArg (fun q ↦ s ≪≫ q) h).trans (Iso.self_symm_id_assoc s w))
  have hfixed := fixedLineAction_eq_refl_of_evaluation (M.dual.tensor M) i x hx k v
    (congrArg Iso.hom hk)
  have ht := fixedLineAction_tensor M.dual M i x hx ψ φ
  change fixedLineAction (M.dual.tensor M) i x hx k ≪≫ _ = _ at ht
  rw [hfixed] at ht
  let t := pullbackTensorIso x M.dual M
  have hts := (Iso.refl_trans t).symm.trans ht
  have hc := congrArg (fun q ↦ t.symm ≪≫ q) hts
  exact (Iso.symm_self_id_assoc t _).symm.trans (hc.symm.trans (Iso.symm_self_id t))

#print axioms fixedLineAction_tensor
#print axioms tensorDifference_denominator_fixed_actions

end HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference
