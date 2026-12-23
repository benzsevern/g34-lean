module
-- shake: keep-all

public import HodgeLean.Foundations.SegreProjectiveSupplierDefs
import HodgeLean.Foundations.SegreProjectiveBaseChange

public section

noncomputable section

open HodgeLean.Foundations

namespace HodgeLean.Papers.YunG2.Draft.SegreSupplier.SegreSupplierProofs

open CategoryTheory Limits AlgebraicGeometry ProjectiveSpace

theorem spec_g3c_segre_over_aux (T : Scheme.{0}) (n m : ℕ) :
    IsClosedImmersion (g3c_relativeSegre T n m) ∧
      g3c_relativeSegre T n m ≫ toBase (Fin (n * m + n + m + 1)) T =
        pullback.fst _ _ ≫ toBase (Fin (n + 1)) T := by
  let idxEquiv : Fin (n + 1) × Fin (m + 1) ≃ Fin (n * m + n + m + 1) :=
    finProdFinEquiv.trans (finCongr (by ring))
  let φ : g3c_segreTarget n m ≅ g3c_P (n * m + n + m) :=
    projCoordinateReindex idxEquiv
  let a := g3c_absoluteSegre n m ≫ φ.hom
  let e := g3c_projectiveProductBaseChangeIso T n m
  let q := pullback.map (terminal.from T) (terminal.from (g3c_prod n m))
    (terminal.from T) (terminal.from (g3c_P (n * m + n + m)))
    (𝟙 T) a (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  letI : IsClosedImmersion (g3c_absoluteSegre n m) :=
    spec_g3c_segre_isClosedImmersion_aux n m (g3c_absoluteSegre n m)
      (fun i j => (g3c_prodCover n m).ι_glueMorphisms _ _ (i, j))
  letI : IsClosedImmersion a := IsClosedImmersion.comp (g3c_absoluteSegre n m) φ.hom
  letI : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  letI : IsClosedImmersion q := MorphismProperty.pullbackMap
    (P := @IsClosedImmersion) (i₁ := 𝟙 T) (i₂ := a)
    (by infer_instance) (by infer_instance) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  refine ⟨IsClosedImmersion.comp e.hom q, ?_⟩
  change (e.hom ≫ q) ≫ pullback.fst _ _ = _
  have hq : q ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝟙 T :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, hq, Category.comp_id]
  exact (g3c_projectiveProductBaseChangeIso_projections T n m).1

end HodgeLean.Papers.YunG2.Draft.SegreSupplier.SegreSupplierProofs

namespace HodgeLean.Foundations

open HodgeLean.Papers.YunG2.Draft.SegreSupplier
open CategoryTheory Limits AlgebraicGeometry ProjectiveSpace

theorem spec_g3c_isProjective_pullback_aux {X Y T : Scheme.{0}} (f : X ⟶ T) (g : Y ⟶ T)
    [IsProjective f] [IsProjective g] : IsProjective (pullback.fst f g ≫ f) := by
  obtain ⟨F⟩ := (inferInstance : IsProjective f).nonempty_presentation
  obtain ⟨G⟩ := (inferInstance : IsProjective g).nonempty_presentation
  letI : IsClosedImmersion F.immersion := F.isClosedImmersion
  letI : IsClosedImmersion G.immersion := G.isClosedImmersion
  let s := HodgeLean.Papers.YunG2.Draft.SegreSupplier.g3c_relativeSegre T
    F.ambientDimension G.ambientDimension
  obtain ⟨hs, hsover⟩ := HodgeLean.Papers.YunG2.Draft.SegreSupplier.SegreSupplierProofs.spec_g3c_segre_over_aux T
    F.ambientDimension G.ambientDimension
  let i := pullback.map f g
    (toBase (Fin (F.ambientDimension + 1)) T)
    (toBase (Fin (G.ambientDimension + 1)) T)
    F.immersion G.immersion (𝟙 T)
    (by simpa only [Category.comp_id] using F.immersion_toBase.symm)
    (by simpa only [Category.comp_id] using G.immersion_toBase.symm)
  letI : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hi : IsClosedImmersion i := MorphismProperty.pullbackMap
    (P := @IsClosedImmersion) (i₁ := F.immersion) (i₂ := G.immersion)
    (by infer_instance) (by infer_instance) F.immersion_toBase.symm G.immersion_toBase.symm
  letI : IsClosedImmersion i := hi
  letI : IsClosedImmersion s := hs
  let d := F.ambientDimension * G.ambientDimension + F.ambientDimension + G.ambientDimension
  refine ⟨⟨{ ambientDimension := d, immersion := i ≫ s, immersion_toBase := ?_ }⟩⟩
  rw [Category.assoc, hsover]
  simp only [← Category.assoc]
  rw [show i ≫ pullback.fst _ _ = pullback.fst f g ≫ F.immersion by
    dsimp [i]
    simp only [pullback.lift_fst]]
  rw [Category.assoc, F.immersion_toBase]

end HodgeLean.Foundations
