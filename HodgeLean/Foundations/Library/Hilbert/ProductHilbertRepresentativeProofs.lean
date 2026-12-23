module

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentationInputs
public import HodgeLean.Foundations.Library.Hilbert.ProductHilbertPullback
import HodgeLean.Foundations.Algebraic.GrassmannianProjProofs
import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbeddingProofs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_comp)
open HodgeLean.Foundations.Program.G34Native (IsRelativeHilbertFamily RelativeHilbertRepresentative)

namespace HodgeLean.Foundations.Library.Hilbert.ProductHilbertRepresentativeProofs

open RelativeHilbertPresentationInputs

private abbrev twist (S : Over (Spec ↧ℂ)) (N : ℕ) (d : ℕ) :=
  (Scheme.Modules.pullback (pullback.snd S.hom (degreeProjectiveSpace N).hom)).obj
    (projectiveDegreeTwist N d)

/-- The product map along a base morphism commutes with the projective-space projections. -/
private theorem productMap_overGroundMap_fst {S : Over (Spec ↧ℂ)} (N : ℕ) {T U : Over S.left}
    (g : T ⟶ U) :
    productMap (degreeProjectiveSpace N) (ProductHilbertPullback.overGroundMap g) ≫
      pullback.fst (degreeProjectiveSpace N).hom (U.hom ≫ S.hom) =
      pullback.fst (degreeProjectiveSpace N).hom (T.hom ≫ S.hom) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The product map along a base morphism covers the base morphism. -/
private theorem productMap_overGroundMap_snd {S : Over (Spec ↧ℂ)} (N : ℕ) {T U : Over S.left}
    (g : T ⟶ U) :
    productMap (degreeProjectiveSpace N) (ProductHilbertPullback.overGroundMap g) ≫
      pullback.snd (degreeProjectiveSpace N).hom (U.hom ≫ S.hom) =
      pullback.snd (degreeProjectiveSpace N).hom (T.hom ≫ S.hom) ≫ g.left :=
  pullback.lift_snd _ _ _

/-- Comparison naturality for any map of relative products with the expected projections. -/
private theorem comparison_naturality_of_projections {S : Over (Spec ↧ℂ)} (N : ℕ)
    {T U : Over S.left} (g : T ⟶ U)
    (m : pullback (ProductHilbertPullback.projection S N) T.hom ⟶
      pullback (ProductHilbertPullback.projection S N) U.hom)
    (hfst : m ≫ pullback.fst (ProductHilbertPullback.projection S N) U.hom =
      pullback.fst (ProductHilbertPullback.projection S N) T.hom)
    (hsnd : m ≫ pullback.snd (ProductHilbertPullback.projection S N) U.hom =
      pullback.snd (ProductHilbertPullback.projection S N) T.hom ≫ g.left) :
    (ProductHilbertPullback.comparison S N T.hom).hom ≫
      productMap (degreeProjectiveSpace N) (ProductHilbertPullback.overGroundMap g) =
      m ≫ (ProductHilbertPullback.comparison S N U.hom).hom := by
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans <|
      (congrArg ((ProductHilbertPullback.comparison S N T.hom).hom ≫ ·)
        (productMap_overGroundMap_fst N g)).trans <|
      (ProductHilbertPullback.comparison_fst S N T.hom).trans <|
      (congrArg (· ≫ pullback.snd S.hom (degreeProjectiveSpace N).hom) hfst).symm.trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (m ≫ ·) (ProductHilbertPullback.comparison_fst S N U.hom)).symm.trans
        (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).trans <|
      (congrArg ((ProductHilbertPullback.comparison S N T.hom).hom ≫ ·)
        (productMap_overGroundMap_snd N g)).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ g.left) (ProductHilbertPullback.comparison_snd S N T.hom)).trans <|
      hsnd.symm.trans <|
      (congrArg (m ≫ ·) (ProductHilbertPullback.comparison_snd S N U.hom)).symm.trans
        (Category.assoc _ _ _).symm

/-- Pullback comparison naturality for a morphism of test schemes over the base. -/
theorem productHilbertComparison_naturality_aux {S : Over (Spec ↧ℂ)} (N : ℕ) {T U : Over S.left}
    (g : T ⟶ U) :
    (ProductHilbertPullback.comparison S N T.hom).hom ≫
      productMap (degreeProjectiveSpace N) (ProductHilbertPullback.overGroundMap g) =
      (pullback.map (ProductHilbertPullback.projection S N) T.hom
        (ProductHilbertPullback.projection S N) U.hom (𝟙 _) g.left (𝟙 _) (by simp) (by simp only [Category.comp_id, Over.w])) ≫ (ProductHilbertPullback.comparison S N U.hom).hom :=
  comparison_naturality_of_projections N g _
    ((pullback.lift_fst _ _ _).trans (Category.comp_id _)) (pullback.lift_snd _ _ _)

#print axioms productHilbertComparison_naturality_aux

private theorem relative_iff_fixed (S : Over (Spec ↧ℂ)) (N : ℕ) (P : Polynomial ℚ)
    (T : Over S.left) (I : (pullback (ProductHilbertPullback.projection S N) T.hom).IdealSheafData) :
    IsRelativeHilbertFamily (ProductHilbertPullback.projection S N) T.hom (twist S N) P I ↔
      IsFixedHilbertFamily (degreeProjectiveSpace N) (ProductHilbertPullback.overGround S T) (projectiveDegreeTwist N) P
        (I.map (ProductHilbertPullback.comparison S N T.hom).hom) := by
  let π := (degreeProjectiveSpace N).hom
  let p := ProductHilbertPullback.projection S N
  let j := (ProductHilbertPullback.comparison S N T.hom).hom
  have : IsIso j := inferInstanceAs (IsIso (ProductHilbertPullback.comparison S N T.hom).hom)
  have : IsClosedImmersion j := inferInstance
  obtain ⟨φ, hφ⟩ := HilbertClosedEmbeddingProofs.subscheme_iso_map j I _ rfl
  have hp : φ.hom ≫ (I.map j).subschemeι ≫ pullback.snd π (T.hom ≫ S.hom) =
      I.subschemeι ≫ pullback.snd p T.hom := by
    rw [← Category.assoc, hφ, Category.assoc]
    exact congrArg (I.subschemeι ≫ ·) (ProductHilbertPullback.comparison_snd S N T.hom)
  dsimp only [IsRelativeHilbertFamily, IsFixedHilbertFamily, HasGeometricHilbertPolynomial]
  refine HilbertClosedEmbeddingProofs.and5_congr
    (HilbertClosedEmbeddingProofs.morphismConditions_iff_of_iso φ _ _ hp) ?_
  have pointwise (K : Type) [Field K] [IsAlgClosed K] (z : Spec (CommRingCat.of K) ⟶ T.left)
      (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ) (hz : z ≫ (T.hom ≫ S.hom) = s) :
      let a := pullback.map p (z ≫ T.hom) p T.hom (𝟙 _) z (𝟙 _) (by simp) (by simp)
      let b := productMap (degreeProjectiveSpace N)
        (Over.homMk z hz : Over.mk s ⟶ ProductHilbertPullback.overGround S T)
      let A := I.comap a
      let B := (I.map j).comap b
      (∃ k : ℕ, ∀ d ≥ k,
        let M := (Scheme.Modules.pushforward (A.subschemeι ≫ pullback.snd p (z ≫ T.hom))).obj
          ((Scheme.Modules.pullback (A.subschemeι ≫ pullback.fst p (z ≫ T.hom))).obj (twist S N d))
        Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) ∧
          (Module.finrank Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)) ↔
      (∃ k : ℕ, ∀ d ≥ k,
        let M := (Scheme.Modules.pushforward (B.subschemeι ≫ pullback.snd π s)).obj
          ((Scheme.Modules.pullback (B.subschemeι ≫ pullback.fst π s)).obj (projectiveDegreeTwist N d))
        Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) ∧
          (Module.finrank Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)) := by
    have hz' : (z ≫ T.hom) ≫ S.hom = s := (Category.assoc _ _ _).trans hz
    subst hz'
    intro a b A B
    let j' := (ProductHilbertPullback.comparison S N (z ≫ T.hom)).hom
    have : IsIso j' := inferInstanceAs (IsIso (ProductHilbertPullback.comparison S N (z ≫ T.hom)).hom)
    have : IsClosedImmersion j' := inferInstance
    let g : Over.mk (z ≫ T.hom) ⟶ T := Over.homMk z rfl
    have sq : IsPullback j' a b j :=
      IsPullback.of_horiz_isIso ⟨productHilbertComparison_naturality_aux N g⟩
    have hnat : A.map j' = B :=
      (HilbertClosedEmbeddingProofs.comap_map_of_isPullback sq I).symm
    obtain ⟨ψ, hψ⟩ := HilbertClosedEmbeddingProofs.subscheme_iso_map j' A B hnat.symm
    have hpz : ψ.hom ≫ B.subschemeι ≫ pullback.snd π ((z ≫ T.hom) ≫ S.hom) =
        A.subschemeι ≫ pullback.snd p (z ≫ T.hom) := by
      rw [← Category.assoc, hψ, Category.assoc]
      exact congrArg (A.subschemeι ≫ ·) (ProductHilbertPullback.comparison_snd S N (z ≫ T.hom))
    have hjz : ψ.hom ≫ B.subschemeι ≫ pullback.fst π ((z ≫ T.hom) ≫ S.hom) =
        (A.subschemeι ≫ pullback.fst p (z ≫ T.hom)) ≫ pullback.snd S.hom π := by
      rw [← Category.assoc, hψ, Category.assoc, ProductHilbertPullback.comparison_fst, Category.assoc]
    refine exists_congr fun k ↦ forall_congr' fun d ↦ forall_congr' fun _ ↦ ?_
    let E := HilbertClosedEmbeddingProofs.sectionsEquivOfIso _ _ _ _
      (pullback.snd S.hom π) ψ hpz hjz (twist S N d) (projectiveDegreeTwist N d) (Iso.refl _)
    exact and_congr ⟨fun h ↦ Module.Finite.equiv E, fun h ↦ Module.Finite.equiv E.symm⟩
      (by rw [E.finrank_eq])
  constructor
  · intro h K _ _ s g
    let g' : Over.mk s ⟶ ProductHilbertPullback.overGround S T := Over.homMk g.left (Over.w g)
    have hg : g' = g := Over.OverMorphism.ext rfl
    rw [← hg]
    exact (pointwise K g.left s (Over.w g)).mp (h K g.left)
  · intro h K _ _ z
    exact (pointwise K z _ rfl).mpr (h K _ (Over.homMk z rfl))

/-- Base change of the absolute projective Hilbert representative to a complex base. -/
theorem productHilbertRepresentative_aux (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) (N : ℕ) (P : Polynomial ℚ) :
    Nonempty (RelativeHilbertRepresentative
      (pullback.fst S.hom (degreeProjectiveSpace N).hom)
      (fun d ↦ (Scheme.Modules.pullback (pullback.snd S.hom (degreeProjectiveSpace N).hom)).obj
        (projectiveDegreeTwist N d)) P) := by
  obtain ⟨H, hproj, Z, hZ⟩ := absolute N P
  let π := degreeProjectiveSpace N
  let Z₀ : (Product π H).IdealSheafData := Z.val
  let B := Over.mk (pullback.fst S.hom H.hom)
  let q : ProductHilbertPullback.overGround S B ⟶ H :=
    Over.homMk (pullback.snd S.hom H.hom) pullback.condition.symm
  let U := (Z₀.comap (productMap π q)).comap (ProductHilbertPullback.comparison S N B.hom).hom
  let r (T : Over S.left) (g : T ⟶ B) := ProductHilbertPullback.overGroundMap g ≫ q
  let c (T : Over S.left) (g : T ⟶ B) :=
    pullback.map (ProductHilbertPullback.projection S N) T.hom
      (ProductHilbertPullback.projection S N) B.hom (𝟙 _) g.left (𝟙 _) (by simp) (by simp only [Category.comp_id, Over.w])
  have hmap {T : Over S.left} (g : T ⟶ B) :
      (U.comap (c T g)).map (ProductHilbertPullback.comparison S N T.hom).hom =
        Z₀.comap (productMap π (r T g)) := by
    have hn : (ProductHilbertPullback.comparison S N T.hom).hom ≫
        productMap π (ProductHilbertPullback.overGroundMap g) =
        c T g ≫ (ProductHilbertPullback.comparison S N B.hom).hom :=
      productHilbertComparison_naturality_aux N g
    have hc : U.comap (c T g) =
        (Z₀.comap (productMap π (r T g))).comap (ProductHilbertPullback.comparison S N T.hom).hom := by
      simp only [U, ← Scheme.IdealSheafData.comap_comp, r, productMap_comp, ← Category.assoc, hn]
    rw [hc]
    exact HilbertClosedEmbeddingProofs.map_comap_of_isClosedImmersion _ _ (by
      rw [Scheme.Hom.ker_eq_bot_of_isIso]
      exact bot_le)
  have flatU : IsRelativeHilbertFamily (ProductHilbertPullback.projection S N) B.hom (twist S N) P U := by
    apply (relative_iff_fixed S N P B U).mpr
    have h : U.map (ProductHilbertPullback.comparison S N B.hom).hom = Z₀.comap (productMap π q) :=
      HilbertClosedEmbeddingProofs.map_comap_of_isClosedImmersion _ _ (by
        rw [Scheme.Hom.ker_eq_bot_of_isIso]
        exact bot_le)
    exact (congrArg (IsFixedHilbertFamily π (ProductHilbertPullback.overGround S B) (projectiveDegreeTwist N) P) h).mpr
      (fixedHilbertFamily_comap q Z.property)
  have hr_inj (T : Over S.left) : Function.Injective (r T) := by
    intro g h hh
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Over.w g).trans (Over.w h).symm
    · exact congrArg (fun l : ProductHilbertPullback.overGround S T ⟶ H ↦ l.left) hh
  have hr_surj (T : Over S.left) : Function.Surjective (r T) := by
    intro g
    let l : T.left ⟶ B.left := pullback.lift T.hom g.left (Over.w g).symm
    refine ⟨Over.homMk l (pullback.lift_fst _ _ _), ?_⟩
    exact Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  refine ⟨{ space := B
            projective := HodgeLean.Foundations.Algebraic.GrassmannianProj_isProjective_pullback_fst
              H.hom S.hom hproj
            universal := U
            flatFamily := flatU
            represents := fun T ↦ ⟨?_, ?_⟩ }⟩
  · intro g h hh
    change U.comap (c T g) = U.comap (c T h) at hh
    let D : (fixedHilbertPresheaf π (projectiveDegreeTwist N) P).obj
        (Opposite.op (ProductHilbertPullback.overGround S T)) :=
      ⟨Z.val.comap (productMap π (r T g)), fixedHilbertFamily_comap (r T g) Z.property⟩
    have himage := congrArg (fun I ↦ I.map (ProductHilbertPullback.comparison S N T.hom).hom) hh.symm
    have heq : Z₀.comap (productMap π (r T h)) = D.val :=
      (hmap h).symm.trans (himage.trans (hmap g))
    obtain ⟨_, _, hu⟩ := hZ (ProductHilbertPullback.overGround S T) D
    exact hr_inj T ((hu _ rfl).trans (hu _ heq).symm)
  · intro I
    change IsRelativeHilbertFamily (ProductHilbertPullback.projection S N) T.hom (twist S N) P I ↔
      ∃ g, U.comap (c T g) = I
    constructor
    · intro hI
      let j := (ProductHilbertPullback.comparison S N T.hom).hom
      let D : (fixedHilbertPresheaf π (projectiveDegreeTwist N) P).obj
          (Opposite.op (ProductHilbertPullback.overGround S T)) := ⟨I.map j, (relative_iff_fixed S N P T I).mp hI⟩
      obtain ⟨q', hq', -⟩ := hZ (ProductHilbertPullback.overGround S T) D
      obtain ⟨g, rfl⟩ := hr_surj T q'
      refine ⟨g, ?_⟩
      have : IsIso j := inferInstanceAs (IsIso (ProductHilbertPullback.comparison S N T.hom).hom)
      have : IsClosedImmersion j := inferInstance
      have hq'' : Z₀.comap (productMap π (r T g)) = I.map j := hq'
      have h := congrArg (fun J ↦ J.comap j) ((hmap g).trans hq'')
      exact (HilbertClosedEmbeddingProofs.comap_map_of_isClosedImmersion j _).symm.trans
        (h.trans (HilbertClosedEmbeddingProofs.comap_map_of_isClosedImmersion j I))
    · rintro ⟨g, rfl⟩
      apply (relative_iff_fixed S N P T _).mpr
      exact (congrArg (IsFixedHilbertFamily π (ProductHilbertPullback.overGround S T) (projectiveDegreeTwist N) P)
        (hmap g)).mpr (fixedHilbertFamily_comap (r T g) Z.property)

#print axioms productHilbertRepresentative_aux

end HodgeLean.Foundations.Library.Hilbert.ProductHilbertRepresentativeProofs
