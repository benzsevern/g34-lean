module

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertRepresentationDefs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocus
import HodgeLean.Foundations.Library.Hilbert.FiniteStageMorphismDescent
import HodgeLean.Foundations.Library.Hilbert.FiniteStageIdealEquality
import HodgeLean.Foundations.Library.Hilbert.ProjectiveCoefficientExtension
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGraded
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Curves.Picard.Families.PullbackHelpers
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

/-! # Noetherian descent for fixed Hilbert families of projective space -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace FixedHilbertNoetherianDescentProofs

private theorem isFixedHilbertFamily_polynomialStratum (n : ℕ) (P : Polynomial ℚ)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left] [IsAffine T.left]
    (f : T ⟶ S) (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (hfp : LocallyOfFinitePresentation
      (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (hT : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
      (I.comap (productMap (degreeProjectiveSpace n) f))) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f' : T ⟶ S') (h : S' ⟶ S), f' ≫ h = f ∧
        IsFixedHilbertFamily (degreeProjectiveSpace n) S' (projectiveDegreeTwist n) P
          (I.comap (productMap (degreeProjectiveSpace n) h)) := by
  obtain ⟨U, hU, _, hPoly⟩ := projectiveFlattening_flatPolynomialLocus n P S I hflat
  have hr : Set.range f.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact (hPoly T f).mp hT
  let l := IsOpenImmersion.lift U.ι f.left hr
  have hl : l ≫ U.ι = f.left := IsOpenImmersion.lift_fac U.ι f.left hr
  let S' := Over.mk (U.ι ≫ S.hom)
  let i : S' ⟶ S := Over.homMk U.ι rfl
  let f' : T ⟶ S' := Over.homMk l (by
    change l ≫ (U.ι ≫ S.hom) = T.hom
    rw [← Category.assoc, hl, f.w])
  let X := degreeProjectiveSpace n
  let I' := I.comap (productMap X i)
  have sq := HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square X i I
  have hflat' := MorphismProperty.of_isPullback (P := @Flat) sq hflat
  have hfp' := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq hfp
  have hPoly' : HasGeometricHilbertPolynomial X S' (projectiveDegreeTwist n) P I' :=
    (hPoly S' i).mpr (Scheme.Opens.range_ι U).le
  letI : IsProjective X.hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  let q := pullback.snd X.hom S'.hom
  letI : IsProjective q := HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  letI : IsProper q := IsProjective.isProper
  letI : IsLocallyNoetherian S'.left := isLocallyNoetherian_of_isOpenImmersion U.ι
  exact ⟨S', hU, inferInstance, f', i, Over.OverMorphism.ext hl,
    hflat', hfp', inferInstanceAs (QuasiCompact (I'.subschemeι ≫ q)),
    inferInstanceAs (QuasiSeparated (I'.subschemeι ≫ q)), hPoly'⟩

theorem projectiveHilbert_exists_polynomialStratum_aux (N : ℕ) (P : Polynomial ℚ)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left] [IsAffine T.left]
    (f : T ⟶ S) (I : (Product (degreeProjectiveSpace N) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace N).hom S.hom))
    (hfp : LocallyOfFinitePresentation
      (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace N).hom S.hom))
    (hT : HasGeometricHilbertPolynomial (degreeProjectiveSpace N) T (projectiveDegreeTwist N) P
      (I.comap (productMap (degreeProjectiveSpace N) f))) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f' : T ⟶ S') (h : S' ⟶ S), f' ≫ h = f ∧
        IsFixedHilbertFamily (degreeProjectiveSpace N) S' (projectiveDegreeTwist N) P
          (I.comap (productMap (degreeProjectiveSpace N) h)) :=
  isFixedHilbertFamily_polynomialStratum N P f I hflat hfp hT

theorem projectiveHilbert_hom_eq_descends_aux (N : ℕ) (P : Polynomial ℚ)
    (H : Over (Spec ↧ℂ)) [LocallyOfFiniteType H.hom]
    (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
      (Opposite.op H))
    {T : Over (Spec ↧ℂ)} [IsAffine T.left] (g₁ g₂ : T ⟶ H)
    (h : Z.val.comap (productMap (degreeProjectiveSpace N) g₁) =
      Z.val.comap (productMap (degreeProjectiveSpace N) g₂)) :
    ∃ (S : Over (Spec ↧ℂ)) (_ : IsAffine S.left) (_ : IsLocallyNoetherian S.left)
      (f : T ⟶ S) (g₁' g₂' : S ⟶ H), f ≫ g₁' = g₁ ∧ f ≫ g₂' = g₂ ∧
        Z.val.comap (productMap (degreeProjectiveSpace N) g₁') =
          Z.val.comap (productMap (degreeProjectiveSpace N) g₂') := by
  classical
  let X := degreeProjectiveSpace N
  have hcomp : ∀ {U V : Over (Spec ↧ℂ)} (u : U ⟶ V) (v : V ⟶ H),
      Z.val.comap (productMap X (u ≫ v)) = (Z.val.comap (productMap X v)).comap (productMap X u) :=
    fun u v => by
      rw [HodgeLean.Foundations.Curves.Picard.Families.productMap_comp,
        Scheme.IdealSheafData.comap_comp]
  -- (a) Both maps factor through one affine stage of finite type over `ℂ`.
  obtain ⟨A₀, φ, hφ, p, a₁, a₂, hp, hpa₁, hpa₂, ha₁, ha₂⟩ :=
    FiniteStageMorphismDescent.exists_finiteType_stage_comp_eq₂ (R := ℂ) H.hom T.hom g₁.left
      g₂.left (Over.w g₁) (Over.w g₂)
  have hA₀ : IsNoetherianRing A₀ := by
    letI := φ.hom.toAlgebra
    have : Algebra.FiniteType ℂ A₀ := hφ
    exact Algebra.FiniteType.isNoetherianRing ℂ A₀
  let S₀ : Over (Spec ↧ℂ) := Over.mk (Spec.map φ)
  have : IsAffine S₀.left := inferInstanceAs (IsAffine (Spec A₀))
  let p' : T ⟶ S₀ := Over.homMk p hp
  let b₁ : S₀ ⟶ H := Over.homMk a₁ ha₁
  let b₂ : S₀ ⟶ H := Over.homMk a₂ ha₂
  have hg₁ : p' ≫ b₁ = g₁ := Over.OverMorphism.ext hpa₁
  have hg₂ : p' ≫ b₂ = g₂ := Over.OverMorphism.ext hpa₂
  have : IsLocallyNoetherian S₀.left := inferInstanceAs (IsLocallyNoetherian (Spec A₀))
  have hR₀ : IsNoetherianRing Γ(S₀.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  -- Presentations of the two pulled-back families over the Noetherian stage.
  obtain ⟨I₁, hI₁⟩ := projectiveFlattening_existsGradedPresentation N (Z.val.comap (productMap X b₁))
  obtain ⟨I₂, hI₂⟩ := projectiveFlattening_existsGradedPresentation N (Z.val.comap (productMap X b₂))
  have hfg₁ : I₁.FG := IsNoetherian.noetherian I₁
  have hfg₂ : I₂.FG := IsNoetherian.noetherian I₂
  -- `T` as the coefficient extension of `S₀` along `Γ(S₀, ⊤) → Γ(T, ⊤)`.
  letI : Algebra Γ(S₀.left, ⊤) Γ(T.left, ⊤) := p.appTop.hom.toAlgebra
  have hTp : T.left.isoSpec.hom ≫ Spec.map p.appTop ≫ S₀.left.isoSpec.inv = p := by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc]
    exact (congrArg (p ≫ ·) (Iso.hom_inv_id (Spec A₀).isoSpec)).trans (Category.comp_id p)
  let fA : Spec (CommRingCat.of Γ(T.left, ⊤)) ⟶ S₀.left :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(S₀.left, ⊤) Γ(T.left, ⊤))) ≫ S₀.left.isoSpec.inv
  let TA : Over (Spec ↧ℂ) := Over.mk (fA ≫ S₀.hom)
  let gA : TA ⟶ S₀ := Over.homMk fA rfl
  have hfA : T.left.isoSpec.hom ≫ fA = p := hTp
  let u : T ⟶ TA := Over.homMk T.left.isoSpec.hom (by
    change T.left.isoSpec.hom ≫ fA ≫ S₀.hom = T.hom
    rw [← Category.assoc, hfA, ← hp]
    rfl)
  let uinv : TA ⟶ T := Over.homMk T.left.isoSpec.inv (by
    change T.left.isoSpec.inv ≫ T.hom = fA ≫ S₀.hom
    rw [← hp, ← hfA]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl)
  have hu : uinv ≫ u = 𝟙 TA := Over.OverMorphism.ext T.left.isoSpec.inv_hom_id
  have huA : u ≫ gA = p' := Over.OverMorphism.ext hfA
  have hkey : ∀ b : S₀ ⟶ H, uinv ≫ p' ≫ b = gA ≫ b := fun b => by
    rw [← huA, Category.assoc, ← Category.assoc uinv, hu, Category.id_comp]
  have hTA : (Z.val.comap (productMap X b₁)).comap (productMap X gA) =
      (Z.val.comap (productMap X b₂)).comap (productMap X gA) := by
    rw [← hcomp gA b₁, ← hcomp gA b₂, ← hkey b₁, ← hkey b₂, hg₁, hg₂, hcomp uinv g₁,
      hcomp uinv g₂, h]
  -- (b) The equality gives finitely many inclusions over `Γ(T, ⊤)`.
  obtain ⟨m, hm⟩ := (ProjectiveCoefficientExtension.coefficientExtension_eq_iff_exists_pow_mul_mem
    N hI₁ hI₂ hfg₁ hfg₂ Γ(T.left, ⊤)).1 hTA
  let 𝔟 : Fin (N + 1) ⊕ Fin (N + 1) → Ideal (MvPolynomial (Fin (N + 1)) Γ(S₀.left, ⊤)) :=
    Sum.elim (fun i => Ideal.span {MvPolynomial.X i ^ m} * I₁)
      (fun i => Ideal.span {MvPolynomial.X i ^ m} * I₂)
  let 𝔟' : Fin (N + 1) ⊕ Fin (N + 1) → Ideal (MvPolynomial (Fin (N + 1)) Γ(S₀.left, ⊤)) :=
    Sum.elim (fun _ => I₂) (fun _ => I₁)
  have hfg𝔟 : ∀ j, (𝔟 j).FG := by
    rintro (i | i)
    · exact (Submodule.fg_span_singleton _).mul hfg₁
    · exact (Submodule.fg_span_singleton _).mul hfg₂
  have hfg𝔟' : ∀ j, (𝔟' j).FG := by
    rintro (i | i)
    · exact hfg₂
    · exact hfg₁
  have hmulle : ∀ {C : Type} [CommRing C] [Algebra Γ(S₀.left, ⊤) C] (i : Fin (N + 1))
      (K K' : Ideal (MvPolynomial (Fin (N + 1)) Γ(S₀.left, ⊤))),
      (∀ q ∈ K.map (MvPolynomial.map (algebraMap Γ(S₀.left, ⊤) C)),
        MvPolynomial.X i ^ m * q ∈ K'.map (MvPolynomial.map (algebraMap Γ(S₀.left, ⊤) C))) ↔
      (Ideal.span {MvPolynomial.X i ^ m} * K).map
          (MvPolynomial.map (algebraMap Γ(S₀.left, ⊤) C)) ≤
        K'.map (MvPolynomial.map (algebraMap Γ(S₀.left, ⊤) C)) := by
    intro C _ _ i K K'
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow, MvPolynomial.map_X,
      Ideal.mul_le]
    constructor
    · intro hK x hx y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (hK y hy)
    · intro hK q hq
      exact hK _ (Ideal.mem_span_singleton_self _) q hq
  have hle : ∀ j, (𝔟 j).map (MvPolynomial.map (algebraMap Γ(S₀.left, ⊤) Γ(T.left, ⊤))) ≤
      (𝔟' j).map (MvPolynomial.map (algebraMap Γ(S₀.left, ⊤) Γ(T.left, ⊤))) := by
    rintro (i | i)
    · exact (hmulle i I₁ I₂).1 (hm i).1
    · exact (hmulle i I₂ I₁).1 (hm i).2
  -- They hold over a finitely generated stage `B ⊆ Γ(T, ⊤)`.
  obtain ⟨B, hBfg, hB⟩ := map_le_descends_to_fg_subalgebra 𝔟 𝔟' hfg𝔟 hfg𝔟' hle
  have hBeq := (ProjectiveCoefficientExtension.coefficientExtension_eq_iff_exists_pow_mul_mem
    N hI₁ hI₂ hfg₁ hfg₂ B).2
    ⟨m, fun i => ⟨(hmulle i I₁ I₂).2 (hB (Sum.inl i)), (hmulle i I₂ I₁).2 (hB (Sum.inr i))⟩⟩
  have hBnoeth : IsNoetherianRing B := by
    have : Algebra.FiniteType Γ(S₀.left, ⊤) B := (Subalgebra.fg_iff_finiteType B).mp hBfg
    exact Algebra.FiniteType.isNoetherianRing Γ(S₀.left, ⊤) B
  let fB : Spec (CommRingCat.of B) ⟶ S₀.left :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(S₀.left, ⊤) B)) ≫ S₀.left.isoSpec.inv
  let SB : Over (Spec ↧ℂ) := Over.mk (fB ≫ S₀.hom)
  let gB : SB ⟶ S₀ := Over.homMk fB rfl
  have hring : CommRingCat.ofHom (algebraMap Γ(S₀.left, ⊤) B) ≫
      CommRingCat.ofHom (algebraMap B Γ(T.left, ⊤)) = p.appTop := by
    ext x
    rfl
  have hfB : T.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B Γ(T.left, ⊤))) ≫ fB =
      p := by
    change _ ≫ Spec.map _ ≫ Spec.map _ ≫ S₀.left.isoSpec.inv = p
    rw [← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp, hring, hTp]
  let f : T ⟶ SB :=
    Over.homMk (T.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B Γ(T.left, ⊤))))
      (by
        change _ ≫ fB ≫ S₀.hom = T.hom
        rw [← hp, ← hfB]
        simp only [Category.assoc]
        rfl)
  have hfgB : f ≫ gB = p' := Over.OverMorphism.ext (by
    change (_ ≫ _) ≫ fB = p
    rw [Category.assoc]
    exact hfB)
  refine ⟨SB, inferInstanceAs (IsAffine (Spec (CommRingCat.of B))),
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of B))), f, gB ≫ b₁, gB ≫ b₂, ?_, ?_,
    ?_⟩
  · rw [← Category.assoc, hfgB, hg₁]
  · rw [← Category.assoc, hfgB, hg₂]
  · rw [hcomp gB b₁, hcomp gB b₂]
    exact hBeq

end FixedHilbertNoetherianDescentProofs

end HodgeLean.Foundations.Library.Hilbert
