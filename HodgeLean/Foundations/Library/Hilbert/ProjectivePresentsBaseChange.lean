module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedDefs
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Ported.Hironaka.Algebra.Proj.BaseChange
import all HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningChartCover

/-! # Base change of homogeneous presentations of ideal sheaves on `ℙᴺ × S`

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source Stacks Project Tag 01MX, §27.16 (base change of Proj) and Hartshorne,
Algebraic Geometry (GTM 52, 1977), Ch. II, Prop. 5.9; citation not checked against the text.

* `ProjectivePresentsBaseChange.exists_presentingIso`: `Proj Γ(S, ⊤)[x₀, …, x_N] ≅ ℙᴺ × S` with
  the two projections `ProjectiveGradedPresents` asks for, for every affine `S`;
* `projectiveGradedPresents_comap`: if `I` presents `J` on `ℙᴺ × S` and `g : T ⟶ S` is a map of
  affine schemes over `ℂ`, then the extension of `I` along `g.left.appTop` presents the pullback
  of `J` to `ℙᴺ × T`.

The chart computation is main's `ProjectiveFlatteningChartCover.chartIdeal_comap_map` (private
there, reached through `import all`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectivePresentsBaseChange

/-- The presenting isomorphism of `ℙᴺ × S` with `Proj Γ(S, ⊤)[x₀, …, x_N]` (Proj base change).
Source: Stacks Project, Tag 01MX, §27.16 (base change of Proj); citation not checked against the
text. -/
theorem exists_presentingIso (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left] :
    letI : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
    ∃ e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
        Product (degreeProjectiveSpace n) S,
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
          ProjSpace.map ℂ Γ(S.left, ⊤) n ∧
        e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
          ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv := by
  let R := Γ(S.left, ⊤)
  let X := degreeProjectiveSpace n
  letI : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  have h : IsPullback (ProjSpace.map ℂ R n) (ProjSpace.π R n ≫ S.left.isoSpec.inv)
      X.hom S.hom := by
    refine ((Proj.isPullback_projMap (Fin (n + 1)) ℂ R).flip).of_iso'
      (Iso.refl _) (Iso.refl _) S.left.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    · rw [Iso.refl_hom, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    · rw [Iso.refl_hom, Category.comp_id]
      change S.left.isoSpec.hom ≫ Spec.map (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)) = S.hom
      rw [Spec.map_preimage, Iso.hom_inv_id_assoc]
  exact ⟨h.isoPullback, h.isoPullback_hom_fst, h.isoPullback_hom_snd⟩

/-- Coefficient extension of projective spaces is functorial for a tower `K → R → A`. -/
theorem projSpace_map_comp (K R A : Type) [CommRing K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] [Algebra R A]
    (h : algebraMap K A = (algebraMap R A).comp (algebraMap K R)) (n : ℕ) :
    ProjSpace.map K A n = ProjSpace.map R A n ≫ ProjSpace.map K R n := by
  rw [ProjSpace.map_eq, ProjSpace.map_eq, ProjSpace.map_eq, ← Proj.map_comp]
  congr 1
  refine GradedRingHom.ext fun x => ?_
  rw [GradedRingHom.comp_apply]
  change MvPolynomial.map (algebraMap K A) x =
    MvPolynomial.map (algebraMap R A) (MvPolynomial.map (algebraMap K R) x)
  rw [MvPolynomial.map_map, h]

/-- The extension of a homogeneous ideal along a coefficient map is homogeneous. -/
theorem isHomogeneous_map {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) (n : ℕ)
    {I : Ideal (MvPolynomial (Fin (n + 1)) R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (I.map (MvPolynomial.map φ)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) := by
  obtain ⟨T, rfl⟩ := (Ideal.IsHomogeneous.iff_exists _ I).1 hI
  rw [Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := x.prop
  exact ⟨d, (hd : MvPolynomial.IsHomogeneous _ d).map φ⟩

end ProjectivePresentsBaseChange

/-- Base change of a homogeneous presentation: if `I` presents `J` on `ℙᴺ × S` and `g : T ⟶ S` is a
map of affine schemes over `ℂ`, then `I` extended along `g.left.appTop` presents the pullback of `J`
to `ℙᴺ × T`. Source: Stacks Project, Tag 01MX, §27.16 (base change of Proj) and Tag 01M3, §27.8
(standard charts); Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, Prop. 5.9; citation not
checked against the text. -/
theorem projectiveGradedPresents_comap (n : ℕ) {S T : Over (Spec ↧ℂ)} [IsAffine S.left]
    [IsAffine T.left] (g : T ⟶ S) {I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤))}
    {J : (Product (degreeProjectiveSpace n) S).IdealSheafData}
    (hIJ : ProjectiveGradedPresents n I J) :
    ProjectiveGradedPresents n (I.map (MvPolynomial.map g.left.appTop.hom))
      (J.comap (productMap (degreeProjectiveSpace n) g)) := by
  let X := degreeProjectiveSpace n
  let R := Γ(S.left, ⊤)
  let A := Γ(T.left, ⊤)
  letI iR : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  letI iA : Algebra ℂ A := (Spec.preimage (T.left.isoSpec.inv ≫ T.hom)).hom.toAlgebra
  letI iRA : Algebra R A := g.left.appTop.hom.toAlgebra
  obtain ⟨hhom, e, hfst, hsnd, hmem⟩ := hIJ
  obtain ⟨Φ, hΦfst, hΦsnd⟩ := ProjectivePresentsBaseChange.exists_presentingIso n (S := T)
  have halg : algebraMap ℂ A = (algebraMap R A).comp (algebraMap ℂ R) := by
    change (Spec.preimage (T.left.isoSpec.inv ≫ T.hom)).hom =
      g.left.appTop.hom.comp (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom
    rw [← CommRingCat.hom_comp]
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_)
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
      Scheme.isoSpec_inv_naturality_assoc, Over.w g]
  have hΦg : Φ.hom ≫ productMap X g = ProjSpace.map R A n ≫ e.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, show productMap X g ≫ pullback.fst X.hom S.hom =
          pullback.fst X.hom T.hom by simp [productMap], hΦfst, Category.assoc, hfst]
      exact ProjectivePresentsBaseChange.projSpace_map_comp ℂ R A halg n
    · rw [Category.assoc, show productMap X g ≫ pullback.snd X.hom S.hom =
          pullback.snd X.hom T.hom ≫ g.left by simp [productMap],
        ← Category.assoc, hΦsnd, Category.assoc, Category.assoc, hsnd,
        ← Category.assoc (ProjSpace.map R A n),
        (ProjSpace.coefficientExtension_isPullback R A n).w, Category.assoc]
      congr 1
      exact (Scheme.isoSpec_inv_naturality g.left).symm
  refine ⟨ProjectivePresentsBaseChange.isHomogeneous_map g.left.appTop.hom n hhom, Φ, hΦfst,
    hΦsnd, ?_⟩
  intro i d f
  have hK : (J.comap (productMap X g)).comap Φ.hom =
      (J.comap e.hom).comap (ProjSpace.map R A n) := by
    rw [← Scheme.IdealSheafData.comap_comp, hΦg, Scheme.IdealSheafData.comap_comp]
  let tA := Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i) Nat.one_pos
  let DA : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).affineOpens :=
    ⟨ProjSpace.standardOpen A n i,
      Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one A n i) Nat.one_pos⟩
  let K := (J.comap e.hom).comap (ProjSpace.map R A n)
  have hf : f.val ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A (d • 1) := by
    simpa only [smul_eq_mul, mul_one] using f.property
  let s := HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
    (ProjSpace.X_mem_one A n i) d f.val hf
  have hideal : (K.ideal DA).map tA.inv.hom =
      ProjectiveFlatteningChartCover.chartIdeal n i
        (I.map (MvPolynomial.map (algebraMap R A))) :=
    ProjectiveFlatteningChartCover.chartIdeal_comap_map n i R A I hhom (J.comap e.hom) (hmem i)
  have hs : s ∈ (K.ideal DA).map tA.inv.hom ↔
      ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I.map (MvPolynomial.map g.left.appTop.hom) := by
    rw [hideal]
    exact ProjectiveFlatteningChartCover.awayMk_mem_chartIdeal_iff n i _ d f.val hf
  have hinv : tA.inv.hom (tA.hom.hom s) = s := tA.hom_inv_id_apply s
  change tA.hom.hom s ∈ (((J.comap (productMap X g)).comap Φ.hom).ideal DA) ↔ _
  rw [hK]
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ hs
  · have h1 := Ideal.mem_map_of_mem tA.inv.hom h
    rwa [hinv] at h1
  · have h2 := Ideal.mem_map_of_mem tA.hom.hom h
    rwa [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
      Ideal.map_id] at h2

#print axioms ProjectivePresentsBaseChange.exists_presentingIso
#print axioms ProjectivePresentsBaseChange.projSpace_map_comp
#print axioms ProjectivePresentsBaseChange.isHomogeneous_map
#print axioms projectiveGradedPresents_comap

end HodgeLean.Foundations.Library.Hilbert
