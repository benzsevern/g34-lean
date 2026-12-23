module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers
public import HodgeLean.Foundations.Library.Curves.Picard.Families.FlatQuotientCharts
public import HodgeLean.Foundations.Library.Hilbert.FiniteStageFlatness
import HodgeLean.Foundations.Program.SchoenTowerL1bAffineIdeal
import HodgeLean.Foundations.Program.SchoenTowerI2aAffineSpectrumCoefficients
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatRefinementProofs

/-- The quotient algebra on the inverse image of an affine chart is the
scalar extension of the original chart quotient. The equivalence sends the
class of each chart section to the class of its actual pullback.
Source: Stacks Project (2026), Lemmas 26.17.2, 26.17.3 and 29.2.1, checked against source. -/
theorem affineChartQuotient_baseChange_aux
    {X Y S T : Scheme} [IsAffine S] [IsAffine T]
    {f : Y ⟶ X} {p : X ⟶ S} {q : Y ⟶ T} {g : T ⟶ S}
    (sq : IsPullback f q p g) (I : X.IdealSheafData) (U : X.affineOpens)
    (hV : IsAffineOpen (f ⁻¹ᵁ U.1)) :
    let V : Y.affineOpens := ⟨f ⁻¹ᵁ U.1, hV⟩
    letI : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
    letI : Algebra Γ(S, ⊤) Γ(X, U.1) := (p.appLE ⊤ U.1
      (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom.toAlgebra
    letI : Algebra Γ(T, ⊤) Γ(Y, V.1) := (q.appLE ⊤ V.1
      (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom.toAlgebra
    ∃ e : (Γ(T, ⊤) ⊗[Γ(S, ⊤)] (Γ(X, U.1) ⧸ I.ideal U))
        ≃ₐ[Γ(T, ⊤)] (Γ(Y, V.1) ⧸ (I.comap f).ideal V),
      ∀ a : Γ(X, U.1), e (1 ⊗ₜ[Γ(S, ⊤)] Ideal.Quotient.mk (I.ideal U) a) =
        Ideal.Quotient.mk ((I.comap f).ideal V) (f.app U.1 a) := by
  intro V
  let R := Γ(S, ⊤)
  let A := Γ(T, ⊤)
  let B := Γ(X, U.1)
  let C := Γ(Y, V.1)
  let pU := p.appLE ⊤ U.1 (by rw [Scheme.Hom.preimage_top]; exact le_top)
  let qV := q.appLE ⊤ V.1 (by rw [Scheme.Hom.preimage_top]; exact le_top)
  let fU := f.app U.1
  letI : Algebra R A := g.appTop.hom.toAlgebra
  letI : Algebra R B := pU.hom.toAlgebra
  letI : Algebra A C := qV.hom.toAlgebra
  have htop (k : T ⟶ S) : (⊤ : T.Opens) ≤ k ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top]
  have hVeq : V.1 = f ⁻¹ᵁ U.1 ⊓ q ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top, inf_top_eq]
  have hg : g.appLE ⊤ ⊤ (htop g) = g.appTop := g.appLE_eq_app (U := ⊤)
  have hpo : IsPushout pU g.appTop fU qV := by
    have h := (isIso_pushoutSection_iff sq (htop g) (show U.1 ≤ p ⁻¹ᵁ ⊤ by
      rw [Scheme.Hom.preimage_top]; exact le_top) hVeq).mp
        (isIso_pushoutSection_of_isAffineOpen sq _ _ hVeq
          (isAffineOpen_top S) (isAffineOpen_top T) U.2)
    rw [hg] at h
    have hf : f.appLE U.1 V.1 (by exact le_rfl) = fU := f.appLE_eq_app
    rw [hf] at h
    exact h
  letI : Algebra B C := fU.hom.toAlgebra
  letI : Algebra R C := (g.appTop ≫ qV).hom.toAlgebra
  letI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun x =>
    ConcreteCategory.congr_hom hpo.w.symm x
  letI : Algebra.IsPushout R A B C := CommRingCat.isPushout_iff_isPushout.mp hpo.flip
  let e := Algebra.IsPushout.equiv R A B C
  have he (a : B) : e (1 ⊗ₜ[R] a) = fU a := by
    change (Algebra.IsPushout.equiv R A B C) (1 ⊗ₜ[R] a) = algebraMap B C a
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  let ι : B →+* (A ⊗[R] B) := Algebra.TensorProduct.includeRight.toRingHom
  let J : Ideal (A ⊗[R] B) := (I.ideal U).map ι
  have hι : e.toRingHom.comp ι = fU.hom := RingHom.ext he
  have hJ : (I.comap f).ideal V = J.map e.toRingHom := by
    rw [HodgeLean.Foundations.Program.s2v_l1b_comap_ideal_affine_charts f I U V le_rfl,
      f.appLE_eq_app]
    change (I.ideal U).map fU.hom = ((I.ideal U).map ι).map e.toRingHom
    rw [Ideal.map_map, hι]
  let e₁ := Algebra.TensorProduct.tensorQuotientEquiv (R := R) A B A (I.ideal U)
  let e₂ := Ideal.quotientEquivAlg J ((I.comap f).ideal V) e hJ
  refine ⟨e₁.trans e₂, fun a => ?_⟩
  change e₂ (e₁ (1 ⊗ₜ[R] Ideal.Quotient.mk (I.ideal U) a)) =
    Ideal.Quotient.mk ((I.comap f).ideal V) (fU a)
  have ht := Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul (R := R)
    A B A (I.ideal U) (1 : A) a
  have hq := Ideal.quotientEquivAlg_mk (I := J) ((I.comap f).ideal V) e hJ (1 ⊗ₜ[R] a)
  exact (congrArg e₂ ht).trans (hq.trans (congrArg (Ideal.Quotient.mk _) (he a)))

#print axioms affineChartQuotient_baseChange_aux

/-- A finite family of finitely presented chart algebras that become flat
over the test algebra is flat over a single finitely generated coefficient
subalgebra of that test algebra.
Source: Stacks Project (2026), Lemma 10.168.1(3) (02JO) and Lemma 32.8.7 (04AI), checked against source. -/
theorem exists_fg_subalgebra_flat_tensorProduct_family_aux
    {ι R A : Type*} [Finite ι] [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (hfp : ∀ i, Algebra.FinitePresentation R (B i))
    (hflat : ∀ i, Module.Flat A (A ⊗[R] B i)) :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧ ∀ i, Module.Flat A₀ (A₀ ⊗[R] B i) := by
  classical
  letI := Fintype.ofFinite ι
  have stages (i : ι) : ∃ C : Subalgebra R A, C.FG ∧ Module.Flat C (C ⊗[R] B i) := by
    letI := hfp i
    letI := hflat i
    exact exists_fg_subalgebra_flat_tensorProduct (R := R) (A := A) (B := B i)
  choose C hfg hC using stages
  let D := Finset.univ.sup C
  have fg_sup (s : Finset ι) : (s.sup C).FG := by
    induction s using Finset.induction_on with
    | empty => exact Subalgebra.fg_bot
    | insert i s hi ih =>
        rw [Finset.sup_insert]
        exact (hfg i).sup ih
  refine ⟨D, fg_sup _, fun i => ?_⟩
  have hle : C i ≤ D := Finset.le_sup (f := C) (Finset.mem_univ i)
  let j := Subalgebra.inclusion hle
  letI : Algebra (C i) D := j.toRingHom.toAlgebra
  letI : IsScalarTower R (C i) D :=
    IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  letI := hC i
  letI := Module.Flat.baseChange (C i) D (C i ⊗[R] B i)
  exact Module.Flat.of_linearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (C i) D D (B i)).symm

#print axioms exists_fg_subalgebra_flat_tensorProduct_family_aux

set_option maxHeartbeats 400000 in
/-- A finitely presented closed family in a quasi-compact ambient product
with flat pullback to an affine test base has an affine Noetherian flat
refinement of finite type over the original base.
Source: Stacks Project (2026), Lemma 32.8.7 (04AI), checked against source. -/
theorem embeddedFlat_exists_finiteType_refinement_aux
    (X : Over (Spec ↧ℂ)) (hqc : QuasiCompact X.hom)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    [IsAffine T.left] (g : T ⟶ S) (I : (Product X S).IdealSheafData)
    (hfp : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom S.hom))
    (hflat : Flat ((I.comap (productMap X g)).subschemeι ≫ pullback.snd X.hom T.hom)) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f : T ⟶ S') (h : S' ⟶ S),
      f ≫ h = g ∧ LocallyOfFiniteType h.left ∧
        Flat ((I.comap (productMap X h)).subschemeι ≫ pullback.snd X.hom S'.hom) := by
  classical
  let P := Product X S
  let p : P ⟶ S.left := pullback.snd X.hom S.hom
  letI := hqc
  letI : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (IsPullback.of_hasPullback X.hom S.hom) hqc
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  let cover := P.affineCover.finiteSubcover
  let U (i : cover.I₀) : P.affineOpens :=
    ⟨(cover.f i).opensRange, isAffineOpen_opensRange (cover.f i)⟩
  let R := Γ(S.left, ⊤)
  let A := Γ(T.left, ⊤)
  letI : Algebra R A := g.left.appTop.hom.toAlgebra
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S.left⟩
  have htop {Y Z : Scheme} (k : Y ⟶ Z) (W : Y.Opens) : W ≤ k ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top]
    exact le_top
  let ρ (i : cover.I₀) := p.appLE ⊤ (U i).1 (htop p (U i).1)
  letI (i : cover.I₀) : Algebra R Γ(P, (U i).1) := (ρ i).hom.toAlgebra
  let B (i : cover.I₀) := Γ(P, (U i).1) ⧸ I.ideal (U i)
  letI := hfp
  have hBfp (i : cover.I₀) : Algebra.FinitePresentation R (B i) := by
    let j := I.subschemeι
    let V := j ⁻¹ᵁ (U i).1
    let C := Γ(I.subscheme, V)
    letI : Algebra R C := (ρ i ≫ j.app (U i).1).hom.toAlgebra
    have hc : (ρ i ≫ j.app (U i).1).hom.FinitePresentation := by
      dsimp only [ρ]
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      exact (j ≫ p).finitePresentation_appLE (isAffineOpen_top S.left)
        ((U i).2.preimage j) _
    letI : Algebra.FinitePresentation R C := RingHom.finitePresentation_algebraMap.mp hc
    let e := (I.subschemeObjIso (U i)).symm.commRingCatIsoToRingEquiv
    let eAlg : B i ≃ₐ[R] C := AlgEquiv.ofRingEquiv (f := e) fun r =>
      (ConcreteCategory.congr_hom (I.subschemeι_app (U i)) ((ρ i) r)).symm
    exact Algebra.FinitePresentation.equiv eAlg.symm
  let pullChart {H : Over (Spec ↧ℂ)} [IsAffine H.left] (k : H ⟶ S) (i : cover.I₀) :
      (Product X H).affineOpens := by
    letI : IsAffineHom (productMap X k) := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (HodgeLean.Foundations.Curves.Picard.Families.productMap_isPullback X k).flip
      (inferInstanceAs (IsAffineHom k.left))
    exact ⟨productMap X k ⁻¹ᵁ (U i).1, (U i).2.preimage (productMap X k)⟩
  have compare {H : Over (Spec ↧ℂ)} [IsAffine H.left] (k : H ⟶ S)
      (i : cover.I₀) :
      let m := productMap X k
      let q := pullback.snd X.hom H.hom
      let V : (Product X H).affineOpens := pullChart k i
      letI : Algebra R Γ(H.left, ⊤) := k.left.appTop.hom.toAlgebra
      letI := (q.appLE ⊤ V.1 (htop q V.1)).hom.toAlgebra
      Module.Flat Γ(H.left, ⊤) (Γ(H.left, ⊤) ⊗[R] B i) ↔
        Module.Flat Γ(H.left, ⊤) (Γ(Product X H, V.1) ⧸ (I.comap m).ideal V) := by
    intro m q V
    letI : Algebra R Γ(H.left, ⊤) := k.left.appTop.hom.toAlgebra
    letI : Algebra Γ(H.left, ⊤) Γ(Product X H, V.1) :=
      (q.appLE ⊤ V.1 (htop q V.1)).hom.toAlgebra
    obtain ⟨e, _⟩ := affineChartQuotient_baseChange_aux
      (HodgeLean.Foundations.Curves.Picard.Families.productMap_isPullback X k)
      I (U i) V.2
    exact ⟨fun hf => letI := hf; Module.Flat.of_linearEquiv e.symm.toLinearEquiv,
      fun hf => letI := hf; Module.Flat.of_linearEquiv e.toLinearEquiv⟩
  letI := hflat
  have hBflat (i : cover.I₀) : Module.Flat A (A ⊗[R] B i) :=
    (compare g i).mpr
      (HodgeLean.Foundations.Curves.Picard.Families.flat_quotient_on_chart
        (pullback.snd X.hom T.hom) (I.comap (productMap X g))
        ⟨⊤, isAffineOpen_top T.left⟩ (pullChart g i) (htop _ _))
  obtain ⟨D, hfg, hD⟩ := exists_fg_subalgebra_flat_tensorProduct_family_aux B hBfp hBflat
  letI : Algebra.FiniteType R D := D.fg_iff_finiteType.mp hfg
  letI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing R D
  let r := CommRingCat.ofHom (algebraMap R D)
  let d := CommRingCat.ofHom D.val.toRingHom
  let h' := Spec.map r ≫ S.left.isoSpec.inv
  let S' : Over (Spec ↧ℂ) := Over.mk (h' ≫ S.hom)
  letI : IsAffine S'.left := inferInstanceAs (IsAffine (Spec ↧D))
  letI : IsLocallyNoetherian S'.left := inferInstanceAs (IsLocallyNoetherian (Spec ↧D))
  let h : S' ⟶ S := Over.homMk h' rfl
  have hrd : r ≫ d = g.left.appTop := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  let f' := T.left.isoSpec.hom ≫ Spec.map d
  have hfactor : f' ≫ h' = g.left := by
    dsimp only [f', h']
    rw [Category.assoc, ← Category.assoc (Spec.map d), ← Spec.map_comp, hrd,
      Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  let f : T ⟶ S' := Over.homMk f' (by
    change f' ≫ h' ≫ S.hom = T.hom
    rw [← Category.assoc, hfactor]
    exact Over.w g)
  have htype : LocallyOfFiniteType (Spec.map r) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI := htype
  refine ⟨S', inferInstance, inferInstance, f, h,
    Over.OverMorphism.ext hfactor, inferInstanceAs (LocallyOfFiniteType h'), ?_⟩
  let E := Γ(S'.left, ⊤)
  letI : Algebra R E := h.left.appTop.hom.toAlgebra
  let α := Scheme.ΓSpecIso (CommRingCat.of D)
  have hs : S.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso (CommRingCat.of R)).inv :=
    HodgeLean.Foundations.Program.s2v_i2a_affine_isoSpec_inv_coefficients S.left
  have hα : h.left.appTop ≫ α.hom = r := by
    change (Spec.map r ≫ S.left.isoSpec.inv).appTop ≫ α.hom = r
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
      hs, Iso.inv_hom_id_assoc]
  let e : E ≃ₐ[R] D := AlgEquiv.ofRingEquiv (f := α.commRingCatIsoToRingEquiv)
    fun a => ConcreteCategory.congr_hom hα a
  let m := productMap X h
  let q := pullback.snd X.hom S'.hom
  let J := I.comap m
  apply HodgeLean.Foundations.Curves.Picard.Families.flat_projection_of_quotient_charts q J
  intro x
  obtain ⟨i, y, hy⟩ := cover.exists_eq (m (J.subschemeι x))
  let V : (Product X S').affineOpens := pullChart h i
  refine ⟨⟨⊤, isAffineOpen_top S'.left⟩, V, ⟨y, hy⟩, htop q V.1, ?_⟩
  apply (compare h i).mp
  let eTensor : (E ⊗[R] B i) ≃ₐ[R] (D ⊗[R] B i) :=
    Algebra.TensorProduct.congr e (AlgEquiv.refl : B i ≃ₐ[R] B i)
  have hcomm :
      eTensor.toRingHom.comp (algebraMap E (E ⊗[R] B i)) =
        (algebraMap D (D ⊗[R] B i)).comp e.toRingHom := by
    ext a
    change eTensor (a ⊗ₜ[R] (1 : B i)) = e a ⊗ₜ[R] (1 : B i)
    simp only [eTensor, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq]
  apply RingHom.flat_algebraMap_iff.mp
  apply (RingHom.Flat.comp_iff_of_bijective_left (g := eTensor.toRingHom) eTensor.bijective).mp
  change (eTensor.toRingHom.comp (algebraMap E (E ⊗[R] B i))).Flat
  rw [hcomm]
  exact (RingHom.Flat.comp_iff_of_bijective_right e.bijective).mpr
    (RingHom.flat_algebraMap_iff.mpr (hD i))

#print axioms embeddedFlat_exists_finiteType_refinement_aux

end ProjectiveFlatRefinementProofs

end HodgeLean.Foundations.Library.Hilbert
