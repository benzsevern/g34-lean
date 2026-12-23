module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.LocalProperties.Basic

/-! # Local reduction and the determinant step in Deligne's trace argument -/

open AlgebraicGeometry CategoryTheory CerednikDrinfeld.QM GoodReductionJacobian NeronModelInfra
open scoped TensorProduct CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftDeligneTorsion

/-- If translation scales a unit by a scalar, invariance of the norm forces the
scalar raised to the rank to be one. -/
private theorem pow_finrank_eq_one_of_algEquiv_apply_eq_mul
    {D E : Type*} [CommRing D] [CommRing E] [Algebra D E] [Module.Free D E]
    (translate : E ≃ₐ[D] E) (d : D) (e : E) (he : IsUnit e)
    (htranslate : translate e = algebraMap D E d * e) :
    d ^ Module.finrank D E = 1 := by
  have hnorm := Algebra.norm_eq_of_algEquiv translate e
  rw [htranslate, map_mul, Algebra.norm_algebraMap] at hnorm
  exact (he.map (Algebra.norm D)).mul_left_injective
    (hnorm.trans (one_mul _).symm)

private noncomputable def tensorConvHom (R C : Type*) [CommRing R] [CommRing C]
    [HopfAlgebra R C] [Coalgebra.IsCocomm R C] :
    WithConv (C →ₗ[R] R) ⊗[R] C →ₐ[R] WithConv (C →ₗ[R] C) := by
  let E := WithConv (C →ₗ[R] C)
  haveI : IsScalarTower R C E := ⟨fun r c x ↦ by
    apply WithConv.ext
    ext z
    exact smul_assoc r c (x z)⟩
  exact Algebra.TensorProduct.lift (Algebra.ofId R C).convPostcomp
    ((Algebra.ofId C E).restrictScalars R) (fun _ _ ↦ Commute.all _ _)

private theorem tensorConvHom_tmul (R C : Type*) [CommRing R] [CommRing C]
    [HopfAlgebra R C] [Coalgebra.IsCocomm R C]
    (d : WithConv (C →ₗ[R] R)) (c z : C) :
    tensorConvHom R C (d ⊗ₜ[R] c) z = d z • c := by
  unfold tensorConvHom
  rw [Algebra.TensorProduct.lift_tmul]
  change ((Algebra.ofId R C).convPostcomp d * algebraMap C (WithConv (C →ₗ[R] C)) c) z = _
  rw [mul_comm, ← Algebra.smul_def]
  change c * algebraMap R C (d z) = _
  rw [Algebra.smul_def, mul_comm]

/-- Scalar extension to the dual convolution algebra identifies the tensor product
with the convolution algebra of endomorphisms of the coordinate ring. -/
private noncomputable def tensorConvEquiv (R C : Type*) [CommRing R] [CommRing C]
    [HopfAlgebra R C] [Coalgebra.IsCocomm R C] [Module.Free R C] [Module.Finite R C] :
    WithConv (C →ₗ[R] R) ⊗[R] C ≃ₐ[R] WithConv (C →ₗ[R] C) := by
  let D := WithConv (C →ₗ[R] R)
  let E := WithConv (C →ₗ[R] C)
  let ψ : D ⊗[R] C ≃ₗ[R] E :=
    TensorProduct.congr (WithConv.linearEquiv R (C →ₗ[R] R)) (LinearEquiv.refl R C) ≪≫ₗ
      dualTensorHomEquiv R C C ≪≫ₗ (WithConv.linearEquiv R (C →ₗ[R] C)).symm
  have heq : (tensorConvHom R C).toLinearMap = ψ.toLinearMap := by
    apply TensorProduct.ext'
    intro d c
    apply WithConv.ext
    ext z
    change tensorConvHom R C (d ⊗ₜ[R] c) z = ψ (d ⊗ₜ[R] c) z
    rw [tensorConvHom_tmul]
    simp only [ψ, LinearEquiv.trans_apply, TensorProduct.congr_tmul, WithConv.linearEquiv_apply,
      LinearEquiv.refl_apply, WithConv.symm_linearEquiv_apply, dualTensorHomEquiv_tmul]
    rfl
  have hcoe : ⇑(tensorConvHom R C) = ⇑ψ := congrArg DFunLike.coe heq
  exact AlgEquiv.ofBijective (tensorConvHom R C) (hcoe.symm ▸ ψ.bijective)

private theorem tensorConvEquiv_tmul (R C : Type*) [CommRing R] [CommRing C]
    [HopfAlgebra R C] [Coalgebra.IsCocomm R C] [Module.Free R C] [Module.Finite R C]
    (d : WithConv (C →ₗ[R] R)) (c z : C) :
    tensorConvEquiv R C (d ⊗ₜ[R] c) z = d z • c :=
  tensorConvHom_tmul R C d c z

/-- Translation acts on the identity endomorphism in the convolution algebra
by multiplication by the given character. The antipode supplies its inverse. -/
private theorem character_pow_finrank_eq_one {R C : Type*} [CommRing R] [CommRing C]
    [HopfAlgebra R C] [Coalgebra.IsCocomm R C] [Module.Free R C] [Module.Finite R C]
    (a : WithConv (C →ₐ[R] R)) : a ^ Module.finrank R C = 1 := by
  classical
  let D := WithConv (C →ₗ[R] R)
  let E := WithConv (C →ₗ[R] C)
  let χ : WithConv (C →ₐ[R] R) →* D := {
    toFun := fun b ↦ WithConv.toConv b.ofConv.toLinearMap
    map_one' := AlgHom.toLinearMap_convOne
    map_mul' := AlgHom.toLinearMap_convMul }
  have hχ : Function.Injective χ := by
    intro b c h
    apply WithConv.ext
    ext z
    exact congrArg (fun d : D ↦ d z) h
  apply hχ
  rw [map_pow, map_one]
  rcases subsingleton_or_nontrivial D with hD | hD
  · letI := hD
    exact Subsingleton.elim _ _
  letI := hD
  letI : Nontrivial R := (algebraMap R D).domain_nontrivial
  let extendCharacter (b : WithConv (C →ₐ[R] R)) : WithConv (C →ₐ[R] C) :=
    WithConv.toConv ((Algebra.ofId R C).comp b.ofConv)
  let idC : WithConv (C →ₐ[R] C) := WithConv.toConv (AlgHom.id R C)
  let shift (b : WithConv (C →ₐ[R] R)) : C →ₐ[R] C := (extendCharacter b * idC).ofConv
  have hmul (b c : WithConv (C →ₐ[R] R)) : extendCharacter (b * c) = extendCharacter b * extendCharacter c :=
    WithConv.ext (AlgHom.comp_convMul_distrib (Algebra.ofId R C) b c)
  have hone : extendCharacter 1 = 1 := by rfl
  have hshift (b c : WithConv (C →ₐ[R] R)) : (shift b).comp (shift c) = shift (c * b) := by
    have hfix : (shift b).comp (extendCharacter c).ofConv = (extendCharacter c).ofConv := by
      ext z
      exact (shift b).commutes (c z)
    change (shift b).comp (extendCharacter c * idC).ofConv = (extendCharacter (c * b) * idC).ofConv
    rw [AlgHom.comp_convMul_distrib, hfix, hmul, mul_assoc]
    rfl
  let transC : C ≃ₐ[R] C := AlgEquiv.ofAlgHom (shift a) (shift a⁻¹)
    (by rw [hshift, inv_mul_cancel, show shift 1 = (extendCharacter 1 * idC).ofConv by rfl,
      hone, one_mul])
    (by rw [hshift, mul_inv_cancel, show shift 1 = (extendCharacter 1 * idC).ofConv by rfl,
      hone, one_mul])
  let trans : D ⊗[R] C ≃ₐ[D] D ⊗[R] C :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) transC
  let Φ := tensorConvEquiv R C
  have htrans (v : D ⊗[R] C) :
      Φ (trans v) = (transC.toAlgHom.convPostcomp : E →ₐ[R] E) (Φ v) := by
    have h : Φ.toLinearMap.comp (trans.restrictScalars R).toLinearMap =
        (transC.toAlgHom.convPostcomp : E →ₐ[R] E).toLinearMap.comp Φ.toLinearMap := by
      apply TensorProduct.ext'
      intro d c
      change Φ (d ⊗ₜ[R] transC c) = transC.toAlgHom.convPostcomp (Φ (d ⊗ₜ[R] c))
      apply WithConv.ext
      ext z
      change Φ (d ⊗ₜ[R] transC c) z = transC (Φ (d ⊗ₜ[R] c) z)
      rw [tensorConvEquiv_tmul, tensorConvEquiv_tmul, map_smul]
    exact DFunLike.congr_fun h v
  let e : D ⊗[R] C := Φ.symm (WithConv.toConv LinearMap.id)
  have he : IsUnit e := by
    have hid : IsUnit (WithConv.toConv (LinearMap.id : C →ₗ[R] C)) :=
      IsUnit.of_mul_eq_one _ (LinearMap.id_mul_antipode (R := R) (C := C))
    exact hid.map Φ.symm
  have hscale : trans e = algebraMap D (D ⊗[R] C) (χ a) * e := by
    apply Φ.injective
    rw [htrans, map_mul]
    have heval : Φ e = WithConv.toConv LinearMap.id := Φ.apply_symm_apply _
    simp only [heval]
    have hscalar : Φ (algebraMap D (D ⊗[R] C) (χ a)) =
        (Algebra.ofId R C).convPostcomp (χ a) := by
      apply WithConv.ext
      ext z
      change Φ (χ a ⊗ₜ[R] (1 : C)) z = _
      rw [tensorConvEquiv_tmul, Algebra.smul_def, mul_one] <;> rfl
    rw [hscalar]
    change WithConv.toConv ((shift a).toLinearMap.comp LinearMap.id) =
      WithConv.toConv (extendCharacter a).ofConv.toLinearMap * WithConv.toConv idC.ofConv.toLinearMap
    rw [LinearMap.comp_id, ← AlgHom.toLinearMap_convMul]
  have hrank : Module.finrank D (D ⊗[R] C) = Module.finrank R C := Module.finrank_baseChange
  rw [← hrank]
  exact pow_finrank_eq_one_of_algEquiv_apply_eq_mul trans (χ a) e he hscale

private theorem isCocomm_of_commutative_characters {R C : Type*} [CommRing R] [CommRing C]
    [HopfAlgebra R C]
    (hcomm : ∀ p q : WithConv (C →ₐ[R] (C ⊗[R] C)), p * q = q * p) :
    Coalgebra.IsCocomm R C := by
  let l : WithConv (C →ₐ[R] (C ⊗[R] C)) := WithConv.toConv Algebra.TensorProduct.includeLeft
  let r : WithConv (C →ₐ[R] (C ⊗[R] C)) := WithConv.toConv Algebra.TensorProduct.includeRight
  have hlr : Algebra.TensorProduct.lift l.ofConv r.ofConv (fun _ _ ↦ Commute.all _ _) =
      AlgHom.id R (C ⊗[R] C) := Algebra.TensorProduct.lift_includeLeft_includeRight
  have hrl : Algebra.TensorProduct.lift r.ofConv l.ofConv (fun _ _ ↦ Commute.all _ _) =
      (Algebra.TensorProduct.comm R C C).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro x y
    rw [Algebra.TensorProduct.lift_tmul]
    change (1 ⊗ₜ[R] x) * (y ⊗ₜ[R] 1) = y ⊗ₜ[R] x
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  constructor
  ext x
  have h := congrArg (fun p : WithConv (C →ₐ[R] (C ⊗[R] C)) ↦ p x) (hcomm r l)
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply, hrl, hlr] at h
  exact h

/-- The local sections of an affine commutative finite flat group are killed
by the rank at the closed point of the base. -/
public theorem pow_eq_one_of_finite_flat_local_sections {R : Type u} [CommRing R]
    [IsLocalRing R] {K : Scheme.{u}} {g : K ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R g) (hcomm : L.IsCommutative) [hfinite : IsFinite g] [hflat : Flat g]
    (m : ℕ) (hrank : ∀ s, g.finrank s = m) :
    letI := L.grpObjOverMk
    ∀ a : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ Over.mk g, a ^ m = 1 := by
  letI := L.grpObjOverMk
  haveI : IsCommMonObj (Over.mk g) := L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr hcomm
  intro a
  let R₀ := CommRingCat.of R
  let G : Grp (Over (Spec R₀)) := Grp.mk (Over.mk g)
  have haff : IsAffine G.X.left := isAffine_of_isAffineHom g
  obtain ⟨A, ⟨e⟩⟩ := (essImage_hopfSpec (R := R₀) (G := G)).mpr haff
  let C := A.unop
  let f := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let i : (Spec (CommRingCat.of C)).asOver (Spec R₀) ≅ Over.mk g :=
    (Grp.forget (Over (Spec R₀))).mapIso e
  let j : Spec (CommRingCat.of C) ≅ K := (Over.forget (Spec R₀)).mapIso i
  have hj : j.hom ≫ g = f := i.hom.w
  letI : IsIso j.hom := j.isIso_hom
  have hf : IsFinite f := by
    rw [← hj]
    exact MorphismProperty.comp_mem @IsFinite _ _ (inferInstance : IsFinite j.hom) hfinite
  have hfl : Flat f := by
    rw [← hj]
    haveI : IsOpenImmersion j.hom := IsOpenImmersion.of_isIso _
    exact @Flat.comp _ _ _ j.hom g inferInstance hflat
  letI : Module.Finite R C :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hf)
  letI : Module.Flat R C := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hfl)
  letI : Module.Free R C := Module.free_of_flat_of_isLocalRing
  have hdim : Module.finrank R C = m := by
    let s := IsLocalRing.closedPoint R
    calc
      Module.finrank R C = Module.rankAtStalk C s :=
        (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := C)) s).symm
      _ = f.finrank s := (Scheme.Hom.finrank_SpecMap_algebraMap R C s).symm
      _ = (j.hom ≫ g).finrank s := congrArg (fun k ↦ k.finrank s) hj.symm
      _ = g.finrank s :=
        congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _ j.hom g inferInstance hflat hfinite) s
      _ = m := hrank s
  haveI : IsMonHom i.hom := e.hom.hom.isMonHom_hom
  let points (T : Type u) [CommRing T] [Algebra R T] :
      WithConv (C →ₐ[R] T) ≃* ((Spec (CommRingCat.of T)).asOver (Spec R₀) ⟶ Over.mk g) :=
    (Spec.mapMulEquiv (R := R) (S := C) (T := T)).trans (Hom.mulEquivCongrRight i _)
  letI : Coalgebra.IsCocomm R C := isCocomm_of_commutative_characters fun p q ↦
    (points (C ⊗[R] C)).injective <| by rw [map_mul, map_mul, mul_comm]
  let k : (Spec R₀).asOver (Spec R₀) ≅ Over.mk (𝟙 (Spec R₀)) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 (Spec R₀) ≫ 𝟙 (Spec R₀) = Spec.map (𝟙 R₀)
      rw [Category.id_comp, Spec.map_id])
  letI : IsIso k.hom := k.isIso_hom
  apply (cancel_epi k.hom).mp
  rw [MonObj.comp_pow, MonObj.comp_one, ← (points R).apply_symm_apply (k.hom ≫ a), ← map_pow,
    ← map_one (points R), ← hdim]
  exact congrArg (points R) (character_pow_finrank_eq_one _)

/-- A finite flat group's universal point can be tested over the local rings
of its affine coordinate ring. Base change preserves the rank at these tests. -/
public theorem nsmulPt_eq_one_of_local_sections (m : ℕ)
    (hlocal : ∀ {R : Type u} [CommRing R] [IsLocalRing R] {K : Scheme.{u}}
      {g : K ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R g),
      L.IsCommutative → IsFinite g → Flat g → (∀ s, g.finrank s = m) →
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) g,
        nsmulPt L _ m x = L.one _) {B : Type u} [CommRing B]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)} (G : RelativeGroupLaw B f)
    (hcomm : G.IsCommutative) [IsFinite f] [Flat f] (hrank : ∀ s, f.finrank s = m)
    (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f) :
    nsmulPt G t m x = G.one t := by
  have hrestrict {V W : Scheme.{u}} (v : V ⟶ Spec (CommRingCat.of B))
      (w : W ⟶ Spec (CommRingCat.of B)) (j : W ⟶ V) (hj : j ≫ v = w)
      (z : SchemeHomOver v f) (n : ℕ) :
      schemeHomOverComp j hj (nsmulPt G v n z) =
        nsmulPt G w n (schemeHomOverComp j hj z) := by
    induction n with
    | zero => exact G.one_natural v w j hj
    | succ n ih =>
      simp only [nsmulPt, G.mul_natural v w j hj, ih]
  have haff : IsAffine A := isAffine_of_isAffineHom f
  let uPt : SchemeHomOver f f := ⟨𝟙 A, Category.id_comp f⟩
  let S := Scheme.Γ.obj (Opposite.op A)
  let i : A ≅ Spec S := A.isoSpec
  let lhs := (nsmulPt G f m uPt).1
  let rhs := (G.one f).1
  let a := Spec.preimage (i.inv ≫ lhs ≫ i.hom)
  let b := Spec.preimage (i.inv ≫ rhs ≫ i.hom)
  have hlocalize (P : Ideal S) [P.IsMaximal] :
      a ≫ CommRingCat.ofHom (algebraMap S (Localization.AtPrime P)) =
        b ≫ CommRingCat.ofHom (algebraMap S (Localization.AtPrime P)) := by
    let R := Localization.AtPrime P
    let j := Spec.map (CommRingCat.ofHom (algebraMap S R)) ≫ i.inv
    let localBase := j ≫ f
    let t' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) := 𝟙 _
    let g := RelativeGroupLaw.baseChangeStr localBase f
    let L := G.baseChange localBase
    let y : SchemeHomOver (t' ≫ localBase) f := ⟨j, (Category.id_comp localBase).symm⟩
    let z := RelativeGroupLaw.baseChangePointOfBase localBase y
    have hg (s) : g.finrank s = m :=
      (f.finrank_pullback_snd localBase s).trans (hrank (localBase s))
    have hz := hlocal L (hcomm.baseChange localBase) (inferInstance : IsFinite g)
      (inferInstance : Flat g) hg z
    have hbase (n : ℕ) :
        RelativeGroupLaw.baseChangePointToBase localBase (nsmulPt L t' n z) =
          nsmulPt G (t' ≫ localBase) n y := by
      induction n with
      | zero => exact G.baseChangePointToBase_one localBase t'
      | succ n ih =>
        simp only [nsmulPt, L, G.baseChangePointToBase_mul localBase, ih, z,
          RelativeGroupLaw.baseChangePointToBase_ofBase]
    have hy := congrArg (RelativeGroupLaw.baseChangePointToBase localBase) hz
    rw [hbase, G.baseChangePointToBase_one localBase t'] at hy
    have hju : schemeHomOverComp j y.2 uPt = y := Subtype.ext (Category.comp_id j)
    have hcomp : j ≫ lhs = j ≫ rhs := by
      have h := (hrestrict f (t' ≫ localBase) j y.2 uPt m).trans (by rw [hju, hy])
      rw [← G.one_natural f (t' ≫ localBase) j y.2] at h
      exact congrArg Subtype.val h
    apply Spec.map_injective
    let loc := CommRingCat.ofHom (algebraMap S R)
    change Spec.map (a ≫ loc) = Spec.map (b ≫ loc)
    have ha : Spec.map a = i.inv ≫ lhs ≫ i.hom := Spec.map_preimage _
    have hb : Spec.map b = i.inv ≫ rhs ≫ i.hom := Spec.map_preimage _
    rw [Spec.map_comp, Spec.map_comp, ha, hb]
    simpa only [j, loc, Category.assoc] using congrArg (fun k ↦ k ≫ i.hom) hcomp
  have hab : a = b := by
    ext r
    apply sub_eq_zero.mp
    apply eq_zero_of_localization
    intro P hP
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hlocalize P)) r
  have hu : nsmulPt G f m uPt = G.one f := by
    have h := congrArg Spec.map hab
    simp only [a, b, Spec.map_preimage, cancel_epi, cancel_mono, ← Category.assoc] at h
    exact Subtype.ext h
  have hxu : schemeHomOverComp x.1 x.2 uPt = x := Subtype.ext (Category.comp_id _)
  have h := hrestrict f t x.1 x.2 uPt m
  rw [hu, hxu, G.one_natural f t x.1 x.2] at h
  exact h.symm

#print axioms pow_finrank_eq_one_of_algEquiv_apply_eq_mul
#print axioms tensorConvHom
#print axioms tensorConvHom_tmul
#print axioms tensorConvEquiv_tmul
#print axioms tensorConvEquiv
#print axioms character_pow_finrank_eq_one
#print axioms isCocomm_of_commutative_characters
#print axioms pow_eq_one_of_finite_flat_local_sections
#print axioms nsmulPt_eq_one_of_local_sections

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftDeligneTorsion
