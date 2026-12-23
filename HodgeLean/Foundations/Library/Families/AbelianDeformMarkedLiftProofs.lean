module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformAffine
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
import HodgeLean.Ported.Hironaka.Scheme.IdealSheaf.Derivative.BaseChange
import HodgeLean.Ported.Hironaka.Scheme.Smooth.StandardChart
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Reduction ideals and affine chart comparisons for marked smooth lifts. -/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing.Support

universe u

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

private theorem markedLift_reduction_ideal (L : MarkedSmoothLift f π)
    (hπ : Function.Surjective π) (U : L.Y.affineOpens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom L.g U.val
    L.reduction.ker.ideal U = (RingHom.ker π).map (algebraMap R' Γ(L.Y, U.val)) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  have : IsClosedImmersion L.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      L.pullback.flip inferInstance
  let V := U.val
  let W := L.reduction ⁻¹ᵁ V
  let B := Γ(L.Y, V)
  let S := Γ(X, W)
  let I := RingHom.ker π
  let _ : Algebra R' R := π.toAlgebra
  let _ : Algebra R' B := Scheme.TwoAffineOpenCover.algebraOfHom L.g V
  have : IsAffine (V : Scheme.{u}) := U.property
  have H := (isPullback_morphismRestrict L.reduction V).paste_vert L.pullback
  have Hsections : IsPushout (CommRingCat.ofHom π) (CommRingCat.ofHom (algebraMap R' B))
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ f).appTop ≫ W.topIso.hom)
      (L.reduction.app V) := by
    refine (isPushout_appTop_of_isPullback H).flip.of_iso
      (Scheme.ΓSpecIso (.of R')) (Scheme.ΓSpecIso (.of R)) V.topIso W.topIso
      (Scheme.ΓSpecIso_naturality _) ?_ ?_ ?_
    · have hAlg : CommRingCat.ofHom (algebraMap R' B) =
          (Scheme.ΓSpecIso (.of R')).inv ≫ L.g.appLE ⊤ V le_top := by
        apply CommRingCat.Hom.ext
        rfl
      rw [hAlg, Iso.hom_inv_id_assoc]
      exact Scheme.Opens.ι_comp_appTop_topIso_hom L.g V
    · rw [Iso.hom_inv_id_assoc]
    · simpa only [Scheme.Hom.app_eq_appLE] using
        morphismRestrict_appTop_comp_topIso_hom L.reduction V
  let T := CommRingCat.isPushout_tensorProduct R' R B
  let e : CommRingCat.of (R ⊗[R'] B) ≅ S := T.isoIsPushout _ _ Hsections
  have he (b : B) : e.commRingCatIsoToRingEquiv (1 ⊗ₜ[R'] b) = (L.reduction.app V).hom b :=
    congrArg (fun a : B ⟶ S => a.hom b) (IsPushout.inr_isoIsPushout_hom (.of R) B T Hsections)
  let e₀ : (R' ⧸ I) ≃ₐ[R'] R := {
    __ := π.quotientKerEquivOfSurjective hπ
    commutes' := fun _ => rfl
  }
  let e₁ : (B ⧸ I.map (algebraMap R' B)) ≃+* S :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv.trans
      ((Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : B ≃ₐ[R'] B)).toRingEquiv.trans
        e.commRingCatIsoToRingEquiv)
  have he₁ (b : B) : e₁ (Ideal.Quotient.mk _ b) = (L.reduction.app V).hom b := by
    change e.commRingCatIsoToRingEquiv (Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : B ≃ₐ[R'] B)
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I (Ideal.Quotient.mk _ b))) = _
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul]
    change e.commRingCatIsoToRingEquiv (e₀ 1 ⊗ₜ[R'] b) = _
    rw [map_one]
    exact he b
  rw [Scheme.Hom.ker_apply]
  ext b
  change (L.reduction.app V).hom b = 0 ↔ b ∈ I.map (algebraMap R' B)
  rw [← he₁, ← e₁.map_zero, e₁.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem markedLift_reduction_sq_zero (L : MarkedSmoothLift f π)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (U : L.Y.affineOpens) : L.reduction.ker.ideal U * L.reduction.ker.ideal U = ⊥ := by
  let _ : Algebra R' Γ(L.Y, U.val) := Scheme.TwoAffineOpenCover.algebraOfHom L.g U.val
  rw [markedLift_reduction_ideal L hπ U, ← Ideal.map_mul, hI, Ideal.map_bot]

private theorem exists_markedLift_open (L : MarkedSmoothLift f π)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (U : X.Opens) : ∃ V : L.Y.Opens, L.reduction ⁻¹ᵁ V = U := by
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, by simpa only [pow_two, Ideal.zero_eq_bot] using hI⟩
  have h := (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    π hπ hn L.g f L.reduction L.pullback).2.2
  let e : X ≃ₜ L.Y := h.homeomorph L.reduction.base
  exact ⟨e.opensCongr U, e.opensCongr.symm_apply_apply U⟩

private noncomputable def affineSectionsAlgebra {T : Type u} [CommRing T] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of T)) : Algebra T Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (.of T)).inv ≫ g.appTop).hom.toAlgebra

private theorem affineSections_smooth {T : Type u} [CommRing T] {Y : Scheme.{u}}
    [IsAffine Y] (g : Y ⟶ Spec (CommRingCat.of T)) [Smooth g] :
    letI := affineSectionsAlgebra g
    Algebra.Smooth T Γ(Y, ⊤) := by
  letI := affineSectionsAlgebra g
  have hg := Smooth.smooth_appLE g (isAffineOpen_top _) (isAffineOpen_top _) le_top
  change (g.appLE ⊤ (g ⁻¹ᵁ ⊤) le_rfl).hom.Smooth at hg
  rw [Scheme.Hom.appLE_eq_app] at hg
  exact (RingHom.smooth_algebraMap).mp (RingHom.Smooth.respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of T)).symm.commRingCatIsoToRingEquiv hg)

private theorem exists_affineSections_baseChange (L : MarkedSmoothLift f π) [IsAffine L.Y] :
    letI := π.toAlgebra
    letI := affineSectionsAlgebra L.g
    letI := affineSectionsAlgebra f
    ∃ e : (R ⊗[R'] Γ(L.Y, ⊤)) ≃ₐ[R] Γ(X, ⊤),
      ∀ b, e (1 ⊗ₜ[R'] b) = L.reduction.appTop.hom b := by
  let B := Γ(L.Y, ⊤)
  let S := Γ(X, ⊤)
  letI := π.toAlgebra
  letI := affineSectionsAlgebra L.g
  letI := affineSectionsAlgebra f
  have H : IsPushout (CommRingCat.ofHom π) (CommRingCat.ofHom (algebraMap R' B))
      (CommRingCat.ofHom (algebraMap R S)) L.reduction.appTop := by
    refine (isPushout_appTop_of_isPullback L.pullback).flip.of_iso
      (Scheme.ΓSpecIso (.of R')) (Scheme.ΓSpecIso (.of R)) (Iso.refl B) (Iso.refl S)
      (Scheme.ΓSpecIso_naturality _) ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
    · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  let Htensor := CommRingCat.isPushout_tensorProduct R' R B
  let e := Htensor.isoIsPushout _ _ H
  refine ⟨{
    __ := e.commRingCatIsoToRingEquiv
    commutes' := fun a => congrArg (fun m : CommRingCat.of R ⟶ S => m.hom a)
      (IsPushout.inl_isoIsPushout_hom (.of R) B Htensor H)
  }, fun b => congrArg (fun m : B ⟶ S => m.hom b)
    (IsPushout.inr_isoIsPushout_hom (.of R) B Htensor H)⟩

private theorem exists_iso_of_affine_markedLifts (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (L M : MarkedSmoothLift f π)
    [IsAffine L.Y] [IsAffine M.Y] :
    ∃ e : L.Y ≅ M.Y, e.hom ≫ M.g = L.g ∧ L.reduction ≫ e.hom = M.reduction := by
  letI := π.toAlgebra
  letI := affineSectionsAlgebra L.g
  letI := affineSectionsAlgebra M.g
  letI := affineSectionsAlgebra f
  letI := affineSections_smooth L.g
  letI := affineSections_smooth M.g
  obtain ⟨a, ha⟩ := exists_affineSections_baseChange L
  obtain ⟨b, hb⟩ := exists_affineSections_baseChange M
  obtain ⟨r, hr⟩ := AbelianDeformAffine.exists_affine_overlap_lift_iso_of_squareZero
    hπ hI (b.trans a.symm)
  let rIso : Γ(M.Y, ⊤) ≅ Γ(L.Y, ⊤) := r.toRingEquiv.toCommRingCatIso
  have hbase : M.g.appTop ≫ rIso.hom = L.g.appTop := by
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R')).inv, ← Category.assoc]
    apply CommRingCat.Hom.ext
    exact RingHom.ext r.commutes
  have hred : rIso.hom ≫ L.reduction.appTop = M.reduction.appTop := by
    apply CommRingCat.Hom.ext
    apply RingHom.ext
    intro x
    have hx := congrArg a (hr x)
    change a (a.symm (b (1 ⊗ₜ[R'] x))) = a (1 ⊗ₜ[R'] r x) at hx
    rw [AlgEquiv.apply_symm_apply, hb, ha] at hx
    exact hx.symm
  let e := asIso L.Y.toSpecΓ ≪≫ Scheme.Spec.mapIso rIso.op ≪≫ (asIso M.Y.toSpecΓ).symm
  have he : e.hom ≫ M.Y.toSpecΓ = L.Y.toSpecΓ ≫ Spec.map rIso.hom := by
    change (L.Y.toSpecΓ ≫ (Spec.map rIso.hom ≫ inv M.Y.toSpecΓ)) ≫ M.Y.toSpecΓ = _
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨e, ?_, ?_⟩
  · rw [← cancel_mono (Spec (CommRingCat.of R')).toSpecΓ, Category.assoc,
      Scheme.toSpecΓ_naturality M.g, ← Category.assoc, he, Category.assoc,
      ← Spec.map_comp, hbase, ← Scheme.toSpecΓ_naturality]
  · rw [← cancel_mono M.Y.toSpecΓ, Category.assoc, he, ← Category.assoc,
      Scheme.toSpecΓ_naturality L.reduction, Category.assoc, ← Spec.map_comp, hred,
      ← Scheme.toSpecΓ_naturality]

private theorem exists_markedLift_chart_embedding {U : X.Opens} (C : ChartLift f π U)
    (L : MarkedSmoothLift f π) (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {V : L.Y.Opens}
    (hV : L.reduction ⁻¹ᵁ V = U) (hA : IsAffineOpen V) :
    ∃ j : C.lift.Y ⟶ L.Y, IsOpenImmersion j ∧
      j ≫ L.g = C.lift.g ∧ C.lift.reduction ≫ j = U.ι ≫ L.reduction := by
  let d := (X.isoOfEq hV.symm).hom ≫ (L.reduction ∣_ V)
  have hd : d ≫ V.ι = U.ι ≫ L.reduction := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  have h := IsOpenImmersion.isPullback d U.ι V.ι L.reduction hd.symm
    (by simpa only [Scheme.Opens.opensRange_ι] using hV)
  let M : MarkedSmoothLift (U.ι ≫ f) π :=
    ⟨V, V.ι ≫ L.g, d, h.paste_vert L.pullback, inferInstance⟩
  letI : IsAffine C.lift.Y := C.affine
  letI : IsAffine M.Y := hA
  obtain ⟨e, he, hr⟩ := exists_iso_of_affine_markedLifts hπ hI C.lift M
  exact ⟨e.hom ≫ V.ι, inferInstance, (Category.assoc _ _ _).trans he,
    by rw [← Category.assoc, hr]; exact hd⟩

private theorem appLE_eq_of_hom_eq {Y Z : Scheme.{u}} {a b : Y ⟶ Z} (h : a = b)
    (V : Z.Opens) (W : Y.Opens) (ha : W ≤ a ⁻¹ᵁ V) (hb : W ≤ b ⁻¹ᵁ V) :
    a.appLE V W ha = b.appLE V W hb := by
  subst b
  rfl

private theorem isIso_appLE_of_image_eq {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
    {W : Y.Opens} {V : Z.Opens} (h : j ''ᵁ W = V) (hle : W ≤ j ⁻¹ᵁ V) :
    IsIso (j.appLE V W hle) := by
  subst V
  rw [← j.appIso_hom' W]
  infer_instance

private theorem exists_realized_cocycle_of_affine_markedLift_opens
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (L : MarkedSmoothLift f π)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (hAffine : ∀ i (V : L.Y.Opens), L.reduction ⁻¹ᵁ V = K.U i → IsAffineOpen V) :
    ∃ e : A.Transitions, e.IsCocycle ∧ e.Realizes L := by
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, by simpa only [pow_two, Ideal.zero_eq_bot] using hI⟩
  have hHome := (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    π hπ hn L.g f L.reduction L.pullback).2.2
  let home : X ≃ₜ L.Y := hHome.homeomorph L.reduction.base
  let V := home.opensCongr
  have hV (W : X.Opens) : L.reduction ⁻¹ᵁ V W = W := V.symm_apply_apply W
  have charts (i : K.ι) := exists_markedLift_chart_embedding (A.chart i) L hπ hI
    (hV (K.U i)) (hAffine i _ (hV (K.U i)))
  choose j hj hbase hred using charts
  letI (i : K.ι) : IsOpenImmersion (j i) := hj i
  let lift (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) := (A.chart i).liftOpen ⟨W, hi⟩
  have himage (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) : j i ''ᵁ lift i W hi = V W := by
    let C := A.chart i
    have hSurj : Function.Surjective C.lift.reduction :=
      (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
        π hπ hn C.lift.g ((K.U i).ι ≫ f) C.lift.reduction C.lift.pullback).2.2.surjective
    have hcomm : j i ∘ C.lift.reduction = L.reduction ∘ (K.U i).ι := by
      funext x
      change (C.lift.reduction ≫ j i) x = ((K.U i).ι ≫ L.reduction) x
      rw [hred i]
    have hsub : (K.U i).ι ''ᵁ (C.lift.reduction ⁻¹ᵁ lift i W hi) = W := by
      rw [C.liftOpen_reduce, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    apply TopologicalSpace.Opens.ext
    change j i '' (lift i W hi : Set C.lift.Y) = (V W : Set L.Y)
    calc
      _ = j i '' (C.lift.reduction '' (C.lift.reduction ⁻¹ᵁ lift i W hi : Set (K.U i))) :=
        congrArg (fun S : Set C.lift.Y => j i '' S)
          (Set.image_preimage_eq (lift i W hi : Set C.lift.Y) hSurj).symm
      _ = L.reduction '' ((K.U i).ι '' (C.lift.reduction ⁻¹ᵁ lift i W hi : Set (K.U i))) := by
        rw [← Set.image_comp, hcomm, Set.image_comp]
      _ = L.reduction '' (W : Set X) :=
        congrArg (fun O : X.Opens => L.reduction '' (O : Set X)) hsub
      _ = _ := (congrArg (fun O : X.Opens => L.reduction '' (O : Set X)) (hV W).symm).trans
        (Set.image_preimage_eq _ hHome.surjective)
  have hle (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) : lift i W hi ≤ j i ⁻¹ᵁ V W := by
    rw [← himage i hi, (j i).preimage_image_eq]
  letI (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      IsIso ((j i).appLE (V W) (lift i W hi) (hle i hi)) :=
    isIso_appLE_of_image_eq (j i) (himage i hi) (hle i hi)
  let s (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) : Γ(L.Y, V W) ≅ A.ring i hi :=
    asIso ((j i).appLE (V W) (lift i W hi) (hle i hi))
  have s_base (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      L.g.appLE ⊤ (V W) le_top ≫ (s i W hi).hom =
        (A.chart i).lift.g.appLE ⊤ (lift i W hi) le_top :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans
      (appLE_eq_of_hom_eq (hbase i) _ _ _ _)
  have s_reduce (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      (s i W hi).hom ≫ (A.chart i).reduce hi = L.reduction.appLE (V W) W (hV W).ge := by
    let d := X.homOfLE hi ≫ (A.chart i).lift.reduction
    have hd : d ≫ j i = W.ι ≫ L.reduction := by
      rw [Category.assoc, hred i, ← Category.assoc, Scheme.homOfLE_ι]
    have hdle : ⊤ ≤ d ⁻¹ᵁ lift i W hi := by
      rw [Scheme.Hom.comp_preimage, (A.chart i).liftOpen_reduce, ← Scheme.Hom.comp_preimage,
        Scheme.homOfLE_ι, W.ι_preimage_self]
    change (j i).appLE (V W) (lift i W hi) (hle i hi) ≫
        (d.appLE (lift i W hi) ⊤ hdle ≫ W.topIso.hom) = _
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE,
      appLE_eq_of_hom_eq hd (V W) ⊤ _
        (by rw [Scheme.Hom.comp_preimage, hV W, W.ι_preimage_self]),
      ← Scheme.Hom.appLE_comp_appLE W.ι L.reduction (V W) W ⊤ (hV W).ge W.ι_preimage_self.ge,
      Category.assoc, ι_appLE_top_eq_topIso_inv, Iso.inv_hom_id, Category.comp_id]
  have s_res (i : K.ι) {T W : X.Opens} (l : T ≤ W) (hi : W ≤ K.U i) :
      (s i W hi).hom ≫ A.res i l hi =
        L.Y.presheaf.map (homOfLE (V.monotone l)).op ≫ (s i T (l.trans hi)).hom := by
    change (j i).appLE _ _ _ ≫ _ = _ ≫ (j i).appLE _ _ _
    rw [LiftAtlas.res, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  let t (i k : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hk : W ≤ K.U k) :=
    (s k W hk).symm ≪≫ s i W hi
  have s_trans (i k : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hk : W ≤ K.U k) :
      (s k W hk).hom ≫ (t i k W hi hk).hom = (s i W hi).hom :=
    Iso.hom_inv_id_assoc _ _
  let e : A.Transitions := {
    app := t
    overBase i k W hi hk := by
      change _ ≫ (t i k W hi hk).hom = _
      rw [← s_base k W hk, Category.assoc, s_trans, s_base]
    reduce i k W hi hk := by
      change (t i k W hi hk).hom ≫ _ = _
      rw [← cancel_epi (s k W hk).hom, ← Category.assoc, s_trans, s_reduce, s_reduce]
    restrict i k T W l hi hk := by
      change (t i k W hi hk).hom ≫ _ = _ ≫ (t i k T (l.trans hi) (l.trans hk)).hom
      rw [← cancel_epi (s k W hk).hom, ← Category.assoc, s_trans, s_res,
        ← Category.assoc, s_res, Category.assoc, s_trans] }
  refine ⟨e, ?_, ⟨j, hj, hbase, hred, ?_⟩⟩
  · intro i k m W hi hk hm
    change (t k m W hk hm).hom ≫ (t i k W hi hk).hom = (t i m W hi hm).hom
    rw [← cancel_epi (s m W hm).hom, ← Category.assoc, s_trans, s_trans, s_trans]
  · intro i k W hi hk
    refine ⟨(himage i hi).trans (himage k hk).symm, ?_⟩
    have hreal (O : L.Y.Opens) (hO : O = V W) (hki : lift k W hk ≤ j k ⁻¹ᵁ O)
        (hii : lift i W hi ≤ j i ⁻¹ᵁ O) :
        (j k).appLE O (lift k W hk) hki ≫ (t i k W hi hk).hom =
          (j i).appLE O (lift i W hi) hii := by
      subst O
      exact s_trans i k W hi hk
    exact hreal _ (himage i hi) _ _

#print axioms markedLift_reduction_ideal
#print axioms markedLift_reduction_sq_zero
#print axioms exists_markedLift_open
#print axioms affineSectionsAlgebra
#print axioms affineSections_smooth
#print axioms exists_affineSections_baseChange
#print axioms exists_iso_of_affine_markedLifts
#print axioms exists_markedLift_chart_embedding
#print axioms appLE_eq_of_hom_eq
#print axioms isIso_appLE_of_image_eq
#print axioms exists_realized_cocycle_of_affine_markedLift_opens

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing.Support
