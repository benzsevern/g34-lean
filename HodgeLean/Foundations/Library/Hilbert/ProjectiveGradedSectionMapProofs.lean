module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionMapDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization Opposite
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveGradedSectionMapProofs

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace (ClosedImmCech.canonicalAlg_eq)

/-- Restriction commutes with the pullback unit (ported NYLL frame-pullback lemma). -/
alias FramePullback.res_eta := AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_eta

/-- The pullback unit is semilinear (ported NYLL frame-pullback lemma). -/
alias FramePullback.eta_smul := AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.eta_smul

/-- Extending coefficients maps the `i`-th standard chart into the `i`-th standard chart. -/
theorem map_standardOpen_le (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)
    (i : Fin (n + 1)) :
    ProjSpace.standardOpen A n i ≤ ProjSpace.map R A n ⁻¹ᵁ ProjSpace.standardOpen R n i := by
  show _ ≤ Proj.map _ _ ⁻¹ᵁ _
  rw [Proj.map_preimage_basicOpen, ProjSpace.mvMapGraded_X]

/-- Extending coefficients sends the ratio `p / X_i^d` to the ratio of the extended form. -/
theorem map_appLE_homogeneousRatioSection (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (n d : ℕ) (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) (i : Fin (n + 1)) :
    (ProjSpace.map R A n).appLE (ProjSpace.standardOpen R n i) (ProjSpace.standardOpen A n i)
        (map_standardOpen_le R A n i) (ProjSpace.homogeneousRatioSection R n d p i) =
      ProjSpace.homogeneousRatioSection A n d
        ⟨ProjSpace.mvMapGraded R A n p.val, (ProjSpace.mvMapGraded R A n).map_mem p.property⟩ i := by
  have h1 := congrArg (fun φ => φ.hom (Away.mk _ (ProjSpace.X_mem_one R n i) d p.val (by
      simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using p.property)))
    (Proj.awayToSection_comp_appLE (ProjSpace.mvMapGraded R A n)
      (ProjSpace.irrelevant_le_map_mvMapGraded R A n) (ProjSpace.X_mem_one R n i))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
    Away.map_mk] at h1
  have hx : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) =
      ProjSpace.mvMapGraded R A n (MvPolynomial.X i) * 1 := by
    rw [mul_one, ProjSpace.mvMapGraded_X]
  have h2 := congrArg (fun φ => φ.hom (Away.mk _ ((ProjSpace.mvMapGraded R A n).map_mem
      (ProjSpace.X_mem_one R n i)) d (ProjSpace.mvMapGraded R A n p.val)
      ((ProjSpace.mvMapGraded R A n).map_mem (by
        simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using p.property))))
    (Proj.awayMap_awayToSection _ (f := ProjSpace.mvMapGraded R A n (MvPolynomial.X i))
      (SetLike.GradedOne.one_mem (A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
      hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h2
  unfold ProjSpace.homogeneousRatioSection
  rw [← Scheme.Hom.appLE_map (ProjSpace.map R A n) (Proj.map_preimage_basicOpen _ _ _).ge
    (homOfLE ((map_standardOpen_le R A n i).trans_eq (Proj.map_preimage_basicOpen _ _ _))).op]
  rw [CommRingCat.comp_apply]
  erw [h1]
  erw [← h2]
  congr 1
  apply val_injective
  erw [val_awayMap_mk]
  simp only [one_pow, mul_one]
  rfl



/-- The ratio section is linear over the coefficient ring, acting through the structure map. -/
theorem homogeneousRatioSection_smul (R : Type) [CommRing R] (n d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) (i : Fin (n + 1)) (r : R) :
    ProjSpace.homogeneousRatioSection R n d (r • p) i =
      (ProjSpace.π R n).appLE ⊤ (ProjSpace.standardOpen R n i) le_top
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) *
        ProjSpace.homogeneousRatioSection R n d p i := by
  have hb :
      (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
          (MvPolynomial.X i)).hom
        ((HomogeneousLocalization.fromZeroRingHom _ _) (ProjSpace.grad0Equiv R n r)) =
      (ProjSpace.π R n).appLE ⊤ (ProjSpace.standardOpen R n i) le_top
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
    have h := ClosedImmCech.canonicalAlg_eq (A := R) (n := n)
      (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) {i}
      (Finset.singleton_nonempty i) r
    have hp : (∏ j ∈ ({i} : Finset (Fin (n + 1))), (MvPolynomial.X j :
        MvPolynomial (Fin (n + 1)) R)) = MvPolynomial.X i := by simp
    rw [hp] at h
    simp only [Scheme.Hom.id_app] at h
    exact h.trans rfl
  rw [← hb]
  unfold ProjSpace.homogeneousRatioSection
  rw [← map_mul]
  apply congrArg (Proj.awayToSection _ (MvPolynomial.X i)).hom
  apply HomogeneousLocalization.val_injective
  have hv : (HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule
      (Fin (n + 1)) R) (Submonoid.powers (MvPolynomial.X i)) (ProjSpace.grad0Equiv R n r)).val =
      Localization.mk (MvPolynomial.C r) 1 := rfl
  rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, hv,
    Localization.mk_mul, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, one_mul]


/-- Equal morphisms induce equal restricted section maps. -/
theorem appLE_eq_of_eq {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

/-- On the full preimage, the restricted section map has the same zeros as `app`. -/
theorem appLE_eq_zero_iff {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens) (W : X.Opens)
    (hW : W = f ⁻¹ᵁ U) (x : Γ(Y, U)) : f.appLE U W hW.le x = 0 ↔ f.app U x = 0 := by
  subst hW
  rw [Scheme.Hom.appLE_eq_app]

/-- An isomorphism of schemes is injective on sections over a full preimage. -/
theorem appLE_injective_of_isIso {X Y : Scheme} (f : X ⟶ Y) [IsIso f] (V : Y.Opens)
    (D : X.Opens) (hD : D = f ⁻¹ᵁ V) : Function.Injective (f.appLE V D hD.le) := by
  subst hD
  rw [Scheme.Hom.appLE_eq_app]
  exact (ConcreteCategory.bijective_of_isIso (f.app V)).1

/-- The image of an open under an isomorphism is the open it is the preimage of. -/
theorem image_eq_of_preimage_eq {X Y : Scheme} (e : X ≅ Y) (D : X.Opens) (V : Y.Opens)
    (h : e.hom ⁻¹ᵁ V = D) : e.hom ''ᵁ D = V := by
  have h1 : e.hom ⁻¹ᵁ (e.hom ''ᵁ D) = e.hom ⁻¹ᵁ V := by
    rw [Scheme.Hom.preimage_image_eq, h]
  have h2 := congrArg (fun O => e.inv ⁻¹ᵁ O) h1
  simpa only [← Scheme.Hom.comp_preimage, e.inv_hom_id, Scheme.Hom.id_preimage] using h2


/-- The inverse of `X ≅ Spec Γ(X)` on global sections is the inverse of `ΓSpecIso`. -/
theorem isoSpec_inv_appTop_eq (X : Scheme) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  have h := congrArg Scheme.Hom.appTop X.isoSpec_inv_toSpecΓ
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom, h, Iso.hom_inv_id]
  rfl

/-- Extending coefficients pulls the `i`-th standard chart back to the `i`-th standard chart. -/
theorem map_preimage_standardOpen (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)
    (i : Fin (n + 1)) :
    ProjSpace.map R A n ⁻¹ᵁ ProjSpace.standardOpen R n i = ProjSpace.standardOpen A n i := by
  show Proj.map _ _ ⁻¹ᵁ _ = _
  rw [Proj.map_preimage_basicOpen, ProjSpace.mvMapGraded_X]

/-- A degree-`d` form is the sum of its coefficients times its extended complex monomials. -/
theorem sum_coeff_smul_map_monomial (R : Type) [CommRing R] [Algebra ℂ R] (n d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) :
    ∑ m ∈ p.val.support, p.val.coeff m •
      (⟨ProjSpace.mvMapGraded ℂ R n
          (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ))),
        (ProjSpace.mvMapGraded ℂ R n).map_mem (MvPolynomial.homogeneousComponent_mem d _)⟩ :
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) = p := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  conv_rhs => rw [MvPolynomial.as_sum p.val]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact ((MvPolynomial.mem_homogeneousSubmodule d _).mp p.property)
      (MvPolynomial.mem_support_iff.mp hm)
  rw [SetLike.val_smul]
  change p.val.coeff m • MvPolynomial.map (algebraMap ℂ R)
    (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ))) = _
  rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule d _).mpr
    (MvPolynomial.isHomogeneous_monomial (1 : ℂ) hdeg))]
  simp only [↓reduceIte]
  rw [MvPolynomial.map_monomial, map_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]


/-- The chart numerator `∑ c_m X^m / X_i^d` of a form, as a section of `ℙⁿ_S` over the
preimage of the `i`-th complex chart. -/
def chartNumerator (n : ℕ) {S : Over (Spec ↧ℂ)} (d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d) (i : Fin (n + 1)) :
    Γ(Product (degreeProjectiveSpace n) S,
      pullback.fst (degreeProjectiveSpace n).hom S.hom ⁻¹ᵁ ProjSpace.standardOpen ℂ n i) :=
  ∑ m ∈ p.val.support,
    (pullback.snd (degreeProjectiveSpace n).hom S.hom).appLE ⊤ _ (fun _ _ => Set.mem_univ _)
        (p.val.coeff m) *
      (pullback.fst (degreeProjectiveSpace n).hom S.hom).appLE _ _ le_rfl
        (ProjSpace.homogeneousRatioSection ℂ n d
          ⟨MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ)),
            MvPolynomial.homogeneousComponent_mem d _⟩ i)

/-- Under `e`, the chart numerator of `p` is the ratio section `p / X_i^d`. -/
theorem chartNumerator_appLE (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv)
    (d : ℕ) (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d)
    (i : Fin (n + 1))
    (h : ProjSpace.standardOpen Γ(S.left, ⊤) n i ≤ e.hom ⁻¹ᵁ
      (pullback.fst (degreeProjectiveSpace n).hom S.hom ⁻¹ᵁ ProjSpace.standardOpen ℂ n i)) :
    e.hom.appLE _ _ h (chartNumerator n d p i) =
      ProjSpace.homogeneousRatioSection Γ(S.left, ⊤) n d p i := by
  let _ : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  let fst := pullback.fst (degreeProjectiveSpace n).hom S.hom
  let snd := pullback.snd (degreeProjectiveSpace n).hom S.hom
  let U := ProjSpace.standardOpen ℂ n i
  let V := fst ⁻¹ᵁ U
  let D := ProjSpace.standardOpen Γ(S.left, ⊤) n i
  have hs : ∀ c : Γ(S.left, ⊤), e.hom.appLE V D h (snd.appLE ⊤ V (fun _ _ => Set.mem_univ _) c) =
      (ProjSpace.π Γ(S.left, ⊤) n).appLE ⊤ D le_top
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(S.left, ⊤))).inv c) := by
    intro c
    change (snd.appLE ⊤ V (fun _ _ => Set.mem_univ _) ≫ e.hom.appLE V D h) c = _
    erw [Scheme.Hom.appLE_comp_appLE]
    rw [appLE_eq_of_eq hsnd _ _ _ (by simp)]
    erw [Scheme.Hom.comp_appLE]
    rw [CommRingCat.comp_apply]
    rw [show S.left.isoSpec.inv.app ⊤ c = (Scheme.ΓSpecIso Γ(S.left, ⊤)).inv c from
      congrArg (fun φ => φ.hom c) (isoSpec_inv_appTop_eq S.left)]
    rfl
  have hf : ∀ m, e.hom.appLE V D h (fst.appLE U V le_rfl (ProjSpace.homogeneousRatioSection ℂ n d
        ⟨MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ)),
          MvPolynomial.homogeneousComponent_mem d _⟩ i)) =
      ProjSpace.homogeneousRatioSection Γ(S.left, ⊤) n d
        ⟨ProjSpace.mvMapGraded ℂ Γ(S.left, ⊤) n
          (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ))),
        (ProjSpace.mvMapGraded ℂ Γ(S.left, ⊤) n).map_mem
          (MvPolynomial.homogeneousComponent_mem d _)⟩ i := by
    intro m
    change (fst.appLE U V le_rfl ≫ e.hom.appLE V D h) _ = _
    erw [Scheme.Hom.appLE_comp_appLE]
    rw [appLE_eq_of_eq hfst _ _ _ (map_standardOpen_le ℂ Γ(S.left, ⊤) n i)]
    exact map_appLE_homogeneousRatioSection ℂ Γ(S.left, ⊤) n d _ i
  conv_rhs => rw [← sum_coeff_smul_map_monomial Γ(S.left, ⊤) n d p]
  refine Eq.trans ?_
    (map_sum (ProjSpace.homogeneousRatioSectionAddHom Γ(S.left, ⊤) n d i) _ _).symm
  simp only [chartNumerator, map_sum, map_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  change _ = ProjSpace.homogeneousRatioSection Γ(S.left, ⊤) n d _ i
  exact (congrArg₂ (· * ·) (hs _) (hf m)).trans
    (homogeneousRatioSection_smul _ n d _ i _).symm

/-- The chart numerator vanishes on the subscheme exactly when the ratio lies in the chart ideal. -/
theorem chartNumerator_eq_zero_iff (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv)
    (d : ℕ) (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d)
    (i : Fin (n + 1)) :
    J.subschemeι.appLE (pullback.fst (degreeProjectiveSpace n).hom S.hom ⁻¹ᵁ
        ProjSpace.standardOpen ℂ n i)
      ((J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom) ⁻¹ᵁ
        ProjSpace.standardOpen ℂ n i) le_rfl (chartNumerator n d p i) = 0 ↔
      ProjSpace.homogeneousRatioSection Γ(S.left, ⊤) n d p i ∈
        (J.comap e.hom).ideal ⟨ProjSpace.standardOpen Γ(S.left, ⊤) n i,
          Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one Γ(S.left, ⊤) n i) Nat.one_pos⟩ := by
  let _ : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  let ι := J.subschemeι
  let fst := pullback.fst (degreeProjectiveSpace n).hom S.hom
  let U := ProjSpace.standardOpen ℂ n i
  let W := (J.subschemeι ≫ fst) ⁻¹ᵁ U
  let V := fst ⁻¹ᵁ U
  let D := ProjSpace.standardOpen Γ(S.left, ⊤) n i
  have hD : D = e.hom ⁻¹ᵁ V := by
    change _ = (e.hom ≫ fst) ⁻¹ᵁ U
    rw [show e.hom ≫ fst = ProjSpace.map ℂ Γ(S.left, ⊤) n from hfst, map_preimage_standardOpen]
  have hE : e.hom ''ᵁ D = V := image_eq_of_preimage_eq e D V hD.symm
  have hW : W = ι ⁻¹ᵁ (e.hom ''ᵁ D) := by rw [hE]; rfl
  let ψ := ProjSpace.homogeneousRatioSection Γ(S.left, ⊤) n d p i
  let y := (e.hom.appIso D).inv ψ
  have hy : e.hom.appLE (e.hom ''ᵁ D) D (Scheme.Hom.preimage_image_eq e.hom D).ge y = ψ := by
    rw [← Scheme.Hom.appIso_hom']
    exact Iso.inv_hom_id_apply (e.hom.appIso D) ψ
  let y' := (Product (degreeProjectiveSpace n) S).presheaf.map (homOfLE hE.ge).op y
  have hy' : e.hom.appLE V D hD.le y' = ψ := by
    rw [← hy]
    change ((Product (degreeProjectiveSpace n) S).presheaf.map (homOfLE hE.ge).op ≫
      e.hom.appLE V D hD.le) y = _
    rw [Scheme.Hom.map_appLE]
  have hg : y' = chartNumerator n d p i := appLE_injective_of_isIso e.hom V D hD
    (hy'.trans (chartNumerator_appLE n e hfst hsnd d p i hD.le).symm)
  have h1 : ι.appLE V W le_rfl y' = ι.appLE (e.hom ''ᵁ D) W hW.le y := by
    change ((Product (degreeProjectiveSpace n) S).presheaf.map (homOfLE hE.ge).op ≫
      ι.appLE V W le_rfl) y = _
    erw [Scheme.Hom.map_appLE]
  have e1 : ι.appLE V W le_rfl (chartNumerator n d p i) = ι.appLE (e.hom ''ᵁ D) W hW.le y :=
    (congrArg (ι.appLE V W le_rfl) hg).symm.trans h1
  have e2 : ι.appLE (e.hom ''ᵁ D) W hW.le y = 0 ↔ ι.app (e.hom ''ᵁ D) y = 0 :=
    appLE_eq_zero_iff ι _ W hW y
  have hDaff : IsAffineOpen D :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one Γ(S.left, ⊤) n i) Nat.one_pos
  have e3 := (Ideal.ext_iff.mp
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J e.hom ⟨D, hDaff⟩)) ψ
  have e4 : y ∈ J.ideal ⟨e.hom ''ᵁ D, hDaff.image_of_isOpenImmersion e.hom⟩ ↔
      ι.app (e.hom ''ᵁ D) y = 0 := by
    rw [← Scheme.IdealSheafData.ker_subschemeι_app]
    exact RingHom.mem_ker
  have e12 := (Iff.of_eq (congrArg (· = (0 : Γ(J.subscheme, W))) e1)).trans e2
  have e34 := e3.trans e4
  exact e12.trans e34.symm


/-- The graded section map as a sum over the monomials of the form. -/
theorem projectiveGradedSectionMap_eq_sum (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d) :
    projectiveGradedSectionMap n J d p = ∑ m ∈ p.val.support, p.val.coeff m •
      projectiveFormSection n J d
        ⟨MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ)),
          MvPolynomial.homogeneousComponent_mem d _⟩ := by
  rw [projectiveGradedSectionMap, LinearMap.comp_apply, Module.Basis.constr_apply]
  rfl

/-- On the chart over `D₊(X_i)` a complex form section is its ratio times the pulled-back frame. -/
theorem formSection_restrict (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) (i : Fin (n + 1))
    (x : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    let q := J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom
    let π := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom
    let G := (Scheme.Modules.pullback q).obj (projectiveDegreeTwist n d)
    G.presheaf.map (homOfLE (show q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i ≤ π ⁻¹ᵁ ⊤ from
        fun _ _ => Set.mem_univ _)).op (projectiveFormSection n J d x) =
      q.app _ (ProjSpace.homogeneousRatioSection ℂ n d x i) •
        G.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i ≤ ⊤)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
            (projectiveDegreeTwist n d)).app ⊤
            (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)) := by
  intro q π G
  let M := projectiveDegreeTwist n d
  let U := ProjSpace.standardOpen ℂ n i
  have h1 := FramePullback.res_eta q M (le_top : U ≤ ⊤) (ProjSpace.polynomialTwistingSection ℂ n d x)
  have h2 := FramePullback.res_eta q M (le_top : U ≤ ⊤)
    (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)
  have h3 := ProjSpace.polynomialTwistingSection_restrict ℂ n d x i
  have h4 := FramePullback.eta_smul q M U (ProjSpace.homogeneousRatioSection ℂ n d x i)
    (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d))
  refine h1.trans ?_
  refine (congrArg (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.eta q M U) h3).trans ?_
  refine h4.trans ?_
  exact congrArg (fun z => q.app U (ProjSpace.homogeneousRatioSection ℂ n d x i) • z) h2.symm


/-- On the chart over `D₊(X_i)` the image of a form is its chart numerator times the frame. -/
theorem chart_restrict (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d) (i : Fin (n + 1)) :
    let q := J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom
    let π := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom
    let G := (Scheme.Modules.pullback q).obj (projectiveDegreeTwist n d)
    G.presheaf.map (homOfLE (show q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i ≤ π ⁻¹ᵁ ⊤ from
        fun _ _ => Set.mem_univ _)).op (projectiveGradedSectionMap n J d p) =
      J.subschemeι.appLE (pullback.fst (degreeProjectiveSpace n).hom S.hom ⁻¹ᵁ
          ProjSpace.standardOpen ℂ n i) (q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i) le_rfl
          (chartNumerator n d p i) •
        G.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i ≤ ⊤)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
            (projectiveDegreeTwist n d)).app ⊤
            (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)) := by
  intro q π G
  let ι := J.subschemeι
  let fst := pullback.fst (degreeProjectiveSpace n).hom S.hom
  let snd := pullback.snd (degreeProjectiveSpace n).hom S.hom
  let U := ProjSpace.standardOpen ℂ n i
  let W := q ⁻¹ᵁ U
  let V := fst ⁻¹ᵁ U
  have hW : W ≤ π ⁻¹ᵁ ⊤ := fun _ _ => Set.mem_univ _
  let frame : Γ(G, W) := G.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
    (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
      (projectiveDegreeTwist n d)).app ⊤
      (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d))
  let x : (Fin (n + 1) →₀ ℕ) → MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d := fun m =>
    ⟨MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ)),
      MvPolynomial.homogeneousComponent_mem d _⟩
  have hterm : ∀ m, G.presheaf.map (homOfLE hW).op
      (p.val.coeff m • projectiveFormSection n J d (x m)) =
      (π.appLE ⊤ W hW (p.val.coeff m) * q.app U (ProjSpace.homogeneousRatioSection ℂ n d (x m) i))
        • frame := by
    intro m
    have h1 := Scheme.Modules.map_smul G (homOfLE hW) (π.app ⊤ (p.val.coeff m))
      (projectiveFormSection n J d (x m))
    refine h1.trans ?_
    refine (congrArg (fun z => π.appLE ⊤ W hW (p.val.coeff m) • z)
      (formSection_restrict n J d i (x m))).trans ?_
    exact smul_smul _ _ _
  have hsum : ∑ m ∈ p.val.support,
      π.appLE ⊤ W hW (p.val.coeff m) * q.app U (ProjSpace.homogeneousRatioSection ℂ n d (x m) i) =
      ι.appLE V W le_rfl (chartNumerator n d p i) := by
    simp only [chartNumerator, map_sum, map_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · change _ = (snd.appLE ⊤ V (fun _ _ => Set.mem_univ _) ≫ ι.appLE V W le_rfl) _
      erw [Scheme.Hom.appLE_comp_appLE]
    · change _ = (fst.appLE U V le_rfl ≫ ι.appLE V W le_rfl) _
      erw [Scheme.Hom.appLE_comp_appLE]
      rw [Scheme.Hom.app_eq_appLE]
  refine (congrArg (fun z => G.presheaf.map (homOfLE hW).op z)
    (projectiveGradedSectionMap_eq_sum n J d p)).trans ?_
  refine (map_sum _ _ _).trans ?_
  refine (Finset.sum_congr rfl fun m _ => hterm m).trans ?_
  refine (Finset.sum_smul ..).symm.trans ?_
  exact congrArg (· • frame) hsum

theorem projectiveGradedSectionMap_chart_eq_zero_iff_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv)
    (d : ℕ) (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d)
    (i : Fin (n + 1)) :
    let q := J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom
    let π := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom
    let G := (Scheme.Modules.pullback q).obj (projectiveDegreeTwist n d)
    G.presheaf.map (homOfLE (show q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i ≤ π ⁻¹ᵁ ⊤ from
        fun _ _ => Set.mem_univ _)).op
        (projectiveGradedSectionMap n J d p) = 0 ↔
      ProjSpace.homogeneousRatioSection Γ(S.left, ⊤) n d p i ∈
        (J.comap e.hom).ideal ⟨ProjSpace.standardOpen Γ(S.left, ⊤) n i,
          Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one Γ(S.left, ⊤) n i) Nat.one_pos⟩ := by
  intro q π G
  have hframe := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul q
    (projectiveDegreeTwist n d)
    (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)
    (fun W' hW' => ((ProjSpace.isFrameOn_twistingCoordinateSection ℂ n i).tensorPowSection_monoidalV2
      d) le_top hW') (q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i) le_rfl
  have hiff : ∀ a : Γ(J.subscheme, q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i),
      a • G.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i ≤ ⊤)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
            (projectiveDegreeTwist n d)).app ⊤
            (Scheme.Modules.tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)) = 0 ↔
        a = 0 := by
    intro a
    constructor
    · intro h0
      apply hframe.1
      exact h0.trans (zero_smul _ _).symm
    · intro h0
      rw [h0, zero_smul]
  exact (Iff.of_eq (congrArg (· = 0) (chart_restrict n J d p i))).trans
    ((hiff _).trans (chartNumerator_eq_zero_iff n J e hfst hsnd d p i))


#print axioms projectiveGradedSectionMap_chart_eq_zero_iff_aux

/-- The coordinate charts of projective space pull back to an open cover of the subscheme. -/
theorem chart_preimage_cover (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    let q := J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom
    let π := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom
    π ⁻¹ᵁ ⊤ ≤ ⨆ i : Fin (n + 1), q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i := by
  intro q π x _
  have hx : q.base x ∈ (⨆ j, ProjSpace.twistingCover ℂ n j) := by
    rw [ProjSpace.iSup_twistingCover]
    trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hx ⊢
  obtain ⟨⟨j⟩, hj⟩ := hx
  exact ⟨j, hj⟩

theorem projectiveGradedSectionMap_eq_zero_iff_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J) (d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d) :
    projectiveGradedSectionMap n J d p = 0 ↔
      ∀ i : Fin (n + 1), ∃ k : ℕ, MvPolynomial.X i ^ k * p.val ∈ I := by
  obtain ⟨-, e, hfst, hsnd, hloc⟩ := hIJ
  let q := J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom
  let π := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom
  let G := (Scheme.Modules.pullback q).obj (projectiveDegreeTwist n d)
  let U := fun i : Fin (n + 1) => q ⁻¹ᵁ ProjSpace.standardOpen ℂ n i
  have hU (i : Fin (n + 1)) : U i ≤ π ⁻¹ᵁ ⊤ := fun _ _ => Set.mem_univ _
  let s : Γ(G, π ⁻¹ᵁ ⊤) := projectiveGradedSectionMap n J d p
  have hchart (i : Fin (n + 1)) :
      G.presheaf.map (homOfLE (hU i)).op s = 0 ↔
        ∃ k : ℕ, MvPolynomial.X i ^ k * p.val ∈ I := by
    exact (projectiveGradedSectionMap_chart_eq_zero_iff_aux n J e hfst hsnd d p i).trans
      (hloc i d p)
  have hs0 : projectiveGradedSectionMap n J d p = 0 ↔ s = 0 := Iff.rfl
  rw [hs0]
  constructor
  · intro h i
    refine (hchart i).mp ?_
    rw [h, map_zero]
  · intro h
    apply (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible G U
      (π ⁻¹ᵁ ⊤) hU (chart_preimage_cover n J)).1 s 0
    intro i
    rw [map_zero]
    exact (hchart i).mpr (h i)

end ProjectiveGradedSectionMapProofs

end HodgeLean.Foundations.Library.Hilbert
