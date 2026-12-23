module

public import HodgeLean.Ported.Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange

/-! # Unit scalings on the affine projective bundle -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite SymmetricAlgebra

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.GAGALineCompletionProjScaling

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

private theorem gradedMap_eq_mul_of_mem
    (f : M →ₛₗ[RingHom.id R] M) (c : R) (hf : ∀ x, f x = c • x)
    {n : ℕ} {a : SymmetricAlgebra R M} (ha : a ∈ grading R M n) :
    gradedMap (RingHom.id R) f a = (algebraMap R (SymmetricAlgebra R M) c) ^ n * a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [gradedMap_algebraMap, RingHom.id_apply, pow_zero, one_mul]
  | add x y i hx hy ihx ihy =>
    rw [map_add, ihx, ihy, mul_add]
  | mem_mul m hm i a ha ih =>
    obtain ⟨x, rfl⟩ := hm
    rw [map_mul, gradedMap_ι, hf, LinearMap.map_smul, Algebra.smul_def, ih, pow_succ']
    ac_rfl

private theorem resLE_eq_of_appLE_eq {X Y : Scheme.{u}} (f f' : X ⟶ Y)
    {U : Y.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ f' ⁻¹ᵁ U)
    (hApps : f.appLE U V h = f'.appLE U V h') :
    f.resLE U V h = f'.resLE U V h' := by
  let q := f.resLE U V h
  let q' := f'.resLE U V h'
  have hTop : q.appTop = q'.appTop :=
    (Scheme.Hom.resLE_app_top f h).trans <|
      (congrArg (fun m => U.topIso.hom ≫ m ≫ V.topIso.inv) hApps).trans
        (Scheme.Hom.resLE_app_top f' h').symm
  letI : IsAffine U := hU
  apply (cancel_mono U.toScheme.toSpecΓ).mp
  exact (Scheme.toSpecΓ_naturality q).trans <|
    (congrArg (fun m => V.toScheme.toSpecΓ ≫ Spec.map m) hTop).trans
      (Scheme.toSpecΓ_naturality q').symm

private theorem affineMap_eq_id_of_unit_on_chart
    (f : M →ₛₗ[RingHom.id R] M) (c : Rˣ) (hf : ∀ x, f x = (c : R) • x)
    (hspan : Submodule.span R (Set.range f) = ⊤) (x : M) :
    let 𝒰 := (affineProjectiveBundle.chartCover (R := R) (M := M)).openCover
    𝒰.f x ≫ affineProjectiveBundle.map (RingHom.id R) f hspan = 𝒰.f x ≫ 𝟙 _ := by
  let A := grading R M
  let g := gradedMap (RingHom.id R) f
  let k := irrelevant_le_map_gradedMap (RingHom.id R) f hspan
  let P := Proj A
  let C := algebraMap R (SymmetricAlgebra R M) (c : R)
  have hg {n : ℕ} {a : SymmetricAlgebra R M} (ha : a ∈ A n) :
      g a = C ^ n * a := gradedMap_eq_mul_of_mem f c hf ha
  have hC : IsUnit C := c.isUnit.map (algebraMap R (SymmetricAlgebra R M))
  let e := ι R M x
  have he : e ∈ A 1 := ι_mem_grading_one x
  let U := Proj.basicOpen A e
  let V := Proj.basicOpen A (g e)
  have hVU : V = U := by
    ext p
    change g e ∉ p.asHomogeneousIdeal ↔ e ∉ p.asHomogeneousIdeal
    rw [hg he, pow_one]
    have hprime : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
    have hnot : C ∉ p.asHomogeneousIdeal.toIdeal := fun hc =>
      hprime.ne_top ((Ideal.eq_top_iff_one _).mpr
        (p.asHomogeneousIdeal.toIdeal.mem_of_dvd hC.dvd hc))
    exact not_congr (hprime.mul_mem_left_iff hnot)
  have hle : V ≤ (𝟙 P : P ⟶ P) ⁻¹ᵁ U := by rw [hVU]; exact le_rfl
  have hpre : V ≤ Proj.map g k ⁻¹ᵁ U := le_rfl
  have hId : (𝟙 P : P ⟶ P).appLE U V hle =
      P.presheaf.map (homOfLE hVU.le).op := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact Category.id_comp _
  have hApps : (Proj.map g k).appLE U V hpre = (𝟙 P : P ⟶ P).appLE U V hle := by
    letI : IsIso (Proj.awayToSection A e) :=
      (Proj.basicOpenIsoAway A e he one_pos).isIso_hom
    apply (cancel_epi (Proj.awayToSection A e)).mp
    rw [Proj.awayToSection_comp_appLE g k he, hId]
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective A he z
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
    rw [Away.map_mk g e he]
    refine Subtype.ext (funext fun p => ?_)
    apply HomogeneousLocalization.val_injective
    change Localization.mk (g a) ⟨(g e) ^ n, _⟩ = Localization.mk a ⟨e ^ n, _⟩
    have ha' : a ∈ A n := by simpa only [smul_eq_mul, mul_one] using ha
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul, hg ha', hg he, pow_one, mul_pow]
    ac_rfl
  have hRes := resLE_eq_of_appLE_eq (Proj.map g k) (𝟙 P : P ⟶ P)
    (Proj.isAffineOpen_basicOpen A e he one_pos) hpre hle hApps
  have hι : V.ι ≫ Proj.map g k = V.ι ≫ 𝟙 P := by
    calc
      _ = (Proj.map g k).resLE U V hpre ≫ U.ι :=
        (Scheme.Hom.resLE_comp_ι (Proj.map g k) hpre).symm
      _ = (𝟙 P : P ⟶ P).resLE U V hle ≫ U.ι := congrArg (fun m => m ≫ U.ι) hRes
      _ = _ := Scheme.Hom.resLE_comp_ι (𝟙 P : P ⟶ P) hle
  change Proj.awayι A e he one_pos ≫ Proj.map g k = Proj.awayι A e he one_pos ≫ 𝟙 P
  rw [Proj.awayι, Category.assoc, Category.assoc]
  congr 1
  simpa only [Scheme.homOfLE_ι_assoc] using
    congrArg (fun m => P.homOfLE hVU.ge ≫ m) hι

/-- Multiplication of the module by a unit induces the identity on its projective bundle. -/
theorem affineMap_eq_id_of_unit
    (f : M →ₛₗ[RingHom.id R] M) (c : Rˣ) (hf : ∀ x, f x = (c : R) • x)
    (hspan : Submodule.span R (Set.range f) = ⊤) :
    affineProjectiveBundle.map (RingHom.id R) f hspan = 𝟙 _ := by
  apply (affineProjectiveBundle.chartCover (R := R) (M := M)).openCover.hom_ext
  exact affineMap_eq_id_of_unit_on_chart f c hf hspan

#print axioms affineMap_eq_id_of_unit

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.GAGALineCompletionProjScaling
