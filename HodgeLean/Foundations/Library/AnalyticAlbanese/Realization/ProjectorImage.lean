module

public import HodgeLean.Foundations.AbelianQuotient.Basic
public import HodgeLean.Foundations.Library.AnalyticAlbanese.Realization.Algebraization

@[expose] public section

/-! # Images of scaled rational projectors
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open scoped CategoryTheory.MonObj
namespace HodgeLean.Foundations.AnalyticAlbanese.Realization

variable (X : Over (Spec ↧ℂ)) [GrpObj X]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

theorem scaled_projector_relation (P : Module.End ℚ (HQ X 1)) (hP : P.comp P = P)
    (f : X ⟶ X) [IsMonHom f] (N : ℕ)
    (hf : homPullback f 1 = (N : ℚ) • P) :
    f ≫ f = f ^ N := by
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  have hm : IsMonHom (f ^ N) := by
    clear hf hP P
    induction N with
    | zero => rw [pow_zero, Hom.one_def]; infer_instance
    | succ n hn =>
      letI := hn
      rw [pow_succ, Hom.mul_def]
      infer_instance
  have h : (⟨f ≫ f, inferInstance⟩ : AbelianEnd X) = ⟨f ^ N, hm⟩ := by
    apply spec_abelianEndAction_injective X
    change homPullback (f ≫ f) 1 = homPullback (f ^ N) 1
    rw [← zpow_natCast, spec_homPullback_zpow, spec_homPullback_comp, hf]
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hP]
    simp only [Int.cast_natCast]
  exact congrArg AbelianEnd.hom h

theorem scaled_projector_image (P : Module.End ℚ (HQ X 1)) (hP : P.comp P = P)
    (hrank : Module.finrank ℚ P.range = 2)
    (f : X ⟶ X) [IsMonHom f] (N : ℕ) (hN : 0 < N)
    (hf : homPullback f 1 = (N : ℚ) • P) :
    ∃ (Z : Over (Spec ↧ℂ)) (gZ : GrpObj Z)
      (hInt : IsIntegral Z.left) (hSm : Smooth Z.hom) (hPr : IsProjective Z.hom),
      letI := gZ
      letI := hInt
      letI := hSm
      letI := hPr
      ∃ (i : Z ⟶ X) (p : X ⟶ Z) (N : ℕ),
        dim Z.left = 1 ∧ 0 < N ∧ IsMonHom i ∧ IsMonHom p ∧
        IsClosedImmersion i.left ∧ i ≫ p = (𝟙 Z) ^ N ∧
        homPullback (p ≫ i) 1 = (N : ℚ) • P := by
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  let V : AbelianQuotient.Variety :=
    ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  let F : AbelianQuotient.Hom V V := ⟨f, inferInstance⟩
  obtain ⟨gZ, hZ⟩ := AbelianQuotient.connected_image F
  let Z := AbelianQuotient.imageModel F
  letI : GrpObj Z := gZ
  obtain ⟨hcomm, hint, hsm, hpr, hpm, him, hs⟩ := hZ
  letI : IsCommMonObj Z := hcomm
  letI : IsIntegral Z.left := hint
  letI : Smooth Z.hom := hsm
  letI : IsProjective Z.hom := hpr
  let i : Z ⟶ X := AbelianQuotient.imageInclusion F
  let p : X ⟶ Z := AbelianQuotient.imageFactor F
  letI : IsMonHom i := him
  letI : IsMonHom p := hpm
  have hi : IsClosedImmersion i.left := by
    change IsClosedImmersion f.left.imageι
    infer_instance
  letI := hi
  letI : Mono i := Over.mono_of_mono_left i
  have hfac : p ≫ i = f := by
    apply Over.OverMorphism.ext
    exact Scheme.Hom.toImage_imageι f.left
  have he (x : ComplexPoint X) : Point.map i (Point.map p x) = Point.map f x := by
    change x ≫ p ≫ i = x ≫ f
    rw [hfac]
  have hrel := scaled_projector_relation X P hP f N hf
  have hh (x : ComplexPoint X) : Point.map f (Point.map f x) = (Point.map f x)^N := by
    change (x ≫ f) ≫ f = (x ≫ f)^N
    rw [Category.assoc, hrel, MonObj.comp_pow]
  have hpi : i ≫ p = (𝟙 Z)^N := by
    apply (faithful_group_reflection_aux Z Z).1
    funext z
    obtain ⟨x, hx⟩ := hs z
    apply ComplexPoint.map_injective_of_mono i
    calc
      Point.map i (Point.map (i ≫ p) z) = Point.map f (Point.map i z) := by
        rw [Point.map_comp_apply]
        exact he (Point.map i z)
      _ = Point.map f (Point.map f x) := by rw [← he x, hx]
      _ = (Point.map f x)^N := hh x
      _ = (Point.map i z)^N := by rw [← he x, hx]
      _ = Point.map i (Point.map ((𝟙 Z)^N) z) := by
        change (z ≫ i)^N = (z ≫ (𝟙 Z)^N) ≫ i
        rw [MonObj.comp_pow, Category.comp_id, MonObj.pow_comp]
  have hc : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  let u := homPullback p 1
  let v := homPullback i 1
  have hvu : v.comp u = (N : ℚ) • LinearMap.id := by
    change (homPullback i 1).comp (homPullback p 1) = _
    rw [← spec_homPullback_comp, hpi, ← zpow_natCast, spec_homPullback_zpow,
      spec_homPullback_id, Int.cast_natCast]
  have hu : Function.Injective u := by
    intro a b hab
    have h := congrArg v hab
    change (v.comp u) a = (v.comp u) b at h
    rw [hvu] at h
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_right_inj hc] using h
  have hv : Function.Surjective v := by
    intro a
    refine ⟨(N : ℚ)⁻¹ • u a, ?_⟩
    rw [map_smul]
    change (N : ℚ)⁻¹ • (v.comp u) a = a
    rw [hvu, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hr : u.range = P.range := by
    rw [← LinearMap.range_comp_of_range_eq_top u (LinearMap.range_eq_top.mpr hv)]
    change LinearMap.range ((homPullback p 1).comp (homPullback i 1)) = _
    rw [← spec_homPullback_comp, hfac, hf, LinearMap.range_smul _ _ hc]
  have hd : dim Z.left = 1 := by
    have hdim := LinearMap.finrank_range_of_inj hu
    rw [hr, hrank, finrank_HQ_abelian, Nat.choose_one_right] at hdim
    omega
  exact ⟨Z, gZ, hint, hsm, hpr, i, p, N, hd, hN, him, hpm, hi, hpi,
    by rw [hfac]; exact hf⟩

end HodgeLean.Foundations.AnalyticAlbanese.Realization
