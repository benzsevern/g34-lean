module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ScaledProjectorDefs
public import HodgeLean.Foundations.Program.G34Native.SaturatedProjector

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.AbelianQuotient

private theorem projector_pow_isMonHom {A : Variety} (f : Hom A A) (n : ℕ) :
    IsMonHom (f.hom ^ (n : ℤ)) := by
  rw [zpow_natCast]
  induction n with
  | zero =>
    rw [pow_zero]
    exact AbelianEnd.isMonHom_one
  | succ n ih =>
    rw [pow_succ]
    letI := ih
    exact AbelianEnd.isMonHom_mul _ _

theorem hom_square_of_lattice_square_aux
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l) :
    f.hom ≫ f.hom = f.hom ^ (N : ℤ) := by
  have hcoh : homPullback (f.hom ≫ f.hom) 1 =
      homPullback (f.hom ^ (N : ℤ)) 1 := by
    rw [spec_homPullback_comp, spec_homPullback_zpow, Int.cast_natCast]
    apply linearMap_ext_abelianPeriod A.X
    intro x l
    obtain ⟨e, he⟩ := spec_abelianPeriod_equiv A.X
    rw [LinearMap.comp_apply, hφ, hφ, hsq]
    rw [LinearMap.smul_apply, map_smul, Pi.smul_apply, hφ]
    change abelianPeriod A.X x (N • φ l) = (N : ℚ) * abelianPeriod A.X x (φ l)
    simp only [← he, map_nsmul, nsmul_eq_mul]
  let a : AbelianEnd A.X := ⟨f.hom ≫ f.hom, inferInstance⟩
  let b : AbelianEnd A.X := ⟨f.hom ^ (N : ℤ), projector_pow_isMonHom f N⟩
  have ha : abelianEndAction A.X a = abelianEndAction A.X b := hcoh
  exact congrArg AbelianEnd.hom (spec_abelianEndAction_injective A.X ha)

private theorem projector_factor_comp {A : Variety} (f : Hom A A) :
    (projectorImageFactor f).hom ≫ (imageSubvariety f).inclusion.hom = f.hom := by
  apply Over.OverMorphism.ext
  exact Scheme.Hom.toImage_imageι f.hom.left

private theorem projector_factor_surjective {A : Variety} (f : Hom A A) :
    Function.Surjective (Point.map (projectorImageFactor f).hom) :=
  (Classical.choose_spec (canonical_image_abelian f)).2.2.2.2.2.2

private theorem projector_hom_ext {A B : Variety} {f g : Hom A B}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

set_option maxRecDepth 2000 in
theorem projector_image_retraction_addition_aux
    {A : Variety} (f : Hom A A) (N : ℕ) (hN : 0 < N)
    (hsq : f.hom ≫ f.hom = f.hom ^ (N : ℤ)) :
    let S := imageSubvariety f
    S.inclusion.hom ≫ (projectorImageFactor f).hom = (multiplication S.B N).hom ∧
      ccm2_IsogenyOnPoints (additionMap S (imageSubvariety (projectorDifference f N))) := by
  let S := imageSubvariety f
  let r := projectorImageFactor f
  have hri : r.hom ≫ S.inclusion.hom = f.hom := projector_factor_comp f
  letI : Mono S.inclusion.hom := Over.mono_of_mono_left S.inclusion.hom
  have hc : r.hom ≫ (S.inclusion.hom ≫ r.hom) = r.hom ≫ (multiplication S.B N).hom := by
    apply (cancel_mono S.inclusion.hom).mp
    calc
      (r.hom ≫ (S.inclusion.hom ≫ r.hom)) ≫ S.inclusion.hom =
          f.hom ≫ f.hom := by rw [← Category.assoc r.hom S.inclusion.hom, Category.assoc, hri]
      _ = f.hom ^ (N : ℤ) := hsq
      _ = (r.hom ≫ (multiplication S.B N).hom) ≫ S.inclusion.hom := by
        rw [multiplication_nat_hom, GrpObj.comp_zpow, Category.comp_id, GrpObj.zpow_comp, hri]
  have hr : S.inclusion.hom ≫ r.hom = (multiplication S.B N).hom := by
    apply abq_over_hom_ext_of_point_map
    funext t
    obtain ⟨a, ha⟩ := projector_factor_surjective f t
    change a ≫ r.hom = t at ha
    change t ≫ (S.inclusion.hom ≫ r.hom) = t ≫ (multiplication S.B N).hom
    rw [← ha, Category.assoc, hc, ← Category.assoc]
  have he : projectorDifference f N = complementMap S N r := by
    apply projector_hom_ext
    change (multiplication A N).hom / f.hom = (multiplication A N).hom /
      (r.hom ≫ S.inclusion.hom)
    rw [hri]
  refine ⟨hr, ?_⟩
  rw [he]
  let g := complementMap S N r
  exact addition_isogeny_of_retraction S (imageSubvariety g) N hN r hr
    (projectorImageFactor g).hom (projector_factor_comp g)
    (complement_image_comp_retraction S N r hr)

private abbrev Tangent (A : Variety) := Fin (dim A.X.left) → ℂ

private abbrev expPoint (A : Variety) (v : Tangent A) : ComplexPoint A.X :=
  Additive.toMul (complexExponential A.X (dim A.X.left) v)

private theorem expPoint_eq_one {A : Variety} (v : Tangent A) :
    expPoint A v = 1 ↔ v ∈ abelianPeriodLattice A.X := Iff.rfl

set_option maxRecDepth 3000 in
private theorem projector_image_period_range {A : Variety} (f : Hom A A) :
    let S := imageSubvariety f
    ∃ (F : Tangent A →ₗ[ℂ] Tangent A)
      (i : abelianPeriodLattice S.B.X →+ abelianPeriodLattice A.X),
      (∀ v, expPoint A (F v) = Point.map f.hom (expPoint A v)) ∧
      (∀ x l, abelianPeriod S.B.X (homPullback S.inclusion.hom 1 x) l =
        abelianPeriod A.X x (i l)) ∧
      Set.range i = {l : abelianPeriodLattice A.X | (l : Tangent A) ∈ LinearMap.range F} := by
  let S := imageSubvariety f
  let p := projectorImageFactor f
  obtain ⟨I, hI⟩ := spec_abelianHom_analyticRepresentation S.inclusion.hom
  obtain ⟨P, hP⟩ := spec_abelianHom_analyticRepresentation p.hom
  obtain ⟨i, hi⟩ := spec_homPullback_period S.inclusion.hom
  have hPs := abq_analyticRepresentation_surjective A S.B p.hom
    (projector_factor_surjective f) P hP
  letI : Mono S.inclusion.hom := Over.mono_of_mono_left S.inclusion.hom
  refine ⟨I.comp P, i, ?_, hi, ?_⟩
  · intro v
    change expPoint A (I (P v)) = Point.map f.hom (expPoint A v)
    refine (hI (P v)).trans ((congrArg (Point.map S.inclusion.hom) (hP v)).trans ?_)
    change (expPoint A v ≫ (projectorImageFactor f).hom) ≫ S.inclusion.hom =
      expPoint A v ≫ f.hom
    rw [Category.assoc, projector_factor_comp f]
  ext l
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨v, hv⟩ := hPs (m : Tangent S.B)
    exact ⟨v, (congrArg I hv).trans
      (analytic_lattice_map_eq S.inclusion I hI i hi m)⟩
  · rintro ⟨v, hv⟩
    change I (P v) = (l : Tangent A) at hv
    have hw : P v ∈ abelianPeriodLattice S.B.X := by
      apply (expPoint_eq_one (P v)).mp
      apply (cancel_mono S.inclusion.hom).mp
      change Point.map S.inclusion.hom (expPoint S.B (P v)) = 1 ≫ S.inclusion.hom
      have hl : expPoint A (l : Tangent A) = 1 := (expPoint_eq_one (l : Tangent A)).mpr l.2
      exact (hI (P v)).symm.trans
        ((congrArg (expPoint A) hv).trans (hl.trans (MonObj.one_comp _).symm))
    refine ⟨⟨P v, hw⟩, Subtype.ext ?_⟩
    exact (analytic_lattice_map_eq S.inclusion I hI i hi ⟨P v, hw⟩).symm.trans hv

private theorem tangent_ext_on_periods {A : Variety}
    {F G : Tangent A →ₗ[ℂ] Tangent A}
    (h : ∀ l : abelianPeriodLattice A.X, F l = G l) : F = G := by
  have he : F.restrictScalars ℝ = G.restrictScalars ℝ := by
    apply (abelianRealBasis A.X).ext
    intro j
    change F (abelianRealBasis A.X j) = G (abelianRealBasis A.X j)
    rw [abelianRealBasis_apply]
    exact h (abelianLatticeBasis A.X j)
  exact LinearMap.ext fun v => DFunLike.congr_fun he v

set_option maxRecDepth 3000 in
theorem projector_image_inclusion_periods_aux
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l)
    (hN : 0 < N) :
    let S := imageSubvariety f
    let T := imageSubvariety (projectorDifference f N)
    (∃ i : abelianPeriodLattice S.B.X →+ abelianPeriodLattice A.X,
      (∀ x l, abelianPeriod S.B.X (homPullback S.inclusion.hom 1 x) l =
        abelianPeriod A.X x (i l)) ∧
      Set.range i = {l | φ l = N • l}) ∧
    (∃ i : abelianPeriodLattice T.B.X →+ abelianPeriodLattice A.X,
      (∀ x l, abelianPeriod T.B.X (homPullback T.inclusion.hom 1 x) l =
        abelianPeriod A.X x (i l)) ∧
      Set.range i = {l | φ l = 0}) := by
  obtain ⟨F, i, hF, hi, hri⟩ := projector_image_period_range f
  let g := projectorDifference f N
  obtain ⟨G, j, hG, hj, hrj⟩ := projector_image_period_range g
  have hFφ := analytic_lattice_map_eq f F hF φ hφ
  have hFF : F.comp F = (N : ℂ) • F := by
    apply tangent_ext_on_periods (A := A)
    intro l
    change F (F l) = (N : ℂ) • F l
    rw [hFφ l, hFφ (φ l), hsq l, Nat.cast_smul_eq_nsmul] <;> rfl
  have hGdiff : G = (N : ℂ) • LinearMap.id - F := by
    let ψ := N • (AddMonoidHom.id (abelianPeriodLattice A.X)) - φ
    have hψ : ∀ x l, abelianPeriod A.X (homPullback g.hom 1 x) l =
        abelianPeriod A.X x (ψ l) := by
      intro x l
      have hd : homPullback g.hom 1 =
          (N : ℚ) • LinearMap.id - homPullback f.hom 1 := by
        have hm := spec_homPullback_mul g.hom f.hom
        change homPullback (((multiplication A N).hom / f.hom) * f.hom) 1 =
          homPullback g.hom 1 + homPullback f.hom 1 at hm
        rw [div_mul_cancel, multiplication_nat_hom, spec_homPullback_zpow, Int.cast_natCast,
          spec_homPullback_id] at hm
        exact eq_sub_of_add_eq hm.symm
      obtain ⟨e, he⟩ := spec_abelianPeriod_equiv A.X
      rw [hd]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hφ]
      change (N : ℚ) * abelianPeriod A.X x l - abelianPeriod A.X x (φ l) =
        abelianPeriod A.X x (N • l - φ l)
      simp only [← he, map_sub, map_nsmul, nsmul_eq_mul]
    apply tangent_ext_on_periods (A := A)
    intro l
    rw [analytic_lattice_map_eq g G hG ψ hψ l]
    change ((N • l - φ l : abelianPeriodLattice A.X) : Tangent A) =
      (N : ℂ) • (l : Tangent A) - F l
    rw [hFφ l, Nat.cast_smul_eq_nsmul] <;> rfl
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hscale (v : Tangent A) : F (F v) = (N : ℂ) • F v :=
    DFunLike.congr_fun hFF v
  have hdiff (v : Tangent A) : G v = (N : ℂ) • v - F v :=
    DFunLike.congr_fun hGdiff v
  refine ⟨⟨i, hi, hri.trans ?_⟩, ⟨j, hj, hrj.trans ?_⟩⟩
  · ext l
    change (∃ v, F v = (l : Tangent A)) ↔ φ l = N • l
    have heq : φ l = N • l ↔ F l = (N : ℂ) • (l : Tangent A) := by
      rw [hFφ l, Nat.cast_smul_eq_nsmul]
      exact Subtype.coe_inj.symm
    rw [heq]
    constructor
    · rintro ⟨v, hv⟩
      rw [← hv, hscale]
    · intro hl
      refine ⟨(N : ℂ)⁻¹ • (l : Tangent A), ?_⟩
      rw [map_smul, hl, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  · ext l
    change (∃ v, G v = (l : Tangent A)) ↔ φ l = 0
    have heq : φ l = 0 ↔ F l = 0 := by
      rw [hFφ l]
      exact Subtype.coe_inj.symm
    rw [heq]
    constructor
    · rintro ⟨v, hv⟩
      rw [← hv, hdiff, map_sub, map_smul, hscale, sub_self]
    · intro hl
      refine ⟨(N : ℂ)⁻¹ • (l : Tangent A), ?_⟩
      rw [hdiff, map_smul, hl, smul_zero, sub_zero, smul_smul,
        mul_inv_cancel₀ hN0, one_smul]

end HodgeLean.Foundations.AbelianQuotient
