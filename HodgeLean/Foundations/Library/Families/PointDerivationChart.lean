module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.ComplexPointTangent
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Point derivations are chart derivatives (H-mod U1, step (S_ℂ.d.1))

For a complex scheme `X` smooth of relative dimension `m`, a complex point `x` and an affine open
`W ∋ x`, every point derivation `δ` at `x` on `Γ(X, W)` (additive, zero on the constants, Leibniz
rule at `x`) is the derivative at `x`, read in the upstream chart `φ` at `x`, in some direction
`v : Fin m → ℂ` (`pointDerivation_eq_chartDerivative`).

Proof. Let `U` be the étale coordinate neighbourhood of `x` behind `φ`, with étale coordinate map
`ℂ[X₁, …, X_m] → Γ(U)`. Pick `W'`, a principal open of both `W` and `U` containing `x`
(Mathlib `exists_basicOpen_le_affine_inter`). A point derivation is a ring map into the dual numbers
`ℂ[ε]` lifting evaluation at `x` (`exists_dualNumberHom`); the one of `δ` extends from `Γ(W)` to its
localization `Γ(W')` (`IsLocalization.Away.lift`). Take `v` its values on the coordinates. The chart
derivative in direction `v` is another ring map `Γ(W') → ℂ[ε]`, equal to the first on the image of
`ℂ[X₁, …, X_m]` (on constants both are `c`, on `Xᵢ` both are `aᵢ(x) + vᵢ ε` by
`fderiv_restrictedCoordinate`) and modulo `ε`. As `ℂ[X₁, …, X_m] → Γ(W')` is formally unramified
(étale, then a localization), the two agree (`Algebra.FormallyUnramified.ext`), and restricting to
`Γ(W)` gives the claim. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

attribute [local instance] overSpecAlgebra

namespace HodgeLean.Foundations.Library.Families.PointDerivationChart

/-- **A point derivation is a ring map into the dual numbers.** For a complex point `p` of an open
`V` and an additive `δ : Γ(X, V) → ℂ` with the Leibniz rule at `p`, there is a ring map
`Γ(X, V) → ℂ[ε]` with first component evaluation at `p` and second component `δ`.
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, Exercise 2.8 (tangent vectors as maps from the
dual numbers; citation not checked against the text); Mathlib `TrivSqZeroExt`. -/
theorem exists_dualNumberHom {X : Over (Spec (CommRingCat.of ℂ))} {V : X.left.Opens}
    {p : ComplexPoint X} (hp : p ∈ Point.overOpen V) (δ : Γ(X.left, V) →+ ℂ)
    (hmul : ∀ a b, δ (a * b) = Point.evaluate V a p * δ b + Point.evaluate V b p * δ a) :
    ∃ ρ : Γ(X.left, V) →+* TrivSqZeroExt ℂ ℂ,
      ∀ a, (ρ a).fst = Point.evaluate V a p ∧ (ρ a).snd = δ a := by
  have hδ1 : δ 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, PointDerivationLift.evaluate_one hp, one_mul] at h
    calc δ 1 = (δ 1 + δ 1) - δ 1 := by ring
      _ = δ 1 - δ 1 := by rw [← h]
      _ = 0 := sub_self _
  let ρ : Γ(X.left, V) →+* TrivSqZeroExt ℂ ℂ :=
    { toFun := fun b ↦ TrivSqZeroExt.inl (Point.evaluate V b p) + TrivSqZeroExt.inr (δ b)
      map_one' := by
        ext
        · simp [PointDerivationLift.evaluate_one hp]
        · simp [hδ1]
      map_mul' := fun a b ↦ by
        ext
        · simp [PointDerivationLift.evaluate_mul hp]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, zero_add, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hmul]
          ring
      map_zero' := by
        ext
        · simp [PointDerivationLift.evaluate_zero hp]
        · simp
      map_add' := fun a b ↦ by
        ext
        · simp [PointDerivationLift.evaluate_add hp]
        · simp }
  exact ⟨ρ, fun a ↦ ⟨by simp [ρ], by simp [ρ]⟩⟩

/-- **Restricting a constant gives the constant.**
Source: Mathlib `Scheme.Hom.appLE_map`. -/
theorem map_appLE_const {X : Over (Spec (CommRingCat.of ℂ))} {V₁ V₂ : X.left.Opens}
    (h : V₂ ≤ V₁) (c : ℂ) :
    X.left.presheaf.map (homOfLE h).op
        (X.hom.appLE ⊤ V₁ (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) =
      X.hom.appLE ⊤ V₂ (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map X.hom (by simp) (homOfLE h).op) _

/-- **The ambient coordinate section is the étale coordinate.** On the coordinate neighbourhood,
the transported coordinate section `ambientCoordinateSection i` takes the values of the image of
`Xᵢ` under the étale coordinate map.
Source: HodgeConjecture `LocalEtaleCoordinates.ambientCoordinateSection`, `Point.evaluate_res`
(at `2ead713`); Mathlib `Scheme.Opens.ι_appIso`, `Scheme.Opens.topIso`. -/
theorem evaluate_ambientCoordinateSection {X : Over (Spec (CommRingCat.of ℂ))} {d : ℕ}
    [SmoothOfRelativeDimension d X.hom] {x₀ : X.left} (D : LocalEtaleCoordinates X d x₀)
    (i : Fin d) (z : ComplexPoint X) (hz : z ∈ Point.overOpen D.neighborhood) :
    Point.evaluate D.ambientCoordinateOpen (D.ambientCoordinateSection i) z =
      Point.evaluate D.neighborhood (D.coordinateAlgHom (MvPolynomial.X i)) z := by
  have hle : D.ambientCoordinateOpen ≤ D.neighborhood := D.neighborhood.ι_image_le ⊤
  have hz' : z ∈ Point.overOpen D.ambientCoordinateOpen := by
    show z.underlying ∈ D.neighborhood.ι ''ᵁ ⊤
    rw [Scheme.Opens.ι_image_top]
    exact hz
  rw [Point.evaluate_res hle _ z hz']
  congr 1
  show (D.neighborhood.ι.appIso ⊤).inv
      (D.neighborhood.topIso.inv (D.coordinateAlgHom (MvPolynomial.X i))) = _
  rw [Scheme.Opens.ι_appIso]
  rfl

/-- **Chart derivative of a restricted coordinate.** For an open `W' ∋ x` inside the coordinate
neighbourhood of the chart at `x`, the restriction to `W'` of the image of `Xᵢ` under the étale
coordinate map has chart derivative `v i` in direction `v`.
Source: HodgeConjecture `ComplexPoint.localChart_apply_component_eq_evaluate` (at `2ead713`);
Mathlib `hasFDerivAt_apply`. -/
theorem fderiv_restrictedCoordinate {X : Over (Spec (CommRingCat.of ℂ))} (m : ℕ)
    [SmoothOfRelativeDimension m X.hom] (x : ComplexPoint X) {W' : X.left.Opens}
    (hxW' : x ∈ Point.overOpen W')
    (hW'U : W' ≤ (ComplexPoint.localEtaleCoordinates X m x).neighborhood) (i : Fin m)
    (v : Fin m → ℂ) :
    fderiv ℂ (fun u ↦ Point.evaluate W' (X.left.presheaf.map (homOfLE hW'U).op
        ((ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.X i)))
        ((ComplexPoint.localChart X m x).symm u)) (ComplexPoint.localChart X m x x) v = v i := by
  have hs := ComplexPoint.mem_localChart_source X m x
  have ht := (ComplexPoint.localChart X m x).map_source hs
  have heq : (fun u ↦ Point.evaluate W' (X.left.presheaf.map (homOfLE hW'U).op
        ((ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.X i)))
        ((ComplexPoint.localChart X m x).symm u)) =ᶠ[𝓝 (ComplexPoint.localChart X m x x)]
      fun u ↦ u i := by
    filter_upwards [(ComplexPoint.localChart X m x).open_target.mem_nhds ht,
      ComplexPointTangent.eventually_symm_mem m x hxW'] with u hu hu'
    have hU : (ComplexPoint.localChart X m x).symm u ∈
        Point.overOpen (ComplexPoint.localEtaleCoordinates X m x).neighborhood := hW'U hu'
    rw [← Point.evaluate_res hW'U _ _ hu',
      ← evaluate_ambientCoordinateSection (ComplexPoint.localEtaleCoordinates X m x) i _ hU,
      ← ComplexPoint.localChart_apply_component_eq_evaluate X m x
        ((ComplexPoint.localChart X m x).symm u) ((ComplexPoint.localChart X m x).map_target hu) i,
      (ComplexPoint.localChart X m x).right_inv hu]
  rw [heq.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℂ) i (ComplexPoint.localChart X m x x)).fderiv]
  rfl

/-- **(S_ℂ.d.1) Point derivations are chart derivatives.** For a complex scheme `X` smooth of
relative dimension `m`, a complex point `x` and an affine open `W ∋ x`, every point derivation at `x`
on the sections over `W` is the derivative, read in the upstream chart at `x`, in some direction `v`.
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, Exercise 2.8 (tangent vectors as maps from the
dual numbers; citation not checked against the text); Grothendieck, EGA IV₄ (1967), Proposition
17.1.1 (uniqueness of infinitesimal lifts for formally unramified algebras; citation not checked
against the text); Mathlib `Algebra.FormallyUnramified.ext`, `IsLocalization.Away.lift`,
`exists_basicOpen_le_affine_inter`. -/
theorem pointDerivation_eq_chartDerivative {X : Over (Spec (CommRingCat.of ℂ))}
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (x : ComplexPoint X) (W : X.left.Opens)
    (hW : IsAffineOpen W) (hx : x ∈ Point.overOpen W) (δ : Γ(X.left, W) →+ ℂ)
    (hconst : ∀ c : ℂ,
      δ (X.hom.appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0)
    (hmul : ∀ a b, δ (a * b) = Point.evaluate W a x * δ b + Point.evaluate W b x * δ a) :
    ∃ v : Fin m → ℂ, ∀ g : Γ(X.left, W),
      fderiv ℂ (fun u ↦ Point.evaluate W g ((ComplexPoint.localChart X m x).symm u))
        (ComplexPoint.localChart X m x x) v = δ g := by
  -- a principal open `W'` of both `W` and the coordinate neighbourhood, containing `x`
  obtain ⟨g₀, f₀, hgf, hxg⟩ := exists_basicOpen_le_affine_inter
    (ComplexPoint.localEtaleCoordinates X m x).isAffine hW x.underlying
    ⟨(ComplexPoint.localEtaleCoordinates X m x).mem, hx⟩
  have hW'W : X.left.basicOpen f₀ ≤ W := X.left.basicOpen_le f₀
  have hW'U : X.left.basicOpen f₀ ≤ (ComplexPoint.localEtaleCoordinates X m x).neighborhood := by
    rw [← hgf]
    exact X.left.basicOpen_le g₀
  have hxW' : x ∈ Point.overOpen (X.left.basicOpen f₀) := by
    show x.underlying ∈ X.left.basicOpen f₀
    rw [← hgf]
    exact hxg
  -- the dual-number map of `δ`, extended to the localization `Γ(W')`
  obtain ⟨ρ, hρ⟩ := exists_dualNumberHom hx δ hmul
  let : Algebra Γ(X.left, W) Γ(X.left, X.left.basicOpen f₀) :=
    (X.left.presheaf.map (homOfLE hW'W).op).hom.toAlgebra
  have : IsLocalization.Away f₀ Γ(X.left, X.left.basicOpen f₀) :=
    hW.isLocalization_of_eq_basicOpen f₀ (homOfLE hW'W) rfl
  have hunit : IsUnit (ρ f₀) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, (hρ f₀).1, isUnit_iff_ne_zero]
    exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero f₀ x hx).mp hxW'
  let ρ' : Γ(X.left, X.left.basicOpen f₀) →+* TrivSqZeroExt ℂ ℂ :=
    IsLocalization.Away.lift (S := Γ(X.left, X.left.basicOpen f₀)) f₀ hunit
  have hρ' : ∀ a, ρ' (X.left.presheaf.map (homOfLE hW'W).op a) = ρ a :=
    fun a ↦ IsLocalization.Away.lift_eq (S := Γ(X.left, X.left.basicOpen f₀)) f₀ hunit a
  -- the direction: values of the extended derivation on the coordinates
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ℂ, ∀ i, (ρ' (X.left.presheaf.map (homOfLE hW'U).op
      ((ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.X i)))).snd =
        v i :=
    ⟨fun i ↦ (ρ' (X.left.presheaf.map (homOfLE hW'U).op
      ((ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.X i)))).snd,
      fun _ ↦ rfl⟩
  -- the chart derivative in direction `v` on `Γ(W')`, as a dual-number map
  obtain ⟨δv, hδv, hcv, hmv⟩ := ComplexPointTangent.chartDerivative_pointDerivation m x hxW' v
  obtain ⟨ρv, hρv⟩ := exists_dualNumberHom hxW' δv hmv
  -- both maps lift evaluation at `x`
  have hfst : ∀ b, (ρ' b).fst = (ρv b).fst := by
    have h : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp ρ' =
        (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp ρv := by
      refine IsLocalization.ringHom_ext (M := Submonoid.powers f₀) (RingHom.ext fun b ↦ ?_)
      show (ρ' (X.left.presheaf.map (homOfLE hW'W).op b)).fst =
        (ρv (X.left.presheaf.map (homOfLE hW'W).op b)).fst
      rw [hρ', (hρ b).1, (hρv _).1]
      exact Point.evaluate_res hW'W b x hxW'
    intro b
    exact RingHom.congr_fun h b
  -- the coordinate ring map `ℂ[X₁, …, X_m] → Γ(W')` is formally unramified
  have hcoord : (ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom.toRingHom.FormallyUnramified := by
    have he := (ComplexPoint.localEtaleCoordinates X m x).etale
    let := (ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin m) ℂ)
        Γ(X.left, (ComplexPoint.localEtaleCoordinates X m x).neighborhood) := he
    have hfu : Algebra.FormallyUnramified (MvPolynomial (Fin m) ℂ)
        Γ(X.left, (ComplexPoint.localEtaleCoordinates X m x).neighborhood) := inferInstance
    exact hfu
  have hres : (X.left.presheaf.map (homOfLE hW'U).op).hom.FormallyUnramified := by
    let : Algebra Γ(X.left, (ComplexPoint.localEtaleCoordinates X m x).neighborhood)
        Γ(X.left, X.left.basicOpen f₀) := (X.left.presheaf.map (homOfLE hW'U).op).hom.toAlgebra
    have : IsLocalization.Away g₀ Γ(X.left, X.left.basicOpen f₀) :=
      (ComplexPoint.localEtaleCoordinates X m x).isAffine.isLocalization_of_eq_basicOpen g₀
        (homOfLE hW'U) hgf.symm
    exact RingHom.FormallyUnramified.holdsForLocalizationAway Γ(X.left, X.left.basicOpen f₀) g₀
  let ψ : MvPolynomial (Fin m) ℂ →+* Γ(X.left, X.left.basicOpen f₀) :=
    (X.left.presheaf.map (homOfLE hW'U).op).hom.comp
      (ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom.toRingHom
  have hψ : ψ.FormallyUnramified := hcoord.comp hres
  -- the two maps agree on the image of `ℂ[X₁, …, X_m]`
  have hψC : ∀ c : ℂ, ψ (MvPolynomial.C c) =
      X.hom.appLE ⊤ (X.left.basicOpen f₀) (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) := by
    intro c
    have h1 : (ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.C c) =
        X.hom.appLE ⊤ (ComplexPoint.localEtaleCoordinates X m x).neighborhood (by simp)
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom.commutes c
    show X.left.presheaf.map (homOfLE hW'U).op
        ((ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.C c)) = _
    rw [h1]
    exact map_appLE_const hW'U c
  have hcomm : ρ'.comp ψ = ρv.comp ψ := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · show ρ' (ψ (MvPolynomial.C c)) = ρv (ψ (MvPolynomial.C c))
      have hL : (ρ' (ψ (MvPolynomial.C c))).snd = 0 := by
        rw [hψC, ← map_appLE_const hW'W c, hρ', (hρ _).2, hconst c]
      have hR : (ρv (ψ (MvPolynomial.C c))).snd = 0 := by
        rw [hψC, (hρv _).2, hcv c]
      exact TrivSqZeroExt.ext (hfst _) (hL.trans hR.symm)
    · show ρ' (X.left.presheaf.map (homOfLE hW'U).op
          ((ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.X i))) =
        ρv (X.left.presheaf.map (homOfLE hW'U).op
          ((ComplexPoint.localEtaleCoordinates X m x).coordinateAlgHom (MvPolynomial.X i)))
      refine TrivSqZeroExt.ext (hfst _) ?_
      rw [hv i, (hρv _).2, hδv, fderiv_restrictedCoordinate m x hxW' hW'U i v]
  -- uniqueness of infinitesimal lifts
  let : Algebra (MvPolynomial (Fin m) ℂ) Γ(X.left, X.left.basicOpen f₀) := ψ.toAlgebra
  have : Algebra.FormallyUnramified (MvPolynomial (Fin m) ℂ) Γ(X.left, X.left.basicOpen f₀) := hψ
  let : Algebra (MvPolynomial (Fin m) ℂ) (TrivSqZeroExt ℂ ℂ) := (ρv.comp ψ).toAlgebra
  let g₁ : Γ(X.left, X.left.basicOpen f₀) →ₐ[MvPolynomial (Fin m) ℂ] TrivSqZeroExt ℂ ℂ :=
    AlgHom.mk ρ' (fun r ↦ RingHom.congr_fun hcomm r)
  let g₂ : Γ(X.left, X.left.basicOpen f₀) →ₐ[MvPolynomial (Fin m) ℂ] TrivSqZeroExt ℂ ℂ :=
    AlgHom.mk ρv (fun _ ↦ rfl)
  have hI : IsNilpotent (TrivSqZeroExt.kerIdeal ℂ ℂ) := ⟨2, TrivSqZeroExt.kerIdeal_sq ℂ ℂ⟩
  have h12 : g₁ = g₂ := Algebra.FormallyUnramified.ext (TrivSqZeroExt.kerIdeal ℂ ℂ) hI
    (fun b ↦ by
      rw [Ideal.Quotient.eq, TrivSqZeroExt.kerIdeal, RingHom.mem_ker, TrivSqZeroExt.fstHom_apply,
        TrivSqZeroExt.fst_sub, sub_eq_zero]
      exact hfst b)
  -- restrict to `Γ(W)`
  refine ⟨v, fun g ↦ ?_⟩
  have hg : (ρ' (X.left.presheaf.map (homOfLE hW'W).op g)).snd =
      (ρv (X.left.presheaf.map (homOfLE hW'W).op g)).snd :=
    congrArg (fun φ : Γ(X.left, X.left.basicOpen f₀) →ₐ[MvPolynomial (Fin m) ℂ]
      TrivSqZeroExt ℂ ℂ ↦ (φ (X.left.presheaf.map (homOfLE hW'W).op g)).snd) h12
  have h1 : (ρ' (X.left.presheaf.map (homOfLE hW'W).op g)).snd = δ g := by
    rw [hρ', (hρ g).2]
  have h2 : (ρv (X.left.presheaf.map (homOfLE hW'W).op g)).snd =
      fderiv ℂ (fun u ↦ Point.evaluate (X.left.basicOpen f₀)
        (X.left.presheaf.map (homOfLE hW'W).op g) ((ComplexPoint.localChart X m x).symm u))
        (ComplexPoint.localChart X m x x) v := by
    rw [(hρv _).2, hδv]
  have h3 : (fun u ↦ Point.evaluate (X.left.basicOpen f₀)
      (X.left.presheaf.map (homOfLE hW'W).op g) ((ComplexPoint.localChart X m x).symm u))
        =ᶠ[𝓝 (ComplexPoint.localChart X m x x)]
      fun u ↦ Point.evaluate W g ((ComplexPoint.localChart X m x).symm u) := by
    filter_upwards [ComplexPointTangent.eventually_symm_mem m x hxW'] with u hu
    exact (Point.evaluate_res hW'W g _ hu).symm
  rw [← h3.fderiv_eq (𝕜 := ℂ)]
  exact h2.symm.trans (hg.symm.trans h1)

end HodgeLean.Foundations.Library.Families.PointDerivationChart

#print axioms HodgeLean.Foundations.Library.Families.PointDerivationChart.exists_dualNumberHom
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationChart.map_appLE_const
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationChart.evaluate_ambientCoordinateSection
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationChart.fderiv_restrictedCoordinate
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationChart.pointDerivation_eq_chartDerivative
