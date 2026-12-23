module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoupledTailDefs

/-! # Transport properties of the factor action (h46 unit HF-4.1)

Generic consequences of `factorAction_intertwines`: injectivity of the projection pullback,
commutation with intertwined operators, intertwining along the inclusion pullback and equality of
restricted determinants. None of them unfolds the choice in `factorAction`. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail

/-- The inclusion pullback after the projection pullback is multiplication by the degree.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§1.2–1.3, functoriality
of H¹ (citation not checked against the text); `normalizedProjection_one`. -/
theorem factorAction_inc_comp_proj {A J : AbelianQuotient.Variety}
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree) :
    (homPullback inc.hom 1).baseChange ℂ ∘ₗ (homPullback proj.hom 1).baseChange ℂ =
      (degree : ℂ) • LinearMap.id := by
  rw [← LinearMap.baseChange_comp, ← spec_homPullback_comp, hret]
  simpa only [Category.id_comp, spec_homPullback_id, LinearMap.baseChange_id] using
    normalizedProjection_one A A (𝟙 A.X) degree

/-- HF-4.1(a): the projection pullback of a retracted factor is injective.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5,
§4 Proposition 4.6, Step 2 (checked against source); `normalizedProjection_one`. -/
theorem factorAction_pullback_injective {A J : AbelianQuotient.Variety}
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree) :
    Function.Injective ((homPullback proj.hom 1).baseChange ℂ) := by
  intro x y hxy
  have hd : (degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hx := LinearMap.congr_fun (factorAction_inc_comp_proj inc proj degree hret) x
  have hy := LinearMap.congr_fun (factorAction_inc_comp_proj inc proj degree hret) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx hy
  rw [hxy, hy] at hx
  exact (smul_right_injective _ hd hx).symm

/-- HF-4.1(b): the factor action commutes with every operator intertwined with one that `u`
commutes with.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5,
§4 Proposition 4.6, Step 2 (checked against source). -/
theorem factorAction_commute_of_intertwine {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree)
    (TJ : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1)) (TA : Module.End ℂ (ℂ ⊗[ℚ] HQ A.X 1))
    (hT : (homPullback proj.hom 1).baseChange ℂ ∘ₗ TA =
      TJ ∘ₗ (homPullback proj.hom 1).baseChange ℂ)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1)} (hu : u ∈ g32p_lefschetz J.X pol)
    (huT : u ∘ₗ TJ = TJ ∘ₗ u) :
    factorAction pol inc proj degree hpos hret u ∘ₗ TA =
      TA ∘ₗ factorAction pol inc proj degree hpos hret u := by
  have hint := factorAction_intertwines pol inc proj degree hpos hret u hu
  apply LinearMap.ext
  intro v
  apply factorAction_pullback_injective inc proj degree hpos hret
  have h1 := LinearMap.congr_fun hint (TA v)
  have h2 := LinearMap.congr_fun hint v
  have h3 := LinearMap.congr_fun hT v
  have h4 := LinearMap.congr_fun hT (factorAction pol inc proj degree hpos hret u v)
  have h5 := LinearMap.congr_fun huT ((homPullback proj.hom 1).baseChange ℂ v)
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4 h5 ⊢
  rw [← h1, h3, h5, h2, h4]

/-- HF-4.1(c): the inclusion pullback intertwines `u` with the factor action.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5,
§4 Proposition 4.6, Step 2 (checked against source). -/
theorem factorAction_inc_intertwine {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1)} (hu : u ∈ g32p_lefschetz J.X pol) :
    (homPullback inc.hom 1).baseChange ℂ ∘ₗ u =
      factorAction pol inc proj degree hpos hret u ∘ₗ (homPullback inc.hom 1).baseChange ℂ := by
  have hint := factorAction_intertwines pol inc proj degree hpos hret u hu
  have hcomm := hu.2.1 (proj.hom ≫ inc.hom) (by infer_instance)
  rw [spec_homPullback_comp, LinearMap.baseChange_comp] at hcomm
  apply LinearMap.ext
  intro x
  apply factorAction_pullback_injective inc proj degree hpos hret
  have h1 := LinearMap.congr_fun hint ((homPullback inc.hom 1).baseChange ℂ x)
  have h2 := LinearMap.congr_fun hcomm x
  simp only [LinearMap.comp_apply] at h1 h2 ⊢
  rw [← h1, h2]

/-- The projection pullback carries a factor-action-stable subspace to a `u`-stable one.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5,
§4 Proposition 4.6, Step 2 (checked against source). -/
theorem factorAction_map_mapsTo {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1)} (hu : u ∈ g32p_lefschetz J.X pol)
    (S : Submodule ℂ (ℂ ⊗[ℚ] HQ A.X 1))
    (hS : ∀ x ∈ S, factorAction pol inc proj degree hpos hret u x ∈ S) :
    ∀ y ∈ S.map ((homPullback proj.hom 1).baseChange ℂ),
      u y ∈ S.map ((homPullback proj.hom 1).baseChange ℂ) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨factorAction pol inc proj degree hpos hret u x, hS x hx, ?_⟩
  exact (LinearMap.congr_fun (factorAction_intertwines pol inc proj degree hpos hret u hu) x).symm

/-- HF-4.1(d): the determinant of the factor action on a stable subspace `S` equals that of `u`
on the image of `S` under the projection pullback.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5,
§4 Proposition 4.6, Step 2 (checked against source); Mathlib `LinearMap.det_conj`. -/
theorem factorAction_det_restrict {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1)} (hu : u ∈ g32p_lefschetz J.X pol)
    (S : Submodule ℂ (ℂ ⊗[ℚ] HQ A.X 1))
    (hS : ∀ x ∈ S, factorAction pol inc proj degree hpos hret u x ∈ S)
    (hpS : ∀ y ∈ S.map ((homPullback proj.hom 1).baseChange ℂ),
      u y ∈ S.map ((homPullback proj.hom 1).baseChange ℂ)) :
    LinearMap.det ((factorAction pol inc proj degree hpos hret u).restrict hS) =
      LinearMap.det (u.restrict hpS) := by
  let e : S ≃ₗ[ℂ] S.map ((homPullback proj.hom 1).baseChange ℂ) :=
    Submodule.equivMapOfInjective _ (factorAction_pullback_injective inc proj degree hpos hret) S
  have hconj : u.restrict hpS =
      (e : S →ₗ[ℂ] _) ∘ₗ (factorAction pol inc proj degree hpos hret u).restrict hS ∘ₗ
        (e.symm : _ →ₗ[ℂ] S) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.coe_restrict_apply]
    exact LinearMap.congr_fun (factorAction_intertwines pol inc proj degree hpos hret u hu) x
  rw [hconj, LinearMap.det_conj]

#print axioms factorAction_inc_comp_proj
#print axioms factorAction_pullback_injective
#print axioms factorAction_commute_of_intertwine
#print axioms factorAction_inc_intertwine
#print axioms factorAction_map_mapsTo
#print axioms factorAction_det_restrict

end HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail
