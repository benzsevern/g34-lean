module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.CyclotomicNumerator
import HodgeLean.Foundations.Program.PrymSelectedRealizationIntegralProjectorInterfaces

/-!
# Deck maps of the subgroup commute with the cyclotomic numerator on rational H¹

For any Galois cover `D` with group `G`, any subgroup `H`, any character `χ` of `H` and any
`g ∈ H`, the pullback of the chosen algebraic deck map of `g` commutes with the pullback of
`D.cyclotomicNumerator H χ` on rational `H¹`. Two supporting lemmas are stated here as well:
the cyclotomic coefficient of `χ` is invariant under conjugation by an element of `H`
(`cyclotomicCoefficient_conj`), and every complex character of a finite group takes a primitive
root of unity of its own order at some element (`exists_primitive_value`). Claimed: the
commutation for every cover, subgroup, character and element of the subgroup, the conjugation
invariance for every `g ∈ H` and every `x ∈ G`, and the primitive value for every character of a
finite group. Not claimed: commutation or conjugation invariance for `g ∉ H`.
-/

@[expose] public section

noncomputable section
open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native

namespace CyclotomicNumeratorDeck

/-- The cyclotomic coefficient is invariant under conjugation by an element of the subgroup. Source:
Serre, *Linear Representations of Finite Groups*, §2.6 (isotypic projectors are central), citation
not checked against the text; `MarkedSupplierProjectors.cyclotomicCoefficient`. -/
theorem cyclotomicCoefficient_conj {G : Type*} [Group G] (H : Subgroup G) (χ : H →* ℂˣ)
    {g : G} (hg : g ∈ H) (x : G) :
    MarkedSupplierProjectors.cyclotomicCoefficient H χ (g * x * g⁻¹) =
      MarkedSupplierProjectors.cyclotomicCoefficient H χ x := by
  classical
  unfold MarkedSupplierProjectors.cyclotomicCoefficient
  by_cases hx : x ∈ H
  · have hc : g * x * g⁻¹ ∈ H := H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg)
    rw [dif_pos hc, dif_pos hx]
    have he : (⟨g * x * g⁻¹, hc⟩ : H) = (⟨g, hg⟩ : H) * ⟨x, hx⟩ * (⟨g, hg⟩ : H)⁻¹ := rfl
    have hχ : χ ⟨g * x * g⁻¹, hc⟩ = χ ⟨x, hx⟩ := by
      rw [he, map_mul, map_mul, map_inv, mul_comm (χ ⟨g, hg⟩) (χ ⟨x, hx⟩), mul_assoc,
        mul_inv_cancel, mul_one]
    rw [hχ]
  · have hc : g * x * g⁻¹ ∉ H := by
      intro h
      apply hx
      have hm := H.mul_mem (H.mul_mem (H.inv_mem hg) h) hg
      rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at hm
    rw [dif_neg hc, dif_neg hx]

set_option maxHeartbeats 400000 in
/-- The cyclotomic numerator pulls back to the coefficient sum of the inverse deck
representation on rational H¹.
Source: `curveJacobianIntegralDeckSum`, `g32y_abelianEnd_sum_hom`, `g32y_homPullback_prod`
and `curveJacobian_algebraicDeck_pullback`. -/
theorem numerator_pullback {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    homPullback (D.cyclotomicNumerator H χ).hom 1 =
      ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient H χ h : ℚ) •
        curveJacobianRepresentation D.C D.holomorphic_action h⁻¹ := by
  change homPullback (curveJacobianIntegralDeckSum D.C
    (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
    (curveJacobianAlgebraicDeck D.C D.holomorphic_action)).hom 1 = _
  unfold curveJacobianIntegralDeckSum
  rw [g32y_abelianEnd_sum_hom, g32y_homPullback_prod]
  simp only [curveJacobian_algebraicDeck_pullback]

set_option maxHeartbeats 400000 in
/-- For `g` in the subgroup, the deck pullback of `g` commutes with the numerator pullback. Source:
G34 v1.5, §4.2, Proposition 4.6, Step 2 (`U` commutes with `ℚ[G]`), checked against source; Serre,
*Linear Representations of Finite Groups*, §2.6, citation not checked against the text;
`numerator_pullback`, `cyclotomicCoefficient_conj`. -/
theorem deck_comm_numerator {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) {g : G} (hg : g ∈ H) :
    homPullback (curveJacobianAlgebraicDeck D.C D.holomorphic_action g).hom 1 ∘ₗ
        homPullback (D.cyclotomicNumerator H χ).hom 1 =
      homPullback (D.cyclotomicNumerator H χ).hom 1 ∘ₗ
        homPullback (curveJacobianAlgebraicDeck D.C D.holomorphic_action g).hom 1 := by
  rw [numerator_pullback, curveJacobian_algebraicDeck_pullback, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun h => ?_
  change _ = ((MarkedSupplierProjectors.cyclotomicCoefficient H χ (g * h * g⁻¹) : ℚ) •
      curveJacobianRepresentation D.C D.holomorphic_action (g * h * g⁻¹)⁻¹) *
    curveJacobianRepresentation D.C D.holomorphic_action g
  rw [cyclotomicCoefficient_conj H χ hg h, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul,
    show (g * h * g⁻¹)⁻¹ * g = g * h⁻¹ by group]

/-- A complex character of a finite group takes a primitive root of unity of its own order.
Source: Mathlib `isCyclic_subgroup_units` (finite subgroups of the units of a domain are
cyclic) and `orderOf_eq_orderOf_iff`. -/
theorem exists_primitive_value {H : Type*} [Group H] [Finite H] (χ : H →* ℂˣ) :
    ∃ g : H, IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ) := by
  haveI : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  obtain ⟨⟨u, g, (hg : χ g = u)⟩, (hgen : ∀ a : χ.range, a ∈ Subgroup.zpowers _)⟩ :=
    IsCyclic.exists_generator (α := χ.range)
  refine ⟨g, ?_⟩
  have hord : orderOf χ = orderOf (χ g) := by
    rw [orderOf_eq_orderOf_iff]
    intro n
    constructor
    · intro h
      rw [← MonoidHom.pow_apply, h, MonoidHom.one_apply]
    · intro h
      refine MonoidHom.ext fun x => ?_
      obtain ⟨m, hm⟩ := hgen ⟨χ x, x, rfl⟩
      have hm' : u ^ m = χ x := by simpa [Subtype.ext_iff] using hm
      rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← hm', ← hg, ← zpow_natCast, ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast, h, one_zpow]
  rw [hord, IsPrimitiveRoot.coe_units_iff]
  exact IsPrimitiveRoot.orderOf _

#print axioms cyclotomicCoefficient_conj
#print axioms numerator_pullback
#print axioms deck_comm_numerator
#print axioms exists_primitive_value

end CyclotomicNumeratorDeck

end HodgeLean.Foundations.Program.G34Native
