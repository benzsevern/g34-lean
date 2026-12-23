module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Hom_finrank_comp_of_finrank_eq_const
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_surjective_and_endDegree_eq_finrank_of_isFinite_of_flat
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_of_isFinite_endKerStr

@[expose] public section

/-! # U2 (W2-A2), Riemann-Roch step: the rank of a preimage from the isogeny and non-isogeny cases

Reduction, with every body built, of the rank of a preimage `WeilModuli.finrank_preimage_eq_endDegree_mul`
(`WeilModuliU2RR.lean`) to its two cases (`WeilModuliU2RRIsogeny.lean`), taken here as the hypotheses `hflat` and
`hempty`.

On an abelian variety `f : A ⟶ Spec k` over an algebraically closed field, let `α` be an endomorphism of the group
law, `κ : Z ⟶ A` a closed immersion finite over `k`, and `κ' : Z' ⟶ A` a closed immersion finite over `k` with the
points of `α⁻¹(Z)`.
- `iso_pullback`: when `α` is finite, `Z'` is the pullback `Z ×_A A` of `κ` along `α`, over `A` (both are finite over
  `k`, hence affine, and each has a point of the other).
- `finrank_preimage_eq_endDegree_mul_of_flat`: when `α` is finite and flat, `rank Z' = deg α · rank Z` (Mathlib's rank
  of a base change and FLT's `Scheme.Hom.finrank_comp_of_finrank_eq_const` and
  `RelativeGroupLaw.surjective_and_endDegree_eq_finrank_of_isFinite_of_flat`).
- `finrank_eq_zero_of_isEmpty`: an empty scheme has rank `0` over `k`.
- `finrank_preimage_eq_endDegree_mul_of_steps`: the rank of a preimage from `hflat` (an isogeny is flat; FLT gives
  finiteness by `RelativeGroupLaw.isFinite_of_isFinite_endKerStr`) and `hempty` (for a non-isogeny, `Z'` is empty and
  `deg α = 0`). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2RRPreimageSteps

/-- An abelian variety over a field is connected.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `Definitions/Def_JacJ1Iface.lean`,
`AbelianSchemePropertyBundle.connectedFibres` (checked against source), over the one point of `Spec k`. -/
theorem preconnectedSpace {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (hA : AbelianSchemePropertyBundle k f) : PreconnectedSpace A := by
  have h := (hA.connectedFibres (IsLocalRing.closedPoint k)).isPreconnected
  refine ⟨?_⟩
  convert h
  refine Eq.symm (Set.eq_univ_of_forall fun x => ?_)
  exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))

/-- A scheme finite over a field with no point has rank `0`.
Source: Mathlib `AlgebraicGeometry.Scheme.Hom.one_le_finrank_iff_surjective` (checked against Mathlib source). -/
theorem finrank_eq_zero_of_isEmpty {k : Type} [Field k] {Z' : Scheme.{0}} (h : Z' ⟶ Spec (CommRingCat.of k))
    [IsFinite h] [IsEmpty Z'] : h.finrank (IsLocalRing.closedPoint k) = 0 := by
  by_contra hne
  have hs : Surjective h := (Scheme.Hom.one_le_finrank_iff_surjective h).mp fun s => by
    rw [Subsingleton.elim s (IsLocalRing.closedPoint k)]
    exact Nat.one_le_iff_ne_zero.mpr hne
  obtain ⟨x, -⟩ := hs.surj (IsLocalRing.closedPoint k)
  exact IsEmpty.false x

/-- For finite `α`, a closed subscheme `Z'` finite over `k` with the points of `α⁻¹(Z)` is the pullback of `κ` along
`α`, over `A`.
Source: Mathlib `AlgebraicGeometry.Scheme.isoSpec`, `AlgebraicGeometry.isAffine_of_isAffineHom` and
`CategoryTheory.cancel_mono` (a closed immersion is a monomorphism; checked against Mathlib source). -/
theorem iso_pullback {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (α : A ⟶ A)
    (hα : α ≫ f = f) [IsFinite α] {Z Z' : Scheme.{0}} (κ : Z ⟶ A) [IsClosedImmersion κ] [IsFinite (κ ≫ f)]
    (κ' : Z' ⟶ A) [IsClosedImmersion κ'] [IsFinite (κ' ≫ f)]
    (hrep : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
        (x : SchemeHomOver t f),
      (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
        ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1) :
    ∃ e : Z' ≅ pullback κ α, e.hom ≫ pullback.snd κ α = κ' := by
  have : IsAffine Z' := isAffine_of_isAffineHom (κ' ≫ f)
  have : IsAffine (pullback κ α) := isAffine_of_isAffineHom (pullback.fst κ α ≫ κ ≫ f)
  obtain ⟨y, hy⟩ := (hrep Γ(Z', ⊤) (Z'.isoSpec.inv ≫ κ' ≫ f)
    ⟨Z'.isoSpec.inv ≫ κ', Category.assoc _ _ _⟩).mp ⟨Z'.isoSpec.inv, rfl⟩
  have hy' : y ≫ κ = Z'.isoSpec.inv ≫ κ' ≫ α := hy.trans (Category.assoc _ _ _)
  have hlift : (Z'.isoSpec.hom ≫ y) ≫ κ = κ' ≫ α := by
    rw [Category.assoc, hy', Iso.hom_inv_id_assoc]
  obtain ⟨y₂, hy₂⟩ := (hrep Γ(pullback κ α, ⊤) ((pullback κ α).isoSpec.inv ≫ pullback.snd κ α ≫ f)
    ⟨(pullback κ α).isoSpec.inv ≫ pullback.snd κ α, Category.assoc _ _ _⟩).mpr
    ⟨(pullback κ α).isoSpec.inv ≫ pullback.fst κ α, by
      rw [Category.assoc, pullback.condition]
      exact (Category.assoc _ _ _).symm⟩
  have hv : ((pullback κ α).isoSpec.hom ≫ y₂) ≫ κ' = pullback.snd κ α := by
    rw [Category.assoc, hy₂]
    exact Iso.hom_inv_id_assoc _ _
  refine ⟨{ hom := pullback.lift (Z'.isoSpec.hom ≫ y) κ' hlift
            inv := (pullback κ α).isoSpec.hom ≫ y₂
            hom_inv_id := ?_
            inv_hom_id := ?_ }, pullback.lift_snd _ _ _⟩
  · rw [← cancel_mono κ', Category.assoc, hv, pullback.lift_snd, Category.id_comp]
  · rw [← cancel_mono (pullback.snd κ α), Category.assoc, pullback.lift_snd, hv, Category.id_comp]

/-- For finite flat `α`, the rank of a closed subscheme with the points of `α⁻¹(Z)` is `deg α · rank Z`.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, §1.2 (degree of a finite
homomorphism; checked against source); FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`RelativeGroupLaw.surjective_and_endDegree_eq_finrank_of_isFinite_of_flat` (statement checked against source). -/
theorem finrank_preimage_eq_endDegree_mul_of_flat (k : Type) [Field k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (α : A ⟶ A) (hα : α ≫ f = f) [IsFinite α] [Flat α] {Z Z' : Scheme.{0}} (κ : Z ⟶ A) [IsClosedImmersion κ]
    [IsFinite (κ ≫ f)] (κ' : Z' ⟶ A) [IsClosedImmersion κ'] [IsFinite (κ' ≫ f)]
    (hrep : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
        (x : SchemeHomOver t f),
      (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
        ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1) :
    (κ' ≫ f).finrank (IsLocalRing.closedPoint k) =
      L.endDegree ⟨α, hα⟩ * (κ ≫ f).finrank (IsLocalRing.closedPoint k) := by
  obtain ⟨e, he⟩ := iso_pullback α hα κ κ' hrep
  have := hA.smooth
  have := preconnectedSpace hA
  have : IsFinite (⟨α, hα⟩ : SchemeHomOver f f).1 := ‹IsFinite α›
  have : Flat (⟨α, hα⟩ : SchemeHomOver f f).1 := ‹Flat α›
  have hdeg := (GoodReductionJacobian.RelativeGroupLaw.surjective_and_endDegree_eq_finrank_of_isFinite_of_flat k f L
    ⟨α, hα⟩).2.2
  have hcomp : κ' ≫ f = e.hom ≫ pullback.fst κ α ≫ κ ≫ f :=
    calc κ' ≫ f = (e.hom ≫ pullback.snd κ α) ≫ f := by rw [he]
      _ = e.hom ≫ pullback.snd κ α ≫ α ≫ f := by rw [hα, Category.assoc]
      _ = e.hom ≫ pullback.fst κ α ≫ κ ≫ f := by
        rw [← Category.assoc (pullback.snd κ α), ← pullback.condition, Category.assoc]
  rw [hcomp, Scheme.Hom.finrank_comp_left_of_isIso e.hom (pullback.fst κ α ≫ κ ≫ f)]
  exact AlgebraicGeometry.Scheme.Hom.finrank_comp_of_finrank_eq_const (pullback.fst κ α) (κ ≫ f)
    (L.endDegree ⟨α, hα⟩) (fun z => (Scheme.Hom.finrank_pullback_fst α κ z).trans (hdeg (κ z)).symm)
    (IsLocalRing.closedPoint k)

/-- The rank of a preimage from its two cases: `hflat` (an endomorphism with finite kernel is flat) and `hempty`
(for an endomorphism whose kernel is not finite, `Z'` is empty).
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, §1.2 (degree of a
homomorphism, `0` when the kernel is not finite; checked against source); FLT, anthropics/fermats-last-theorem (2026)
at 6e837e75, Thm. `RelativeGroupLaw.isFinite_of_isFinite_endKerStr` (statement checked against source). -/
theorem finrank_preimage_eq_endDegree_mul_of_steps
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (α : A ⟶ A) (hα : α ≫ f = f)
    (hαhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      pushPt α hα (L.mul t P Q) = L.mul t (pushPt α hα P) (pushPt α hα Q))
    {Z Z' : Scheme.{0}} (κ : Z ⟶ A) (hκ : IsClosedImmersion κ) (hκf : IsFinite (κ ≫ f))
    (κ' : Z' ⟶ A) (hκ' : IsClosedImmersion κ') (hκ'f : IsFinite (κ' ≫ f))
    (hrep : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
        (x : SchemeHomOver t f),
      (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
        ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1)
    (hflat : IsFinite (L.endKerStr ⟨α, hα⟩) → Flat α)
    (hempty : ¬ IsFinite (L.endKerStr ⟨α, hα⟩) → IsEmpty Z') :
    (κ' ≫ f).finrank (IsLocalRing.closedPoint k) =
      L.endDegree ⟨α, hα⟩ * (κ ≫ f).finrank (IsLocalRing.closedPoint k) := by
  by_cases hfin : IsFinite (L.endKerStr ⟨α, hα⟩)
  · have := hflat hfin
    have := hA.proper
    have : IsFinite α :=
      GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr k f L ⟨α, hα⟩
        (fun t x y => hαhom t x y)
    exact finrank_preimage_eq_endDegree_mul_of_flat k f L hA α hα κ κ' hrep
  · have := hempty hfin
    rw [L.endDegree_of_not_isFinite ⟨α, hα⟩ hfin, zero_mul]
    exact finrank_eq_zero_of_isEmpty (κ' ≫ f)

end HodgeLean.Foundations.Library.Families.WeilModuliU2RRPreimageSteps

end
