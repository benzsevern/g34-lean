module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isFinite_of_finite_setOf_exists_section_of_isAlgClosed

@[expose] public section

/-! # U2 (W2-A2), Riemann-Roch step: the non-isogeny case of the rank of a preimage

The non-isogeny case of the rank of a preimage `WeilModuli.finrank_preimage_eq_endDegree_mul` (`WeilModuliU2RR.lean`),
with every step built; its body (`WeilModuliU2RRProofs.lean`) applies `isEmpty_of_not_isFinite_endKerStr_of_section`.

On an abelian variety `f : A ⟶ Spec k` over an algebraically closed field, let `α` be an endomorphism of the group
law and `κ' : Z' ⟶ A` a closed subscheme, finite over `k`, with the points of `α⁻¹(Z)`.
- `finite_of_isFinite`: a scheme finite over a field has finitely many points (Mathlib's finite fibres).
- `exists_section`: a non-empty scheme finite over `k` has a `k`-point (Mathlib's `pointOfClosedPoint` at a closed
  point, which exists since the scheme is Jacobson).
- `mul_left_cancel_step`: cancellation in the group of points.
- `isFinite_endKerStr_of_section`: if `Z'` has a `k`-point `z`, the kernel of `α` is finite. For every `k`-point `x`
  of `ker α`, `α (z + x) = α z` lies in `Z`, so `z + x` is a `k`-point of `Z'`; this injects the `k`-points of
  `ker α` into the finitely many points of `Z'`, and FLT's
  `isFinite_of_finite_setOf_exists_section_of_isAlgClosed` gives finiteness.
- `isEmpty_of_not_isFinite_endKerStr_of_section`: hence for a kernel that is not finite, `Z'` is empty. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2RRKernelSteps

/-- A scheme finite over a field has finitely many points.
Source: Mathlib `AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton` (checked against Mathlib source). -/
theorem finite_of_isFinite {k : Type} [Field k] {Z : Scheme.{0}} (h : Z ⟶ Spec (CommRingCat.of k)) [IsFinite h] :
    Finite Z := by
  have hfin := h.finite_preimage_singleton (IsLocalRing.closedPoint k)
  refine Set.finite_univ_iff.mp (hfin.subset fun x _ => ?_)
  simp only [Set.mem_preimage]
  exact Subsingleton.elim _ _

/-- A non-empty scheme finite over an algebraically closed field has a `k`-point.
Source: Mathlib `AlgebraicGeometry.pointOfClosedPoint` and `nonempty_inter_closedPoints` (checked against Mathlib
source). -/
theorem exists_section {k : Type} [Field k] [IsAlgClosed k] {Z : Scheme.{0}} (h : Z ⟶ Spec (CommRingCat.of k))
    [IsFinite h] [Nonempty Z] : ∃ s : Spec (CommRingCat.of k) ⟶ Z, s ≫ h = 𝟙 _ := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace h
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := Z) Set.univ_nonempty isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint h x hx, pointOfClosedPoint_comp h x hx⟩

/-- Left cancellation in the group of `T`-points of a relative group law.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `Definitions/Def_AlgebraicGeometry_RelativeGroupLaw.lean`,
the axioms `mul_assoc`, `one_mul`, `inv_mul_cancel` of `RelativeGroupLaw` (checked against source). -/
theorem mul_left_cancel_step {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (z a b : SchemeHomOver t f)
    (h : L.mul t z a = L.mul t z b) : a = b :=
  calc a = L.mul t (L.one t) a := (L.one_mul t a).symm
    _ = L.mul t (L.mul t (L.inv t z) z) a := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t z) (L.mul t z a) := L.mul_assoc _ _ _ _
    _ = L.mul t (L.inv t z) (L.mul t z b) := by rw [h]
    _ = L.mul t (L.mul t (L.inv t z) z) b := (L.mul_assoc _ _ _ _).symm
    _ = b := by rw [L.inv_mul_cancel, L.one_mul]

/-- If a closed subscheme `Z'`, finite over `k`, with the points of `α⁻¹(Z)` has a `k`-point, the kernel of `α` is
finite over `k`. Source: Mumford, Abelian Varieties, 2nd ed. (1974), §4 (a homomorphism with finite kernel is an
isogeny; citation not checked against the text); FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`isFinite_of_finite_setOf_exists_section_of_isAlgClosed` (statement checked against source). -/
theorem isFinite_endKerStr_of_section (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (α : A ⟶ A) (hα : α ≫ f = f)
    (hαhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      pushPt α hα (L.mul t P Q) = L.mul t (pushPt α hα P) (pushPt α hα Q))
    {Z Z' : Scheme.{0}} (κ : Z ⟶ A) (κ' : Z' ⟶ A) [IsFinite (κ' ≫ f)]
    (hrep : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
        (x : SchemeHomOver t f),
      (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
        ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1)
    (s' : Spec (CommRingCat.of k) ⟶ Z') (hs' : s' ≫ κ' ≫ f = 𝟙 _) :
    IsFinite (L.endKerStr ⟨α, hα⟩) := by
  classical
  have : Smooth f := hA.smooth
  have : LocallyOfFiniteType (α ≫ f) := by rw [hα]; infer_instance
  have : LocallyOfFiniteType α := locallyOfFiniteType_of_comp α f
  have : LocallyOfFiniteType (L.endKerStr ⟨α, hα⟩) := by
    change LocallyOfFiniteType (pullback.snd α (L.one (𝟙 (Spec (CommRingCat.of k)))).1)
    infer_instance
  have hcond : L.endKerι ⟨α, hα⟩ ≫ α = L.endKerStr ⟨α, hα⟩ ≫ (L.one (𝟙 (Spec (CommRingCat.of k)))).1 :=
    pullback.condition
  have hι : L.endKerι ⟨α, hα⟩ ≫ f = L.endKerStr ⟨α, hα⟩ :=
    calc L.endKerι ⟨α, hα⟩ ≫ f = L.endKerι ⟨α, hα⟩ ≫ α ≫ f := by rw [hα]
      _ = L.endKerStr ⟨α, hα⟩ ≫ (L.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ f := by
        rw [← Category.assoc, hcond, Category.assoc]
      _ = L.endKerStr ⟨α, hα⟩ := by rw [(L.one (𝟙 (Spec (CommRingCat.of k)))).2, Category.comp_id]
  let z : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨s' ≫ κ', by rw [Category.assoc]; exact hs'⟩
  obtain ⟨y₀, hy₀⟩ := (hrep k (𝟙 (Spec (CommRingCat.of k))) z).mp ⟨s', rfl⟩
  -- the `k`-point of `A` of a section of the kernel
  let pt : {s : Spec (CommRingCat.of k) ⟶ L.endKer ⟨α, hα⟩ // s ≫ L.endKerStr ⟨α, hα⟩ = 𝟙 _} →
      SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := fun s =>
    ⟨s.1 ≫ L.endKerι ⟨α, hα⟩, by rw [Category.assoc, hι]; exact s.2⟩
  have hpt : ∀ s, pushPt α hα (pt s) = L.one (𝟙 (Spec (CommRingCat.of k))) := fun s =>
    Subtype.ext (show (s.1 ≫ L.endKerι ⟨α, hα⟩) ≫ α = (L.one (𝟙 (Spec (CommRingCat.of k)))).1 by
      rw [Category.assoc, hcond, ← Category.assoc, s.2, Category.id_comp])
  have key : ∀ s, ∃ y : Spec (CommRingCat.of k) ⟶ Z',
      y ≫ κ' = (L.mul (𝟙 (Spec (CommRingCat.of k))) z (pt s)).1 := fun s => by
    have hpush : pushPt α hα (L.mul (𝟙 (Spec (CommRingCat.of k))) z (pt s)) = pushPt α hα z := by
      rw [hαhom, hpt, L.mul_one]
    exact (hrep k (𝟙 (Spec (CommRingCat.of k))) _).mpr ⟨y₀, hy₀.trans (congrArg Subtype.val hpush).symm⟩
  choose g hg using key
  have hgsec : ∀ s, g s ≫ κ' ≫ f = 𝟙 _ := fun s => by
    rw [← Category.assoc, hg s]
    exact (L.mul (𝟙 (Spec (CommRingCat.of k))) z (pt s)).2
  have hinj : Function.Injective fun s => g s (IsLocalRing.closedPoint k) := by
    intro s₁ s₂ h₁₂
    have hg₁₂ : g s₁ = g s₂ := ext_of_apply_closedPoint_eq (κ' ≫ f) (hgsec s₁) (hgsec s₂) h₁₂
    have hw : L.mul (𝟙 (Spec (CommRingCat.of k))) z (pt s₁) = L.mul (𝟙 (Spec (CommRingCat.of k))) z (pt s₂) :=
      Subtype.ext ((hg s₁).symm.trans ((congrArg (· ≫ κ') hg₁₂).trans (hg s₂)))
    have hx : s₁.1 ≫ L.endKerι ⟨α, hα⟩ = s₂.1 ≫ L.endKerι ⟨α, hα⟩ :=
      congrArg Subtype.val (mul_left_cancel_step L _ z _ _ hw)
    exact Subtype.ext (pullback.hom_ext hx (s₁.2.trans s₂.2.symm))
  have : Finite Z' := finite_of_isFinite (κ' ≫ f)
  have : Finite {s : Spec (CommRingCat.of k) ⟶ L.endKer ⟨α, hα⟩ // s ≫ L.endKerStr ⟨α, hα⟩ = 𝟙 _} :=
    Finite.of_injective _ hinj
  refine AlgebraicGeometry.isFinite_of_finite_setOf_exists_section_of_isAlgClosed (L.endKerStr ⟨α, hα⟩)
    ((Set.finite_range fun s : {s : Spec (CommRingCat.of k) ⟶ L.endKer ⟨α, hα⟩ //
      s ≫ L.endKerStr ⟨α, hα⟩ = 𝟙 _} => s.1 (IsLocalRing.closedPoint k)).subset ?_)
  rintro x ⟨s, hs, rfl⟩
  exact ⟨⟨s, hs⟩, rfl⟩

/-- For an endomorphism whose kernel is not finite, a closed subscheme `Z'`, finite over `k`, with the points of
`α⁻¹(Z)` is empty. Source: Mumford, Abelian Varieties, 2nd ed. (1974), §4 (citation not checked against the text);
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, §1.2 (degree `0` when the kernel is
not finite; checked against source). -/
theorem isEmpty_of_not_isFinite_endKerStr_of_section (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (α : A ⟶ A) (hα : α ≫ f = f)
    (hαhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      pushPt α hα (L.mul t P Q) = L.mul t (pushPt α hα P) (pushPt α hα Q))
    (hfin : ¬ IsFinite (L.endKerStr ⟨α, hα⟩))
    {Z Z' : Scheme.{0}} (κ : Z ⟶ A) (κ' : Z' ⟶ A) [IsFinite (κ' ≫ f)]
    (hrep : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
        (x : SchemeHomOver t f),
      (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
        ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1) :
    IsEmpty Z' := by
  by_contra hne
  have : Nonempty Z' := not_isEmpty_iff.mp hne
  obtain ⟨s', hs'⟩ := exists_section (κ' ≫ f)
  exact hfin (isFinite_endKerStr_of_section k f L hA α hα hαhom κ κ' hrep s' hs')

end HodgeLean.Foundations.Library.Families.WeilModuliU2RRKernelSteps

end
