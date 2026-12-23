module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_of_finite_setOf_schemeHomOverComp_eq_one
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isFinite_and_flat_and_surjective_of_locallyQuasiFinite_of_smoothOfRelativeDimension
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace
public import HodgeLean.Foundations.Library.Families.WeilModuliU2RRKernelSteps
public import HodgeLean.Foundations.Library.Families.WeilModuliU2RRPreimageSteps

@[expose] public section

/-! # U2 (W2-A2), Riemann-Roch step: flatness of an isogeny

The isogeny input of the rank of a preimage `WeilModuli.finrank_preimage_eq_endDegree_mul` (`WeilModuliU2RR.lean`),
with every step built.

On an abelian variety `f : A ⟶ Spec k` over an algebraically closed field, let `α` be an endomorphism of the group
law whose kernel `L.endKer ⟨α, hα⟩` is finite over `k`.
- `one_natural`, `one_coe_eq`: the unit section is natural in the test scheme (it is the only idempotent point).
- `finite_setOf_comp_eq`: a scheme finite over `k` has finitely many `Ω`-points over a given `Spec Ω ⟶ Spec k`, for
  `Ω` algebraically closed (they inject into the finitely many points of the base change to `Ω`, by Mathlib's
  `ext_of_apply_closedPoint_eq`).
- `finite_setOf_schemeHomOverComp_eq_one`: hence every geometric kernel of `α` is finite (a geometric point of the
  kernel lifts to a point of `L.endKer ⟨α, hα⟩`).
- `flat_of_isFinite_endKerStr`: so `α` is locally quasi-finite (FLT's
  `RelativeGroupLaw.locallyQuasiFinite_of_finite_setOf_schemeHomOverComp_eq_one`); `A` is integral and smooth of
  some pure relative dimension (FLT's `isIntegral_of_smooth_of_preconnectedSpace` and
  `Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace`), and FLT's
  `isFinite_and_flat_and_surjective_of_locallyQuasiFinite_of_smoothOfRelativeDimension` gives flatness. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2RRIsogenySteps

/-- The pullback of the unit section along `ψ` is the unit section.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `Definitions/Def_AlgebraicGeometry_RelativeGroupLaw.lean`,
the axioms `mul_natural`, `one_mul`, `mul_one` of `RelativeGroupLaw` (checked against source). -/
theorem one_natural {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : GoodReductionJacobian.RelativeGroupLaw R f) {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.one t) = L.one t' := by
  have h : L.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.one t))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.one t)) =
      L.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.one t)) (L.one t') := by
    rw [L.mul_one, ← L.mul_natural, L.one_mul]
  exact HodgeLean.Foundations.Library.Families.WeilModuliU2RRKernelSteps.mul_left_cancel_step L t' _ _ _ h

/-- The unit section over `t` is `t` followed by the unit section over the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, `Definitions/Def_AlgebraicGeometry_RelativeGroupLaw.lean`,
the axiom `mul_natural` of `RelativeGroupLaw` (checked against source). -/
theorem one_coe_eq {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : GoodReductionJacobian.RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (L.one t).1 = t ≫ (L.one (𝟙 _)).1 :=
  (congrArg Subtype.val (one_natural L (𝟙 _) t t (Category.comp_id t))).symm

/-- A scheme finite over a field `k` has finitely many `Ω`-points over a given `t : Spec Ω ⟶ Spec k`, for `Ω`
algebraically closed.
Source: Mathlib `AlgebraicGeometry.ext_of_apply_closedPoint_eq` and `Scheme.Hom.finite_preimage_singleton` (checked
against Mathlib source). -/
theorem finite_setOf_comp_eq {k : Type} [Field k] {E : Scheme.{0}} (s : E ⟶ Spec (CommRingCat.of k)) [IsFinite s]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k)) :
    {y : Spec (CommRingCat.of Ω) ⟶ E | y ≫ s = t}.Finite := by
  have : Finite ↥(pullback s t : Scheme.{0}) :=
    HodgeLean.Foundations.Library.Families.WeilModuliU2RRKernelSteps.finite_of_isFinite (pullback.snd s t)
  let G : {y : Spec (CommRingCat.of Ω) ⟶ E | y ≫ s = t} → ↥(pullback s t : Scheme.{0}) := fun y =>
    (pullback.lift y.1 (𝟙 _) (by rw [show y.1 ≫ s = t from y.2, Category.id_comp]))
      (IsLocalRing.closedPoint Ω)
  have hG : Function.Injective G := by
    intro y₁ y₂ h
    have hσ := ext_of_apply_closedPoint_eq (pullback.snd s t) (pullback.lift_snd _ _ _)
      (pullback.lift_snd _ _ _) h
    apply Subtype.ext
    have h₁ := congrArg (fun σ => σ ≫ pullback.fst s t) hσ
    simpa only [pullback.lift_fst] using h₁
  exact Set.finite_coe_iff.mp (Finite.of_injective G hG)

/-- If the kernel of `α` is finite over `k`, every geometric kernel of `α` is finite.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`Definitions/Def_AlgebraicGeometry_RelativeGroupLawEndDegree.lean`, the kernel `endKer` as the pullback of the unit
section (checked against source). -/
theorem finite_setOf_schemeHomOverComp_eq_one (k : Type) [Field k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : GoodReductionJacobian.RelativeGroupLaw k f) (α : A ⟶ A) (hα : α ≫ f = f)
    (hfin : IsFinite (L.endKerStr ⟨α, hα⟩)) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k)) :
    {x : NeronModelInfra.SchemeHomOver t f | NeronModelInfra.schemeHomOverComp x ⟨α, hα⟩ = L.one t}.Finite := by
  have hE := finite_setOf_comp_eq (L.endKerStr ⟨α, hα⟩) Ω t
  have hlift : ∀ x : {x : NeronModelInfra.SchemeHomOver t f | NeronModelInfra.schemeHomOverComp x ⟨α, hα⟩ = L.one t},
      x.1.1 ≫ α = t ≫ (L.one (𝟙 _)).1 := fun x =>
    (congrArg Subtype.val (show NeronModelInfra.schemeHomOverComp x.1 ⟨α, hα⟩ = L.one t from x.2)).trans
      (one_coe_eq L t)
  have : Finite {y : Spec (CommRingCat.of Ω) ⟶ L.endKer ⟨α, hα⟩ | y ≫ L.endKerStr ⟨α, hα⟩ = t} :=
    Set.finite_coe_iff.mpr hE
  let G : {x : NeronModelInfra.SchemeHomOver t f | NeronModelInfra.schemeHomOverComp x ⟨α, hα⟩ = L.one t} →
      {y : Spec (CommRingCat.of Ω) ⟶ L.endKer ⟨α, hα⟩ | y ≫ L.endKerStr ⟨α, hα⟩ = t} := fun x =>
    ⟨pullback.lift x.1.1 t (hlift x), pullback.lift_snd _ _ _⟩
  have hG : Function.Injective G := by
    intro x₁ x₂ h
    have h₁ := congrArg (fun y => y.1 ≫ L.endKerι ⟨α, hα⟩) h
    simp only [G, pullback.lift_fst] at h₁
    exact Subtype.ext (Subtype.ext h₁)
  exact Set.finite_coe_iff.mp (Finite.of_injective G hG)

/-- On an abelian variety over an algebraically closed field, an endomorphism of the group law whose kernel is finite
over `k` is flat. Source: Mumford, Abelian Varieties, 2nd ed. (1974), §4 (an isogeny is finite, flat and surjective;
citation not checked against the text); FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thms.
`RelativeGroupLaw.locallyQuasiFinite_of_finite_setOf_schemeHomOverComp_eq_one`,
`isFinite_and_flat_and_surjective_of_locallyQuasiFinite_of_smoothOfRelativeDimension`,
`isIntegral_of_smooth_of_preconnectedSpace`, `Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace`
(statements checked against source). -/
theorem flat_of_isFinite_endKerStr (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : GoodReductionJacobian.RelativeGroupLaw k f)
    (hA : GoodReductionJacobian.AbelianSchemePropertyBundle k f) (α : A ⟶ A) (hα : α ≫ f = f)
    (hαhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : NeronModelInfra.SchemeHomOver t f),
      CerednikDrinfeld.QM.pushPt α hα (L.mul t P Q) =
        L.mul t (CerednikDrinfeld.QM.pushPt α hα P) (CerednikDrinfeld.QM.pushPt α hα Q))
    (hfin : IsFinite (L.endKerStr ⟨α, hα⟩)) :
    Flat α := by
  have := hA.smooth
  have := hA.proper
  have : PreconnectedSpace A := HodgeLean.Foundations.Library.Families.WeilModuliU2RRPreimageSteps.preconnectedSpace hA
  have : Nonempty A := ⟨(L.one (𝟙 _)).1 (IsLocalRing.closedPoint k)⟩
  have : IsIntegral A := isIntegral_of_smooth_of_preconnectedSpace f
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  have : LocallyQuasiFinite α :=
    GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_of_finite_setOf_schemeHomOverComp_eq_one L L ⟨α, hα⟩
      (fun t x y => hαhom t x y)
      (fun Ω _ _ t => finite_setOf_schemeHomOverComp_eq_one k f L α hα hfin Ω t)
  exact (isFinite_and_flat_and_surjective_of_locallyQuasiFinite_of_smoothOfRelativeDimension f f n α hα).2.1

end HodgeLean.Foundations.Library.Families.WeilModuliU2RRIsogenySteps

end
