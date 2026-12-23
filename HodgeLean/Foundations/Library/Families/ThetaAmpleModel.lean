module

public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
public import HodgeLean.Foundations.Program.TorusAlgebraization
import HodgeLean.Foundations.Algebraic.HolomorphicBijectionIso

/-! # The model specified by the translated theta cover -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Foundations HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.AutomorphyLineBundle HodgeLean.Foundations.Program
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

private def ReadsHolomorphicOnCover {P E : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (S : an_ReducedSpace P) (q : E → P) : Prop :=
  ∀ (U : Opens P) (s : U → ℂ), S.IsHolFun s ↔
    (fun z : q ⁻¹' (U : Set P) ↦ s ⟨q z, z.2⟩) ∈ holomorphicOn (q ⁻¹' (U : Set P))

private theorem isHom_of_cover {P R E : Type} [TopologicalSpace P] [TopologicalSpace R]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : an_ReducedSpace P} {T : an_ReducedSpace R} {q : E → P} {r : E → R}
    (hS : ReadsHolomorphicOnCover S q) (hT : ReadsHolomorphicOnCover T r)
    {f : P → R} (hf : Continuous f) (hcomm : ∀ z, f (q z) = r z) : an_IsHom S T f := by
  refine ⟨hf, ?_⟩
  intro W hW s hs
  let U : Opens P := ⟨f ⁻¹' W, hW.preimage hf⟩
  obtain ⟨g, hg, hval⟩ := (hT ⟨W, hW⟩ s).mp hs
  have hmaps {z : E} (hz : z ∈ q ⁻¹' (U : Set P)) : z ∈ r ⁻¹' W := by
    change f (q z) ∈ W at hz
    change r z ∈ W
    rwa [hcomm z] at hz
  refine (hS U _).mpr ⟨g, hg.mono (fun _ hz ↦ hmaps hz), fun z ↦ ?_⟩
  exact (congrArg s (Subtype.ext (hcomm z))).trans (hval ⟨z.val, hmaps z.2⟩)

private theorem readsHolomorphic_translated {X : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    (a : b5_V (Fin u.rank → ℤ) u.filtration) :
    ReadsHolomorphicOnCover (f4_analytification X) (fun z ↦ u.cover (z + a)) := by
  intro U s
  rw [u.holomorphic_iff]
  constructor
  · rintro ⟨g, hg, hval⟩
    refine ⟨fun z ↦ g (z + a), hg.comp (differentiable_id.add_const a).differentiableOn
      (fun _ hz ↦ hz), fun z ↦ hval ⟨z.val + a, z.2⟩⟩
  · rintro ⟨g, hg, hval⟩
    have hmaps (z : u.cover ⁻¹' (U : Set (ComplexPoint X))) :
        (z.val - a) ∈ (fun w ↦ u.cover (w + a)) ⁻¹' (U : Set (ComplexPoint X)) := by
      change u.cover (z.val - a + a) ∈ U
      rw [sub_add_cancel]
      exact z.2
    refine ⟨fun z ↦ g (z - a), hg.comp (differentiable_id.sub_const a).differentiableOn
      (fun z hz ↦ hmaps ⟨z, hz⟩), fun z ↦ ?_⟩
    exact (congrArg s (Subtype.ext (congrArg u.cover (sub_add_cancel z.val a).symm))).trans
      (hval ⟨z.val - a, hmaps z⟩)

section Model

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (u : MarkedUniformization X)
  (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
  (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
  (a : b5_V (Fin u.rank → ℤ) u.filtration)

local notation "Λ" => (Fin u.rank → ℤ)
local notation "V" => (b5_V (Fin u.rank → ℤ) u.filtration)
local notation "Y" => (b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
local notation "theta" => (b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ)

private theorem holomorphic_model :
    letI : Smooth (Y).hom := b5_smooth Λ u.filtration u.weightOne Q hQ
    letI : IsProjective (Y).hom := b5_projective Λ u.filtration u.weightOne Q hQ
    ReadsHolomorphicOnCover (f4_analytification Y) theta := by
  intro U s
  let h := (b5_theta_holomorphicFunctions Λ u.filtration u.weightOne Q hQ).2.2 U s
  refine h.trans ?_
  constructor
  · rintro ⟨g, hg, _, hval⟩
    exact ⟨g, hg, fun z ↦ (hval z).symm⟩
  · rintro ⟨g, hg, hval⟩
    refine ⟨g, hg, ?_, fun z ↦ (hval z).symm⟩
    intro l z hz
    have ht := b54_thetaCover_translate Λ u.filtration u.weightOne Q hQ l z
    have hw : theta (z + b5_lattice Λ u.filtration l) ∈ U := ht ▸ hz
    exact (hval ⟨z + b5_lattice Λ u.filtration l, hw⟩).symm.trans
      ((congrArg s (Subtype.ext ht.symm)).trans (hval ⟨z, hz⟩))

private theorem same_cover_fibres (z w : V) :
    u.cover (z + a) = u.cover (w + a) ↔ theta z = theta w := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (u.fibres (z + a) (w + a)).mp h
    have hw : w = z + b5_lattice Λ u.filtration l :=
      add_right_cancel (hl.trans (add_right_comm z a _))
    rw [hw]
    exact b54_thetaCover_translate Λ u.filtration u.weightOne Q hQ l z
  · intro h
    obtain ⟨l, hl⟩ := b54_thetaCover_eq_lattice Λ u.filtration u.weightOne Q hQ z w h
    exact (u.fibres (z + a) (w + a)).mpr ⟨l, by rw [hl, add_right_comm z _ a]⟩

private theorem theta_isOpenQuotientMap : IsOpenQuotientMap theta := by
  let e := (b5_theta_homeomorph Λ u.filtration u.weightOne Q hQ).homeomorph _
  have hp : theta = e ∘ b2_torusCover Λ u.filtration := by
    funext z
    let v := (b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ u.filtration)).symm z
    change theta z = b5_theta Λ u.filtration u.weightOne Q hQ (QuotientAddGroup.mk v)
    rw [b5_theta_descent]
    exact congrArg theta ((b2_coord _).apply_symm_apply z).symm
  rw [hp]
  exact e.isOpenQuotientMap.comp (QuotientAddGroup.isOpenQuotientMap_mk.comp
    (b2_coordHomeomorph Λ u.filtration).symm.isOpenQuotientMap)

/-- The translated cover gives an over-base scheme isomorphism with the theta model.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 4.5.1,
and Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, Prop. 13
(checked against source). -/
theorem exists_translatedThetaModelIso :
    ∃ e : X ≅ Y, ∀ z, Point.map e.hom (u.cover (z + a)) = theta z := by
  let _ : Smooth (Y).hom := b5_smooth Λ u.filtration u.weightOne Q hQ
  let _ : IsProjective (Y).hom := b5_projective Λ u.filtration u.weightOne Q hQ
  let _ : IsIntegral (Y).left := b5_integral Λ u.filtration u.weightOne Q hQ
  let _ : CompactSpace (b2_torus Λ u.filtration) := b2_torus_compactSpace u.filtration u.weightOne
  let _ : CompactSpace (ComplexPoint Y) :=
    ((b5_theta_homeomorph Λ u.filtration u.weightOne Q hQ).homeomorph _).compactSpace
  let _ : T2Space (ComplexPoint X) := f4_t2Space X
  let q : V → ComplexPoint X := fun z ↦ u.cover (z + a)
  let qY := theta_isOpenQuotientMap u Q hQ
  let f : ComplexPoint Y → ComplexPoint X := fun y ↦ q (qY.surjective y).choose
  have hf (z : V) : f (theta z) = q z :=
    (same_cover_fibres u Q hQ a _ z).mpr (qY.surjective (theta z)).choose_spec
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨v, hv⟩ := u.surjective_cover x
    exact ⟨v - a, by change u.cover (v - a + a) = x; rwa [sub_add_cancel]⟩
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨z, rfl⟩ := qY.surjective x
      obtain ⟨w, rfl⟩ := qY.surjective y
      exact (same_cover_fibres u Q hQ a z w).mp ((hf z).symm.trans (h.trans (hf w)))
    · intro x
      obtain ⟨z, rfl⟩ := hq x
      exact ⟨theta z, hf z⟩
  have hc : Continuous f := qY.continuous_comp_iff.mp (by
    rw [show f ∘ theta = q from funext hf]
    exact u.continuous_cover.comp (continuous_id.add continuous_const))
  let e := (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap
  have he (z : V) : e.symm (q z) = theta z :=
    e.injective ((e.apply_symm_apply _).trans (hf z).symm)
  have hforward := isHom_of_cover (readsHolomorphic_translated u a) (holomorphic_model u Q hQ)
    e.symm.continuous he
  have hbackward := isHom_of_cover (holomorphic_model u Q hQ) (readsHolomorphic_translated u a)
    e.continuous hf
  obtain ⟨E, hE, _⟩ := iso_of_holomorphic_bijection X Y e.symm.toEquiv
    ((f4_isHom_iff_contMDiff (d := dim X.left) (e := dim (Y).left) _).mp hforward)
    ((f4_isHom_iff_contMDiff (d := dim (Y).left) (e := dim X.left) _).mp hbackward)
  exact ⟨E, fun z ↦ (congrFun hE (q z)).trans (he z)⟩

end Model

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.exists_translatedThetaModelIso
