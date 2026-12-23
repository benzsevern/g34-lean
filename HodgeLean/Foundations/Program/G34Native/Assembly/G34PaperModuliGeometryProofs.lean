module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentOpenChecks
import HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterion
import HodgeLean.Ported.Hironaka.Scheme.Snc.RelativeDimensionConstant
import HodgeLean.Ported.Hironaka.Algebra.RegularSmooth.SchemeForms

/-! # Relative smoothness of the retained Weil fine moduli -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli
open HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterion
open HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- Step F6(a): the small lifts of `T`-points of the ambient model `K.K` over `K.πK` restrict to
small lifts of `T`-points of the marked component over its structure map. The spectrum of the
Artinian local ring `T'` has one point, which is the image of a point of `Spec T`, so the lifted
point lies in the open component and factors through its inclusion. -/
private theorem paper_small_lift_of_ambient {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (y : Spec (CommRingCat.of T) ⟶ (K.paper D).left)
    (hy : y ≫ (K.paper D).hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) :
    ∃ z : Spec (CommRingCat.of T') ⟶ (K.paper D).left,
      z ≫ (K.paper D).hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) ∧
        Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫ z = y := by
  let U := paperModuliOpens K.ptK D.obj D.thetaType D.w
  have hy' : (y ≫ U.ι) ≫ K.πK = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
    rw [Category.assoc]
    exact hy
  obtain ⟨z₀, hz₀, hσ⟩ := WeilModel.small_lift_typeFit K hn T' T π hπ hres hsmall (y ≫ U.ι) hy'
  have hrange : Set.range z₀ ⊆ Set.range U.ι := by
    rintro _ ⟨p', rfl⟩
    obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of T)) := inferInstanceAs (Nonempty (PrimeSpectrum T))
    have hp : Spec.map (CommRingCat.ofHom (π : T' →+* T)) p = p' :=
      Subsingleton.elim (α := PrimeSpectrum T') _ _
    refine ⟨y p, ?_⟩
    rw [← hp]
    exact (((Scheme.Hom.comp_apply _ z₀ p).symm.trans
      (congrArg (fun f : Spec (CommRingCat.of T) ⟶ K.K ↦ f p) hσ)).trans
      (Scheme.Hom.comp_apply y U.ι p)).symm
  refine ⟨IsOpenImmersion.lift U.ι z₀ hrange, ?_, ?_⟩
  · change IsOpenImmersion.lift U.ι z₀ hrange ≫ U.ι ≫ K.πK = _
    rw [IsOpenImmersion.lift_fac_assoc, hz₀]
  · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, hσ]

/-- Step F6(b), closed point: the marked origin is a closed point of the marked component. Its
classifying map is a section of the separated structure map over the one-point `Spec ℂ`, hence a
closed immersion with image the marked point. -/
private theorem paperOrigin_isClosed {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let x₀ : K.K :=
      (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left (IsLocalRing.closedPoint ℂ)
    let x : (K.paper D).left := ⟨x₀, mem_connectedComponent⟩
    IsClosed ({x} : Set (K.paper D).left) := by
  intro origin x₀ x
  let U := paperModuliOpens K.ptK D.obj D.thetaType D.w
  let c : Spec (CommRingCat.of ℂ) ⟶ K.K :=
    (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left
  have hc : c ≫ K.πK = 𝟙 (Spec (CommRingCat.of ℂ)) :=
    Over.w (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin)
  have : IsClosedImmersion c := isClosedImmersion_of_comp_eq_id K.πK c hc
  have hrange : Set.range c = {x₀} := by
    rw [Set.range_unique, Set.singleton_eq_singleton_iff]
    exact congrArg c (Subsingleton.elim (α := Spec (CommRingCat.of ℂ)) _ _)
  have h₀ : IsClosed ({x₀} : Set K.K) := hrange ▸ c.isClosedEmbedding.isClosed_range
  have hx : U.ι x = x₀ := rfl
  have hset : ({x} : Set (K.paper D).left) = U.ι ⁻¹' {x₀} := by
    ext q
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ hx, fun h ↦ U.ι.isOpenEmbedding.injective (h.trans hx.symm)⟩
  rw [hset]
  exact h₀.preimage U.ι.continuous

/-- Step F6(b), connectedness: the marked component is a preconnected space, since it is the
connected component of the marked point. -/
private theorem paper_preconnectedSpace {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) :
    PreconnectedSpace (K.paper D).left :=
  Subtype.preconnectedSpace isPreconnected_connectedComponent

theorem WeilModel.paper_smoothOfRelativeDimension_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n) :
    SmoothOfRelativeDimension (4 ^ 2) (K.paper D).hom := by
  let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
  let x₀ : K.K :=
    (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left (IsLocalRing.closedPoint ℂ)
  let x : (K.paper D).left := ⟨x₀, mem_connectedComponent⟩
  let U := paperModuliOpens K.ptK D.obj D.thetaType D.w
  have : IsFinite K.forget := K.finite
  have : LocallyOfFinitePresentation M.πM := M.finitePresentation
  have : LocallyOfFiniteType (K.paper D).hom := by
    change LocallyOfFiniteType (U.ι ≫ K.πK)
    rw [← K.forget_over]
    infer_instance
  have : LocallyOfFinitePresentation (K.paper D).hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have : Smooth (K.paper D).hom :=
    smooth_of_formallySmooth_stalkMap_closedPoints (K.paper D).hom fun q hq ↦
      formallySmooth_stalkMap_of_forall_small_lift (K.paper D).hom q hq
        fun T' T _ _ _ _ _ _ _ π hπ hres hsmall y hy _ ↦
          paper_small_lift_of_ambient K D hn T' T π hπ hres hsmall y hy
  have : PreconnectedSpace (K.paper D).left := paper_preconnectedSpace K D
  have : Nonempty (K.paper D).left := ⟨x⟩
  obtain ⟨m, hm⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace (K.paper D).hom
  have hx : IsClosed ({x} : Set (K.paper D).left) := paperOrigin_isClosed K D
  have hdim : ringKrullDim ((K.paper D).left.presheaf.stalk x) = m :=
    Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed (K.paper D).hom m hx
  have hreg : (K.paper D).left.IsRegularAt x :=
    Scheme.isRegularAt_of_mem_smoothLocus (K.paper D).hom
      (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)
  have hiff : IsRegularLocalRing ((K.paper D).left.presheaf.stalk x) ↔
      ((4 ^ 2 : ℕ) : WithBot ℕ∞) = ringKrullDim ((K.paper D).left.presheaf.stalk x) :=
    WeilModel.paperOrigin_regularLocalRing_iff K D hn
  have hm16 : m = 4 ^ 2 := by
    have h := (hiff.1 hreg).trans hdim
    exact_mod_cast h.symm
  exact hm16 ▸ hm

#print axioms WeilModel.paper_smoothOfRelativeDimension_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
