module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs
import HodgeLean.Foundations.AbelianQuotient.ImageLift
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Closed section incidence on a detecting coefficient chart

The normalized coordinates of a marked point give an ambient section. The
closed family equations along that section are detected by the evaluations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

local notation "SpecR(" R ")" => Spec (CommRingCat.of R)
local notation "test(" q ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom q))

/-- Evaluations that detect zero on the coefficient ring are Zariski dense.
Source: Stacks Project (2026), §10.17, Lemma 10.17.2, and Mathlib v4.36.0,
`PrimeSpectrum.isClosed_iff_zeroLocus_ideal`. -/
theorem denseRange_coefficientEvaluation_of_detectsZero
    {R W : Type} [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ)
    (hdetect : ∀ r : R, (∀ w, q w r = 0) → r = 0) :
    DenseRange (fun w ↦ (test(q w)).base (default : SpecR(ℂ))) := by
  let e : W → PrimeSpectrum R := fun w ↦ (test(q w)).base (default : SpecR(ℂ))
  change Dense (Set.range e)
  obtain ⟨I, hI⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (closure (Set.range e))).mp isClosed_closure
  have hzero : I = ⊥ := le_antisymm (fun r hr ↦ by
    apply Ideal.mem_bot.mpr
    apply hdetect
    intro w
    have hw : e w ∈ PrimeSpectrum.zeroLocus (I : Set R) := hI ▸ subset_closure ⟨w, rfl⟩
    have hmem : r ∈ (e w).asIdeal := hw hr
    let z : SpecR(ℂ) := default
    change r ∈ Ideal.comap (q w).toRingHom z.asIdeal at hmem
    haveI : z.asIdeal.IsPrime := z.isPrime
    have hz : z.asIdeal = ⊥ := Ideal.eq_bot_of_prime z.asIdeal
    rw [hz] at hmem
    exact Ideal.mem_bot.mp hmem) bot_le
  rw [dense_iff_closure_eq, hI, hzero, PrimeSpectrum.zeroLocus_bot]

/-- Closed incidence lifts an ambient section uniquely. The comparison with
the supplied points holds as an equality of morphisms at all evaluations.
Source: Stacks Project (2026), §26.12, Lemma 26.12.7, checked against source. -/
theorem existsUnique_embeddedSection_of_detectingEvaluations
    {R W : Type} [CommRing R] [Algebra ℂ R]
    {Y X : Scheme} (i : Y ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ SpecR(R)) (v : SpecR(R) ⟶ X) [QuasiCompact v]
    (hv : v ≫ p = 𝟙 _)
    (q : W → R →ₐ[ℂ] ℂ)
    (hdetect : ∀ r : R, (∀ w, q w r = 0) → r = 0)
    (pointAt : W → (SpecR(ℂ) ⟶ Y))
    (hat : ∀ w, pointAt w ≫ i = test(q w) ≫ v) :
    ∃! s : SpecR(R) ⟶ Y, s ≫ (i ≫ p) = 𝟙 _ ∧
      s ≫ i = v ∧ ∀ w, pointAt w = test(q w) ≫ s := by
  let E : R →+* (W → ℂ) := RingHom.pi fun w ↦ (q w).toRingHom
  have hE : Function.Injective E := by
    intro r t h
    apply sub_eq_zero.mp
    apply hdetect (r - t)
    intro w
    have hw : q w r = q w t := congrFun h w
    rw [map_sub, hw, sub_self]
  letI : _root_.IsReduced R := isReduced_of_injective E hE
  letI : AlgebraicGeometry.IsReduced (SpecR(R)) := (affine_isReduced_iff _).mpr inferInstance
  have hrange : Set.range v ⊆ Set.range i := by
    have hc : IsClosed (v ⁻¹' Set.range i) :=
      i.isClosedEmbedding.isClosed_range.preimage v.continuous
    have hsub : Set.range (fun w ↦ (test(q w)).base (default : SpecR(ℂ))) ⊆
        v ⁻¹' Set.range i := by
      rintro _ ⟨w, rfl⟩
      refine ⟨(pointAt w).base default, ?_⟩
      exact congrArg (fun m : SpecR(ℂ) ⟶ X ↦ m.base default) (hat w)
    rintro _ ⟨x, rfl⟩
    exact closure_minimal hsub hc (denseRange_coefficientEvaluation_of_detectsZero q hdetect x)
  have hker := HodgeLean.Foundations.AbelianQuotient.kernel_le_of_range_subset i v hrange
  let s := IsClosedImmersion.lift i v hker
  have hs : s ≫ i = v := IsClosedImmersion.lift_fac _ _ _
  refine ⟨s, ⟨?_, hs, ?_⟩, fun l hl ↦ ?_⟩
  · rw [← Category.assoc, hs, hv]
  · intro w
    apply (cancel_mono i).mp
    rw [Category.assoc, hs, hat w]
  · exact (cancel_mono i).mp (hl.2.1.trans hs.symm)

/-- A chart substitution produces the ambient section used in the closed
incidence argument. For a polynomial chart this substitution sends each
affine coordinate to its chosen coefficient in the base ring.
Source: Stacks Project (2026), §26.12, Lemma 26.12.7, and Mathlib v4.36.0,
`AlgebraicGeometry.Spec.map_comp`. -/
theorem existsUnique_embeddedSection_of_chartCoordinates
    {R B W : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra R B]
    {Y X : Scheme} (i : Y ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ SpecR(R)) [IsSeparated p]
    (chart : SpecR(B) ⟶ X)
    (hchart : chart ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (a : B →+* R) (ha : a.comp (algebraMap R B) = RingHom.id R)
    (q : W → R →ₐ[ℂ] ℂ)
    (hdetect : ∀ r : R, (∀ w, q w r = 0) → r = 0)
    (pointAt : W → (SpecR(ℂ) ⟶ Y))
    (hat : ∀ w, pointAt w ≫ i =
      Spec.map (CommRingCat.ofHom ((q w).toRingHom.comp a)) ≫ chart) :
    ∃! s : SpecR(R) ⟶ Y, s ≫ (i ≫ p) = 𝟙 _ ∧
      s ≫ i = Spec.map (CommRingCat.ofHom a) ≫ chart ∧
      ∀ w, pointAt w = test(q w) ≫ s := by
  let v := Spec.map (CommRingCat.ofHom a) ≫ chart
  have hv : v ≫ p = 𝟙 _ := by
    dsimp only [v]
    rw [Category.assoc, hchart, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (a.comp (algebraMap R B))) = 𝟙 _
    rw [ha]
    exact Spec.map_id _
  haveI : IsClosedImmersion (v ≫ p) := by rw [hv]; infer_instance
  haveI : IsClosedImmersion v := IsClosedImmersion.of_comp v p
  apply existsUnique_embeddedSection_of_detectingEvaluations i p v hv q hdetect pointAt
  intro w
  dsimp only [v]
  have hcomp : CommRingCat.ofHom ((q w).toRingHom.comp a) =
      CommRingCat.ofHom a ≫ CommRingCat.ofHom (q w).toRingHom := CommRingCat.ofHom_comp a (q w).toRingHom
  rw [hat w, hcomp, Spec.map_comp, Category.assoc]

#print axioms denseRange_coefficientEvaluation_of_detectsZero
#print axioms existsUnique_embeddedSection_of_detectingEvaluations
#print axioms existsUnique_embeddedSection_of_chartCoordinates

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
