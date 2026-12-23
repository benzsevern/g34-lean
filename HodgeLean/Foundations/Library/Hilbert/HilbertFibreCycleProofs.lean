module

public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreCycleDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeLean.Foundations.ChowCorrespondenceGraph
import HodgeLean.Foundations.Library.Hilbert.HomogeneousHilbertSeriesProofs
import Mathlib.RingTheory.Polynomial.HilbertPoly
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.ClosedPointDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension

/-! # Proof targets for fibre cycles and reduced closures -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeLean.Adapters

namespace HodgeLean.Foundations.Library.Hilbert

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem codimensionFundamentalCycle_coefficients_aux
    {X : Scheme.{u}} [IsNoetherian X] (J : X.IdealSheafData) (d : ℕ) :
    (∀ x, 0 ≤ codimensionFundamentalCycle J d x) ∧
      ∀ x, Order.coheight x = d →
        (codimensionFundamentalCycle J d x : ℚ) =
          a3b2_idealCycle J (a3b2_components_finite_of_isNoetherian J)
            (a3b2_length_ne_top_of_isLocallyNoetherian J) x := by
  classical
  have hcoeff (x : X) :
      codimensionFundamentalCycle J d x =
        ∑ y ∈ (genericPoints.finite (a3b2_components_finite_of_isNoetherian J)).toFinset.attach,
          if x = J.subschemeι y.1 ∧ Order.coheight (J.subschemeι y.1) = d then
            (a3b2_genericLength J (a3b2_length_ne_top_of_isLocallyNoetherian J)
              ⟨y.1, (Set.Finite.mem_toFinset _).mp y.2⟩ : ℤ)
          else 0 := by
    unfold codimensionFundamentalCycle
    have happly (c : codimensionCycleSubgroup X d) :
        c x = codimensionCycleInclusion X d c x := rfl
    rw [happly, map_sum]
    simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : Order.coheight (J.subschemeι y.1) = d
    · rw [dif_pos hy, ← happly, codimensionCycleSubgroup.single_apply]
      simp only [hy, and_true]
    · rw [dif_neg hy, if_neg (fun h => hy h.2)]
      rfl
  constructor
  · intro x
    rw [hcoeff]
    apply Finset.sum_nonneg
    intro y _
    split_ifs <;> positivity
  · intro x hx
    rw [hcoeff, a3b2_idealCycle]
    simp only [Int.cast_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro y _
    rw [Function.locallyFinsuppWithin.single_apply]
    by_cases hxy : x = J.subschemeι y.1
    · simp only [if_pos hxy, if_pos (show x = J.subschemeι y.1 ∧
          Order.coheight (J.subschemeι y.1) = d from ⟨hxy, hxy ▸ hx⟩), Int.cast_natCast]
    · simp only [if_neg hxy, if_neg (fun h : x = J.subschemeι y.1 ∧
          Order.coheight (J.subschemeι y.1) = d => hxy h.1), Int.cast_zero]

theorem codimensionFundamentalCycle_primeIdeal_aux
    {X : Scheme.{u}} [IsNoetherian X] (x : X) {d : ℕ} (hx : Order.coheight x = d) :
    codimensionFundamentalCycle (ccm3_primeIdeal X x) d =
      codimensionCycleSubgroup.single x hx 1 := by
  classical
  let J := ccm3_primeIdeal X x
  let g := genericPoint J.subscheme
  have hg : g ∈ genericPoints J.subscheme := by
    rw [genericPoints_eq_singleton]
    exact Set.mem_singleton g
  have himage : J.subschemeι g = x := a2g_primeIdeal_genericPoint x
  have hlength : a3b2_genericLength J (a3b2_length_ne_top_of_isLocallyNoetherian J) ⟨g, hg⟩ = 1 := by
    have hf := isField_stalk_of_closure_mem_irreducibleComponents J.subscheme g hg
    let _ := hf.toField
    apply ENat.coe_inj.mp
    change (a3b2_genericLength J (a3b2_length_ne_top_of_isLocallyNoetherian J) ⟨g, hg⟩ : ℕ∞) =
      (1 : ℕ∞)
    rw [a3b2_genericLength, ENat.natCast_lift, Module.length_eq_one]
  change codimensionFundamentalCycle J d = _
  unfold codimensionFundamentalCycle
  rw [Finset.sum_eq_single ⟨g, (Set.Finite.mem_toFinset _).mpr hg⟩]
  · have hc : Order.coheight (J.subschemeι g) = d := himage ▸ hx
    rw [dif_pos hc, hlength, Nat.cast_one]
    apply codimensionCycleSubgroup.ext
    intro z
    change codimensionCycleSubgroup.single (J.subschemeι g) hc 1 z =
      codimensionCycleSubgroup.single x hx 1 z
    simp only [codimensionCycleSubgroup.single_apply, himage]
  · intro b _ hb
    exfalso
    apply hb
    apply Subtype.ext
    have hb' := (Set.Finite.mem_toFinset _).mp b.2
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hb'
  · intro hnot
    exact (hnot (Finset.mem_attach _ _)).elim

theorem exists_saturatedIdeal_of_projectivePoint_aux
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ I : SaturatedIdeal n, I.ideal = y.asHomogeneousIdeal.toIdeal := by
  have hcoord : ∃ i : Fin (n + 1), X i ∉ y.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    apply y.not_irrelevant_le
    exact (ProjSpace.irrelevant_le_span_X ℂ n).trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))
  obtain ⟨i, hi⟩ := hcoord
  refine ⟨⟨y.asHomogeneousIdeal.toIdeal, y.asHomogeneousIdeal.isHomogeneous, ?_⟩, rfl⟩
  rintro a ⟨d, hd⟩
  have hp : (X i ^ d : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous d := by
    simpa only [Nat.one_mul] using (isHomogeneous_X ℂ i).pow d
  have hmul := hd ⟨X i ^ d, (mem_homogeneousSubmodule d _).mpr hp⟩
  exact (y.isPrime.mem_or_mem hmul).resolve_left (fun h => hi (y.isPrime.mem_of_pow_mem d h))

/-- The dimension formula for the closure in the source of a smooth morphism.
Source: Stacks Project, Tags 02G2 and 0A21. -/
private theorem smoothPoint_closure_dimension
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (r : ℕ) [SmoothOfRelativeDimension r s]
    (x : X) (d : ℕ) (hx : Order.coheight x = d) (hd : d ≤ r) :
    topologicalKrullDim (closure ({x} : Set X)) = (r - d : ℕ) := by
  let J := ccm3_primeIdeal X x
  have hJ : Set.range J.subschemeι = closure ({x} : Set X) := by
    rw [J.range_subschemeι]
    unfold J ccm3_primeIdeal
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let e := J.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hJ)
  have hdim : topologicalKrullDim (closure ({x} : Set X)) = (↑(Order.height x) : WithBot ℕ∞) :=
    (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm.trans
      (topologicalKrullDim_cycleComponent X x)
  refine le_antisymm ?_ ?_
  · rw [hdim]
    exact WithBot.coe_le_coe.mpr
      (SmoothOfRelativeDimension.height_le_sub_of_coheight_eq (f := s) (d := r) x hx)
  · obtain ⟨U, hU, hxU, hstandard⟩ :=
      SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension (d := r) s x
    let xu : U.toScheme := ⟨x, hxU⟩
    let z := hU.primeIdealOf xu
    let P := z.asIdeal
    letI : P.IsPrime := z.isPrime
    have hP : P.height = d :=
      (hU.primeIdealOf_height_eq_coheight xu).trans
        ((coheight_eq_of_isOpenImmersion (x := xu) U.ι).symm.trans hx)
    have hstd :=
      algebraMap_isStandardSmoothOfRelativeDimension (d := r) (Over.mk s) hstandard
    have hquot : ringKrullDim (Γ(X, U) ⧸ P) = (r - d : ℕ) :=
      hstd.ringKrullDim_quotient_eq_sub_complex P hP
    let q := PrimeSpectrum.comap (Ideal.Quotient.mk P)
    have hq : Topology.IsClosedEmbedding q :=
      PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
    have hqrange : Set.range q = closure ({z} : Set (Spec Γ(X, U))) := by
      change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P)) =
        closure ({z} : Set (PrimeSpectrum Γ(X, U)))
      rw [PrimeSpectrum.closure_singleton,
        range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    have hm (a : PrimeSpectrum (Γ(X, U) ⧸ P)) :
        hU.fromSpec (q a) ∈ closure ({x} : Set X) := by
      have ha : q a ∈ closure ({z} : Set (Spec Γ(X, U))) :=
        hqrange ▸ Set.mem_range_self a
      have hza := (specializes_iff_mem_closure.mpr ha).map hU.fromSpec.continuous
      rw [show hU.fromSpec z = x from hU.fromSpec_primeIdealOf xu] at hza
      exact specializes_iff_mem_closure.mp hza
    let g : PrimeSpectrum (Γ(X, U) ⧸ P) → closure ({x} : Set X) :=
      fun a => ⟨hU.fromSpec (q a), hm a⟩
    have hg : Topology.IsInducing g :=
      Topology.IsInducing.subtypeVal.of_comp_iff.mp
        (hU.fromSpec.isOpenEmbedding.isInducing.comp hq.isInducing)
    rw [← hquot, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hg.topologicalKrullDim_le

theorem projectivePoint_closure_dimension_aux
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (r : ℕ)
    [SmoothOfRelativeDimension r s]
    {n : ℕ} (j : X ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion j] (x : X) (d : ℕ)
    (hx : Order.coheight x = d) (hd : d ≤ r) :
    topologicalKrullDim
      (closure ({j x} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) =
        (r - d : ℕ) := by
  have hj := j.isClosedEmbedding
  have himage : j '' closure ({x} : Set X) = closure ({j x} : Set _) := by
    rw [← hj.closure_image_eq, Set.image_singleton]
  let e := (hj.isEmbedding.homeomorphImage (closure ({x} : Set X))).trans
    (Homeomorph.setCongr himage)
  exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm.trans
    (smoothPoint_closure_dimension s r x d hx hd)

/-- The graded coordinate Hilbert series of a reduced projective point closure.
Source: Hartshorne, Algebraic Geometry, I, Theorem 7.5. -/
theorem projectivePoint_quotientHilbertSeries_aux
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) (e : ℕ)
    (hy : topologicalKrullDim
      (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) = (e : ℕ)) :
    ∃ N : Polynomial ℚ, N.eval 1 ≠ 0 ∧
      ∀ t : ℕ,
        (quotientHilbertFunction n y.asHomogeneousIdeal.toIdeal t : ℚ) =
          ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (e + 1)).coeff t := by
  have hd : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ y.asHomogeneousIdeal.toIdeal) =
      ((e + 1 : ℕ) : WithBot ℕ∞) := by
    rw [projectivePoint_ringKrullDim_quotient_eq_aux, hy, Nat.cast_add, Nat.cast_one]
  obtain ⟨N, hN⟩ := quotientHilbertFunction_exists_numerator_aux n y.asHomogeneousIdeal
  obtain ⟨hm, Q, hQ, hfactor⟩ :=
    quotientHilbertFunction_numerator_cancellation_aux n y.asHomogeneousIdeal y.isPrime (e + 1) hd N hN
  refine ⟨Q, hQ, fun t ↦ ?_⟩
  rw [hN, hfactor, ← hm, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, mul_assoc,
    PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val]

#print axioms projectivePoint_quotientHilbertSeries_aux

theorem projectivePoint_quotientHilbertPolynomial_aux
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) (e : ℕ)
    (hy : topologicalKrullDim
      (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) = (e : ℕ)) :
    ∃ P : Polynomial ℚ, P.natDegree = e ∧
      ∃ b : ℕ, ∀ t ≥ b,
        (quotientHilbertFunction n y.asHomogeneousIdeal.toIdeal t : ℚ) =
          P.eval (t : ℚ) := by
  obtain ⟨N, hN, hcoeff⟩ := projectivePoint_quotientHilbertSeries_aux y e hy
  have hroot : N.rootMultiplicity 1 = 0 := Polynomial.rootMultiplicity_eq_zero hN
  have hne : N ≠ 0 := by
    intro h
    exact hN (by rw [h, Polynomial.eval_zero])
  have hlt : N.rootMultiplicity 1 < e + 1 := hroot ▸ Nat.zero_lt_succ e
  refine ⟨Polynomial.hilbertPoly N (e + 1), ?_, N.natDegree + 1, ?_⟩
  · rw [Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hne hlt,
      hroot, Nat.sub_zero, Nat.add_sub_cancel]
  · intro t ht
    rw [hcoeff]
    exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (e + 1) ht

end HodgeLean.Foundations.Library.Hilbert
