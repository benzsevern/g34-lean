module

public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs
import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison
import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionEulerValues
import HodgeLean.Foundations.Library.BaseChange.FiniteEulerIdentities
import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul
import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulAssembly
import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
import HodgeLean.Foundations.Library.BaseChange.ProjectivePresentationBaseChange
import HodgeLean.Foundations.Library.BaseChange.TwistingSheafFromPresentation
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Lagrange

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules BigOperators
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy

universe u

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

theorem boundedComplexEulerIdentity_aux : BoundedComplexEulerIdentity.{u} :=
  FiniteEulerIdentities.boundedComplexEulerIdentity

theorem finiteProjectiveEulerRankLocallyConstant_aux : FiniteProjectiveEulerRankLocallyConstant.{u} :=
  FiniteEulerIdentities.finiteProjectiveEulerRankLocallyConstant

theorem projectiveFibreEulerOnSpec_aux : ProjectiveFibreEulerOnSpec.{u} := by
  intro R _ _ X f _ M _ _ hflat
  obtain ⟨K, P, e, he, hP, ⟨N, hN⟩, hmodel⟩ :=
    projective_flat_finite_model_on_pullback_cover f M hflat
  refine ⟨_, finiteProjectiveEulerRankLocallyConstant_aux P N hP, ?_⟩
  intro p g M' L
  let A := p.asIdeal.ResidueField
  let π := pullback.fst f g
  let f' := pullback.snd f g
  let F := toOModulePresheaf f' M'
  obtain ⟨⟨e₀⟩, es⟩ := hmodel A
  letI : M'.IsQuasicoherent :=
    HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs.pullback_isQuasicoherent π M
  letI : IsSeparated f' := inferInstanceAs (IsSeparated (pullback.snd f g))
  let C : ℕ → ModuleCat.{u} A := fun i => ModuleCat.of A (A ⊗[R] P i)
  let δ (i : ℕ) : C i →ₗ[A] C (i + 1) := (e i).baseChange A
  let H (q : ℕ) := LinearMap.ker (δ (q + 1)) ⧸
    (LinearMap.range (δ q)).comap (LinearMap.ker (δ (q + 1))).subtype
  letI (i : ℕ) : Module.Finite A (C i) := by
    letI := (hP i).1
    exact inferInstanceAs (Module.Finite A (A ⊗[R] P i))
  have htail (i : ℕ) (hi : N ≤ i) : Subsingleton (C i) := by
    letI := hN i hi
    exact inferInstanceAs (Subsingleton (A ⊗[R] P i))
  have hd (i : ℕ) : (δ (i + 1)).comp (δ i) = 0 := by
    change ((e (i + 1)).baseChange A).comp ((e i).baseChange A) = 0
    rw [← LinearMap.baseChange_comp, he i, LinearMap.baseChange_zero]
  let E₀ : LinearMap.ker (δ 0) ≃ₗ[A] F.H0 L :=
    e₀.trans (orderedH0CoverEquiv f' M' (K.affinePullback π) L)
  have hs (q : ℕ) : Nonempty (H q ≃ₗ[A] F.HSucc L q) := by
    obtain ⟨eq⟩ := es q
    obtain ⟨ec⟩ := orderedAffineCover_positive_cohomology_equiv f' M'
      (K.affinePullback π) L q
    exact ⟨eq.trans ec⟩
  classical
  let E (q : ℕ) : H q ≃ₗ[A] F.HSucc L q := Classical.choice (hs q)
  refine ⟨Module.Finite.of_surjective E₀.toLinearMap E₀.surjective,
    fun q => Module.Finite.of_surjective (E q).toLinearMap (E q).surjective, N, ?_, ?_⟩
  · intro q hq
    letI := htail (q + 1) (Nat.le_trans hq (Nat.le_succ q))
    haveI : Subsingleton (H q) := inferInstance
    exact (E q).symm.toEquiv.subsingleton
  · change (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank A (C i) : ℤ)) =
      (Module.finrank A (F.H0 L) : ℤ) +
      ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (Module.finrank A (F.HSucc L q) : ℤ)
    rw [← E₀.finrank_eq]
    have hsum :
        (∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (Module.finrank A (F.HSucc L q) : ℤ)) =
        ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (Module.finrank A (H q) : ℤ) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [(E q).finrank_eq]
    rw [hsum]
    exact (boundedComplexEulerIdentity_aux C δ N hd (fun _ => inferInstance) htail).symm

theorem twistingSheafCoefficientExtension_aux : TwistingSheafCoefficientExtension.{u} := by
  intro R A _ _ _ n
  let square := ProjSpace.coefficientExtension_isPullback R A n
  obtain ⟨P, _, hmap, _⟩ := ProjPresentation.exists_baseChange_of_isPullback square
    (ProjSpace.twistingSheafPresentation R n)
  have hP : P.toProj = 𝟙 _ := by
    apply square.hom_ext
    · exact hmap.trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact P.toProj_π.trans (Category.id_comp _).symm
  exact TwistingSheafFromPresentation.reconstruct_of_identity A n _ P hP

theorem closedImmersionEulerDifference_aux : ClosedImmersionEulerDifference.{u} :=
  ClosedImmersionKoszulAssembly.closedImmersionEulerDifference_of_koszul
    ClosedImmersionKoszul.orderedCechEulerShortExact
    ClosedImmersionKoszul.orderedCechEulerBiproductPower
    ClosedImmersionKoszul.closedImmersionKoszulSplitting

theorem closedImmersionEulerPolynomial_aux : ClosedImmersionEulerPolynomial.{u} :=
  ClosedImmersionEulerValues.closedImmersionEulerPolynomial_of_difference
    closedImmersionEulerDifference_aux

theorem locallyConstantOfBoundedEvaluations_aux : LocallyConstantOfBoundedEvaluations.{u} := by
  intro S _ Q n hdeg hloc
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨⋂ d : Fin (n + 1), {y | (Q y).eval (d.val : ℚ) = (Q x).eval (d.val : ℚ)},
    isOpen_iInter_of_finite fun d => (hloc d).isOpen_fiber _,
    Set.mem_iInter.mpr fun d => rfl, ?_⟩
  intro y hy
  rw [Set.mem_iInter] at hy
  classical
  have hcard : (Finset.univ.image (fun d : Fin (n + 1) => (d.val : ℚ))).card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Nat.cast_injective h)),
      Finset.card_univ, Fintype.card_fin]
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    (Finset.univ.image (fun d : Fin (n + 1) => (d.val : ℚ))) ?_ ?_
  · rw [hcard]
    calc (Q y - Q x).degree ≤ max (Q y).degree (Q x).degree := Polynomial.degree_sub_le _ _
      _ ≤ n := max_le (Polynomial.degree_le_of_natDegree_le (hdeg y))
          (Polynomial.degree_le_of_natDegree_le (hdeg x))
      _ < ((n + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self n
  · intro z hz
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hz
    exact hy d

#print axioms boundedComplexEulerIdentity_aux
#print axioms finiteProjectiveEulerRankLocallyConstant_aux
#print axioms projectiveFibreEulerOnSpec_aux
#print axioms twistingSheafCoefficientExtension_aux
#print axioms closedImmersionEulerDifference_aux
#print axioms closedImmersionEulerPolynomial_aux
#print axioms locallyConstantOfBoundedEvaluations_aux

end HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
