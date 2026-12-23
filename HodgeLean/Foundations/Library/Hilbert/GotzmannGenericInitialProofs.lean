module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitialDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertData
import HodgeLean.Foundations.Library.Hilbert.HomogeneousQuotientBaseChange
public import Mathlib.Algebra.MvPolynomial.PDeriv
import HodgeLean.Foundations.Library.Hilbert.HomogeneousCoordinateTransport
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannCrystallizationProofs

/-- Nested equation spaces of equal quotient dimension agree in that degree.
Source: Mathlib, Submodule.finrank_quotient_add_finrank and Submodule.eq_of_le_of_finrank_eq. -/
theorem equationSpace_eq_of_quotientHilbertFunction_eq (n d : ℕ)
    (I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (hle : I ≤ J)
    (heq : quotientHilbertFunction n I d = quotientHilbertFunction n J d) :
    equationSpace n I d = equationSpace n J d := by
  haveI : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) d)
  have hI := (equationSpace n I d).finrank_quotient_add_finrank
  have hJ := (equationSpace n J d).finrank_quotient_add_finrank
  change Module.finrank ℂ (_ ⧸ equationSpace n I d) =
    Module.finrank ℂ (_ ⧸ equationSpace n J d) at heq
  rw [heq] at hI
  exact Submodule.eq_of_le_of_finrank_eq (fun _ hg => hle hg)
    (Nat.add_left_cancel (hI.trans hJ.symm))

end HodgeLean.Foundations.Library.Hilbert.GotzmannCrystallizationProofs

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitial

open HodgeLean.Foundations.Library.Hilbert.GotzmannInitialIdeal (initialIdeal)
open HodgeLean.Foundations.Program (s2v_i2a_matrixSubstitution)

variable {n : ℕ}

/-- Intersect the principal opens for the individual monomials in a finite span.
Source: Mathlib, Ideal.span_le and nonvanishing of the two factors of a product. -/
private theorem monomialSpan_specializes_on_principal_open
    (S : Finset (Fin (n + 1) →₀ ℕ))
    (I : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hS : ∀ a ∈ S, ∃ P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ, P ≠ 0 ∧
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 → monomial a (1 : ℂ) ∈ I A) :
    ∃ P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ, P ≠ 0 ∧
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 → monomialSpan ℂ S ≤ I A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, fun A _ _ => Ideal.span_le.mpr ?_⟩
    rintro _ ⟨a, ha, _⟩
    exact (Finset.notMem_empty a ha).elim
  | @insert a S ha ih =>
    obtain ⟨P, hP, hPa⟩ := hS a (Finset.mem_insert_self a S)
    obtain ⟨Q, hQ, hQS⟩ := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    refine ⟨P * Q, mul_ne_zero hP hQ, fun A hA hpq => Ideal.span_le.mpr ?_⟩
    rw [map_mul] at hpq
    rintro _ ⟨b, hb, rfl⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hPa A hA (left_ne_zero_of_mul hpq)
    · exact hQS A hA (right_ne_zero_of_mul hpq) (Ideal.subset_span ⟨b, hb, rfl⟩)

private theorem coeffMap_comp {σ R T V : Type*}
    [CommRing R] [CommRing T] [CommRing V] (φ : R →+* T) (ψ : T →+* V) :
    (MvPolynomial.map (σ := σ) ψ).comp (MvPolynomial.map φ) =
      MvPolynomial.map (ψ.comp φ) :=
  RingHom.ext fun p => map_map φ ψ p

/-- Coefficient maps commute with simultaneous matrix substitution.
Source: Mathlib, MvPolynomial.ringHom_ext. -/
private theorem map_comp_matrixSubstitution {R T : Type*} [CommRing R] [CommRing T]
    (φ : R →+* T) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (MvPolynomial.map φ).comp (s2v_i2a_matrixSubstitution R (n + 1) B).toRingHom =
      (s2v_i2a_matrixSubstitution T (n + 1) (fun i j => φ (B i j))).toRingHom.comp
        (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [s2v_i2a_matrixSubstitution]
  · intro i
    simp [s2v_i2a_matrixSubstitution, map_sum]

private theorem map_matrixSubstitutedIdeal {R T V : Type*}
    [CommRing R] [CommRing T] [CommRing V] (φ : R →+* T) (ψ : T →+* V)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) T) (J : Ideal (MvPolynomial (Fin (n + 1)) R)) :
    (((J.map (MvPolynomial.map φ)).map
      (s2v_i2a_matrixSubstitution T (n + 1) B).toRingHom).map (MvPolynomial.map ψ)) =
      (J.map (MvPolynomial.map (ψ.comp φ))).map
        (s2v_i2a_matrixSubstitution V (n + 1) (fun i j => ψ (B i j))).toRingHom := by
  rw [Ideal.map_map _ (MvPolynomial.map ψ), map_comp_matrixSubstitution, ← Ideal.map_map,
    Ideal.map_map (MvPolynomial.map φ) (MvPolynomial.map ψ), coeffMap_comp]

private theorem exists_integral_initial_lift {σ R K : Type*}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) (a : σ →₀ ℕ)
    (ha : monomial a (1 : K) ∈ initialIdeal m (I.map
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ K)))) :
    ∃ g ∈ I, g ≠ 0 ∧ m.degree g = a := by
  classical
  obtain ⟨f, hfI, hf, hfa⟩ :=
    (GotzmannInitialIdeal.mem_initialIdeal_monomial_iff m _ a).mp ha
  let U := (nonZeroDivisors R).map (C (σ := σ))
  obtain ⟨⟨g, t⟩, hgt⟩ := (IsLocalization.mem_map_algebraMap_iff U
    (MvPolynomial (σ) K)).mp hfI
  obtain ⟨s, hs, hst⟩ := t.property
  have hsK : algebraMap R K s ≠ 0 :=
    fun hz => nonZeroDivisors.ne_zero hs ((IsFractionRing.injective R K) (hz.trans (map_zero _).symm))
  let F : MvPolynomial (σ) K := MvPolynomial.map (algebraMap R K) g
  have hF : f * C (algebraMap R K s) = F := by
    simpa only [F, MvPolynomial.algebraMap_def, ← hst, map_C] using hgt
  have hsC : C (σ := σ) (algebraMap R K s) ≠ 0 :=
    fun hz => hsK (C_injective _ _ (hz.trans C_0.symm))
  have hFa : m.degree F = a := by
    rw [← hF, m.degree_mul hf hsC, m.degree_C, add_zero, hfa]
  have hFne : F ≠ 0 := hF ▸ mul_ne_zero hf hsC
  have hsupport : F.support = g.val.support := by
    ext b
    simp only [mem_support_iff, F, coeff_map]
    exact not_congr ⟨fun hz => IsFractionRing.injective R K (hz.trans (map_zero _).symm),
      fun hz => hz ▸ map_zero _⟩
  have hg : g.val ≠ 0 := by
    intro hz
    exact hFne (by simp only [F, hz, map_zero])
  refine ⟨g.val, g.property, hg, m.toSyn.injective (le_antisymm ?_ ?_)⟩
  · apply m.degree_le_iff.mpr
    intro b hb
    rw [← hFa]
    exact m.le_degree (hsupport.symm ▸ hb)
  · rw [← hFa]
    apply m.degree_le_iff.mpr
    intro b hb
    exact m.le_degree (hsupport ▸ hb)

/-- Finite generic initial generators survive on a principal open set.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (generic coordinates). -/
theorem initialIdeal_specialize_generators_aux (m : MonomialOrder (Fin (n + 1)))
    (K : Type*) [Field K] [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (S : Finset (Fin (n + 1) →₀ ℕ))
    (hS : monomialSpan K S = initialIdeal m (genericMatrixTransform n K J)) :
    ∃ P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ, P ≠ 0 ∧
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
          monomialSpan ℂ S ≤
            initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom) := by
  classical
  let R := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j => X (i, j)
  let I := (J.map (MvPolynomial.map (C : ℂ →+* R))).map
    (s2v_i2a_matrixSubstitution R (n + 1) B).toRingHom
  have hmap : I.map (algebraMap (MvPolynomial (Fin (n + 1)) R)
      (MvPolynomial (Fin (n + 1)) K)) = genericMatrixTransform n K J := by
    rw [MvPolynomial.algebraMap_def]
    exact map_matrixSubstitutedIdeal C (algebraMap R K) B J
  apply monomialSpan_specializes_on_principal_open
  intro a ha
  have hmono : monomial a (1 : K) ∈ initialIdeal m (genericMatrixTransform n K J) := by
    rw [← hS]
    exact Ideal.subset_span ⟨a, ha, rfl⟩
  rw [← hmap] at hmono
  obtain ⟨g, hgI, hg, hga⟩ := exists_integral_initial_lift m I a hmono
  have hcoeff : g.coeff a ≠ 0 := hga ▸ m.coeff_degree_ne_zero_iff.mpr hg
  refine ⟨g.coeff a, hcoeff, ?_⟩
  intro A _ hA
  let φ : R →+* ℂ := eval (fun ij => A ij.1 ij.2)
  let p := MvPolynomial.map φ g
  have hφB : (fun i j => φ (B i j)) = A :=
    funext fun i => funext fun j => eval_X (i, j)
  have hφC : φ.comp C = RingHom.id ℂ := RingHom.ext fun c => eval_C c
  have hmapId : MvPolynomial.map (σ := Fin (n + 1)) (RingHom.id ℂ) = RingHom.id _ :=
    RingHom.ext map_id
  have hpI : p ∈ J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom := by
    have hh := Ideal.mem_map_of_mem (MvPolynomial.map φ) hgI
    change p ∈ I.map (MvPolynomial.map φ) at hh
    have hspecialize := map_matrixSubstitutedIdeal (C : ℂ →+* R) φ B J
    change I.map (MvPolynomial.map φ) = _ at hspecialize
    rw [hspecialize, hφB, hφC, hmapId, Ideal.map_id] at hh
    exact hh
  have hpcoeff : p.coeff a ≠ 0 := by simpa only [p, coeff_map] using hA
  have hle : m.toSyn (m.degree p) ≤ m.toSyn a := m.degree_le_iff.mpr (by
    intro b hb
    rw [← hga]
    apply m.le_degree
    rw [mem_support_iff] at hb ⊢
    simp only [p, coeff_map] at hb
    exact fun hz => hb (by rw [hz, map_zero]))
  exact (GotzmannInitialIdeal.mem_initialIdeal_monomial_iff m _ a).mpr
    ⟨p, hpI, fun hz => hpcoeff (by rw [hz]; rfl),
      m.toSyn.injective (le_antisymm hle (m.le_degree (mem_support_iff.mpr hpcoeff)))⟩

/-- For a monomial span, membership of a unit monomial depends only on its exponent.
Source: Mathlib, MvPolynomial.mem_ideal_span_monomial_image. -/
private theorem monomial_mem_monomialSpan_iff {σ k : Type*} [Field k]
    (S : Finset (σ →₀ ℕ)) (a : σ →₀ ℕ) :
    monomial a (1 : k) ∈ monomialSpan k S ↔ ∃ b ∈ S, b ≤ a := by
  classical
  have ha : a ∈ (monomial a (1 : k)).support :=
    mem_support_iff.mpr (by simp)
  constructor
  · intro h
    exact mem_ideal_span_monomial_image.mp h a ha
  · intro h
    apply mem_ideal_span_monomial_image.mpr
    intro c hc
    have hca : c = a := by
      by_contra hne
      exact (mem_support_iff.mp hc) (by rw [coeff_monomial, if_neg (Ne.symm hne)])
    exact hca.symm ▸ h

/-- Over every field the degree quotient of a monomial span counts the same exponents.
Source: Mathlib, Module.finrank_eq_nat_card_basis and MvPolynomial.mem_ideal_span_monomial_image. -/
theorem monomialSpan_degree_quotient_finrank {σ k : Type*} [Field k]
    (m : MonomialOrder σ) (S : Finset (σ →₀ ℕ)) (d : ℕ) :
    let V := homogeneousSubmodule σ k d
    Module.finrank k (V ⧸ ((monomialSpan k S).restrictScalars k).comap V.subtype) =
      Nat.card {a : σ →₀ ℕ // a.degree = d ∧ ¬ ∃ b ∈ S, b ≤ a} := by
  classical
  have hhom : (monomialSpan k S).IsHomogeneous (homogeneousSubmodule σ k) := by
    unfold monomialSpan
    refine Ideal.homogeneous_span (homogeneousSubmodule σ k) _ ?_
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a.degree, isHomogeneous_monomial 1 rfl⟩
  have hmem (a : σ →₀ ℕ) :
      monomial a (1 : k) ∈ initialIdeal m (monomialSpan k S) ↔
        monomial a (1 : k) ∈ monomialSpan k S := by
    rw [GotzmannInitialIdeal.mem_initialIdeal_monomial_iff]
    constructor
    · rintro ⟨f, hf, hf0, rfl⟩
      apply (monomial_mem_monomialSpan_iff S _).mpr
      exact mem_ideal_span_monomial_image.mp hf _ (m.degree_mem_support hf0)
    · intro ha
      refine ⟨_, ha, fun hz => one_ne_zero (monomial_eq_zero.mp hz), ?_⟩
      rw [m.degree_monomial, if_neg one_ne_zero]
  obtain ⟨B, _⟩ :=
    GotzmannInitialIdeal.initialIdeal_degree_quotient_basis_aux m (monomialSpan k S) hhom d
  have hset :
      {a : σ →₀ ℕ | a.degree = d ∧
        monomial a (1 : k) ∉ initialIdeal m (monomialSpan k S)} =
      {a : σ →₀ ℕ | a.degree = d ∧ ¬ ∃ b ∈ S, b ≤ a} := by
    ext a
    simp only [Set.mem_setOf_eq, hmem, monomial_mem_monomialSpan_iff]
  exact (Module.finrank_eq_nat_card_basis B).trans
    (congrArg (fun T : Set (σ →₀ ℕ) => Nat.card T) hset)

#print axioms monomialSpan_degree_quotient_finrank

private theorem map_homogeneous_ideal {σ k L : Type*} [Field k] [Field L]
    (f : MvPolynomial σ k →+* MvPolynomial σ L)
    (hf : ∀ d p, p.IsHomogeneous d → (f p).IsHomogeneous d)
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    (I.map f).IsHomogeneous (homogeneousSubmodule σ L) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (homogeneousSubmodule σ k) I).mp hI
  rw [hS, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := p.2
  exact ⟨d, hf d p hd⟩

private theorem matrixSubstitution_homogeneous {k : Type*} [Field k]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k) {d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) k} (hp : p.IsHomogeneous d) :
    (s2v_i2a_matrixSubstitution k (n + 1) A p).IsHomogeneous d := by
  have h (i : Fin (n + 1)) :
      (∑ j, C (A i j) * X j : MvPolynomial (Fin (n + 1)) k).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j _
    exact isHomogeneous_C_mul_X _ _
  simpa only [one_mul, s2v_i2a_matrixSubstitution] using hp.aeval _ h

private theorem matrixSubstitution_degree_quotient_finrank {k : Type*} [Field k]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (hA : IsUnit A.det)
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (d : ℕ) :
    let V := homogeneousSubmodule (Fin (n + 1)) k d
    let I' := I.map (s2v_i2a_matrixSubstitution k (n + 1) A).toRingHom
    Module.finrank k (V ⧸ (I'.restrictScalars k).comap V.subtype) =
      Module.finrank k (V ⧸ (I.restrictScalars k).comap V.subtype) := by
  let V := homogeneousSubmodule (Fin (n + 1)) k d
  let E := HodgeLean.Foundations.Program.s2v_i2a_matrixCoordinateEquiv k (n + 1) A hA
  let F : V ≃ₗ[k] V :=
    { toFun := fun p => ⟨E p, matrixSubstitution_homogeneous A p.property⟩
      invFun := fun p => ⟨E.symm p, matrixSubstitution_homogeneous A⁻¹ p.property⟩
      left_inv := fun p => Subtype.ext (E.symm_apply_apply p)
      right_inv := fun p => Subtype.ext (E.apply_symm_apply p)
      map_add' := fun p q => by
        apply Subtype.ext
        change E (p.val + q.val) = E p.val + E q.val
        exact map_add E _ _
      map_smul' := fun c p => by
        apply Subtype.ext
        change E (c • p.val) = c • E p.val
        exact map_smul E _ _ }
  let L := (I.restrictScalars k).comap V.subtype
  let R := ((I.map E.toRingHom).restrictScalars k).comap V.subtype
  have hmap : L.map F.toLinearMap = R := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact Ideal.mem_map_of_mem E.toRingHom hq
    · intro hp
      obtain ⟨q, hq, heq⟩ :=
        (Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective).mp (show p.val ∈ _ from hp)
      change E q = p.val at heq
      have hinv : E.symm p.val = q := by rw [← heq, E.symm_apply_apply]
      exact ⟨F.symm p, show E.symm p.val ∈ I from hinv.symm ▸ hq, F.apply_symm_apply p⟩
  exact (Submodule.Quotient.equiv L R F hmap).finrank_eq.symm

/-- Generic initial generators give the source Hilbert function over the ground field.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (initial ideals and Hilbert functions). -/
theorem genericGenerators_quotientHilbertFunction_aux (m : MonomialOrder (Fin (n + 1)))
    (K : Type*) [Field K] [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (S : Finset (Fin (n + 1) →₀ ℕ))
    (hS : monomialSpan K S = initialIdeal m (genericMatrixTransform n K J)) (e : ℕ) :
    quotientHilbertFunction n (monomialSpan ℂ S) e = quotientHilbertFunction n J e := by
  classical
  let R := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ
  letI : Algebra ℂ K := ((algebraMap R K).comp (C : ℂ →+* R)).toAlgebra
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j => X (i, j)
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j => algebraMap R K (B i j)
  let ev : R →+* ℂ := eval fun ij => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ij.1 ij.2
  have hev : B.map ev = 1 := by
    apply Matrix.ext
    intro i j
    change eval _ (X (i, j)) = _
    rw [eval_X]
  have hB : B.det ≠ 0 := by
    intro hz
    have hdet := ev.map_det B
    change ev B.det = (B.map ev).det at hdet
    rw [hz, map_zero, hev, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  have hG : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    have hdet : algebraMap R K B.det = G.det := (algebraMap R K).map_det B
    rw [← hdet]
    exact fun hz => hB (IsFractionRing.injective R K (hz.trans (map_zero _).symm))
  let J' := J.map (MvPolynomial.map (algebraMap ℂ K))
  have hJ' : J'.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
    map_homogeneous_ideal _ (fun _ _ hp => hp.map _) J hJ
  have hT : (genericMatrixTransform n K J).IsHomogeneous
      (homogeneousSubmodule (Fin (n + 1)) K) :=
    map_homogeneous_ideal _ (fun _ _ hp => matrixSubstitution_homogeneous G hp) J' hJ'
  obtain ⟨E⟩ := homogeneous_quotient_baseChange_comparison (A := K) e J hJ
  have hbase := E.finrank_eq
  rw [Module.finrank_baseChange] at hbase
  let V := homogeneousSubmodule (Fin (n + 1)) K e
  have hcount :
      quotientHilbertFunction n (monomialSpan ℂ S) e =
        Module.finrank K (V ⧸ ((monomialSpan K S).restrictScalars K).comap V.subtype) :=
    (monomialSpan_degree_quotient_finrank (k := ℂ) m S e).trans
      (monomialSpan_degree_quotient_finrank (k := K) m S e).symm
  rw [hcount, hS]
  exact (GotzmannInitialIdeal.initialIdeal_degree_quotient_finrank m _ hT e).trans
    ((matrixSubstitution_degree_quotient_finrank G hG J' e).trans hbase.symm)

#print axioms genericGenerators_quotientHilbertFunction_aux

/-- A variable shift differentiates the leading monomial before any term supported
on the original polynomial can contribute.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (strong stability). -/
theorem degree_X_mul_pderiv_sub {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (m : MonomialOrder σ) (f g : MvPolynomial σ R) (hgf : g.support ⊆ f.support)
    (i j : σ) (hij : m.toSyn (Finsupp.single j 1) < m.toSyn (Finsupp.single i 1))
    (hf : f ≠ 0) (hj : 0 < m.degree f j) :
    m.degree (X i * pderiv j f - g) =
      m.degree f - Finsupp.single j 1 + Finsupp.single i 1 := by
  classical
  let a := m.degree f
  let b := a - Finsupp.single j 1
  have hle : Finsupp.single j 1 ≤ a := by
    intro k
    by_cases hk : k = j
    · subst k
      simpa only [Finsupp.single_eq_same] using (show 1 ≤ a j from hj)
    · simp only [Finsupp.single_eq_of_ne hk, zero_le]
  have hab : b + Finsupp.single j 1 = a := tsub_add_cancel_of_le hle
  have hcoeff : (pderiv j f).coeff b ≠ 0 := by
    rw [coeff_pderiv, hab]
    exact mul_ne_zero ((m.coeff_degree_ne_zero_iff).mpr hf) (by exact_mod_cast Nat.succ_ne_zero (b j))
  have hd : m.degree (pderiv j f) = b := by
    apply m.toSyn.injective
    apply le_antisymm
    · apply m.degree_le_iff.mpr
      intro c hc
      have hfc : f.coeff (c + Finsupp.single j 1) ≠ 0 := by
        intro hz
        exact (mem_support_iff.mp hc) (by rw [coeff_pderiv, hz, zero_mul])
      apply (add_le_add_iff_right (m.toSyn (Finsupp.single j 1))).mp
      rw [← map_add, ← map_add, hab]
      exact m.le_degree (mem_support_iff.mpr hfc)
    · exact m.le_degree (mem_support_iff.mpr hcoeff)
  have hshift : m.toSyn a < m.toSyn (b + Finsupp.single i 1) := by
    calc
      m.toSyn a = m.toSyn b + m.toSyn (Finsupp.single j 1) := by rw [← map_add, hab]
      _ < m.toSyn b + m.toSyn (Finsupp.single i 1) := add_lt_add_right hij _
      _ = m.toSyn (b + Finsupp.single i 1) := (map_add _ _ _).symm
  have hmul : m.degree (X i * pderiv j f) = b + Finsupp.single i 1 := by
    rw [m.degree_mul, m.degree_X, hd, add_comm]
    · exact X_ne_zero _
    · exact fun hz => hcoeff (congrArg (fun p : MvPolynomial σ R => p.coeff b) hz)
  have hg : m.toSyn (m.degree g) ≤ m.toSyn a :=
    m.degree_le_iff.mpr fun c hc => m.le_degree (hgf hc)
  rw [m.degree_sub_of_lt (show m.toSyn (m.degree g) < m.toSyn (m.degree (X i * pderiv j f)) by
    rw [hmul]
    exact hg.trans_lt hshift), hmul]

#print axioms degree_X_mul_pderiv_sub

/-- The universal coordinate substitution in the polynomial ring on both sets of variables. -/
private def flatGenericSubstitution (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) ℂ :=
  aeval fun r => ∑ s, X (.inr (r, s)) * X (.inl s)

/-- The infinitesimal variable shift and the inverse shift of its matrix column. -/
private def flatGenericShift (i j : Fin (n + 1)) :
    Derivation ℂ
      (MvPolynomial (Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) ℂ)
      (MvPolynomial (Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) ℂ) :=
  mkDerivation ℂ (Sum.elim
    (fun s => if s = j then X (.inl i) else 0)
    (fun rs => if rs.2 = i then -X (.inr (rs.1, j)) else 0))

private theorem flatGenericShift_substitution (i j : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) ℂ) :
    flatGenericShift i j (flatGenericSubstitution n f) = 0 := by
  classical
  have hX (r : Fin (n + 1)) :
      flatGenericShift i j (flatGenericSubstitution n (X r)) = 0 := by
    simp only [flatGenericSubstitution, aeval_X, map_sum, Derivation.leibniz,
      smul_eq_mul, flatGenericShift, mkDerivation_X, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [neg_mul, mul_neg, mul_comm]
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [flatGenericSubstitution, aeval_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p r hp =>
    rw [map_mul, Derivation.leibniz, hX, hp, smul_zero, smul_zero, add_zero]

private theorem flatGenericShift_mem_map (i j : Fin (n + 1))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    {f : MvPolynomial (Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) ℂ}
    (hf : f ∈ J.map (flatGenericSubstitution n).toRingHom) :
    flatGenericShift i j f ∈ J.map (flatGenericSubstitution n).toRingHom := by
  let S := (flatGenericSubstitution n).toRingHom '' (J : Set _)
  have hspan : Ideal.span S = J.map (flatGenericSubstitution n).toRingHom := by
    change Ideal.span ((flatGenericSubstitution n).toRingHom '' (J : Set _)) = _
    rw [← Ideal.map_span, Ideal.span_eq]
  rw [← hspan] at hf ⊢
  change f ∈ Submodule.span _ S at hf
  induction hf using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨q, _, rfl⟩
    change flatGenericShift i j (flatGenericSubstitution n q) ∈ Ideal.span S
    rw [flatGenericShift_substitution]
    exact (Ideal.span S).zero_mem
  | zero =>
    rw [map_zero]
    exact (Ideal.span S).zero_mem
  | add p q _ _ hp hq =>
    rw [map_add]
    exact (Ideal.span S).add_mem hp hq
  | smul r p hp hdp =>
    change flatGenericShift i j (r * p) ∈ Ideal.span S
    rw [Derivation.leibniz]
    exact (Ideal.span S).add_mem ((Ideal.span S).smul_mem r hdp)
      (by
        rw [smul_eq_mul, mul_comm]
        exact (Ideal.span S).mul_mem_left _ hp)

#print axioms flatGenericShift_mem_map

private theorem flatGenericShift_transport (i j : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ)) :
    let E := sumRingEquiv ℂ (Fin (n + 1)) (Fin (n + 1) × Fin (n + 1))
    ∃ g, g.support ⊆ f.support ∧
      E (flatGenericShift i j (E.symm f)) = X i * pderiv j f - g := by
  classical
  let E := sumRingEquiv ℂ (Fin (n + 1)) (Fin (n + 1) × Fin (n + 1))
  let D := mkDerivation ℂ (fun rs : Fin (n + 1) × Fin (n + 1) =>
    if rs.2 = i then (X (rs.1, j) : MvPolynomial _ ℂ) else 0)
  let F := mkDerivation ℂ (Sum.elim
    (fun _ : Fin (n + 1) => 0)
    (fun rs : Fin (n + 1) × Fin (n + 1) =>
      if rs.2 = i then (X (Sum.inr (rs.1, j)) : MvPolynomial (Fin (n + 1) ⊕ _) ℂ) else 0))
  have hshift : flatGenericShift i j =
      (X (Sum.inl i) : MvPolynomial (Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) ℂ) •
        pderiv (Sum.inl j) - F := by
    apply derivation_ext
    intro v
    change flatGenericShift i j (X v) = X (Sum.inl i) * pderiv (Sum.inl j) (X v) - F (X v)
    cases v with
    | inl v =>
      by_cases hv : v = j
      · subst v
        simp [flatGenericShift, F]
      · have hne : (Sum.inl v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) ≠
            Sum.inl j := fun h => hv (Sum.inl.inj h)
        simp [flatGenericShift, F, hv, pderiv_X_of_ne hne]
    | inr v =>
      have hne : (Sum.inr v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) ≠
          Sum.inl j := Sum.inr_ne_inl
      by_cases hv : v.2 = i <;> simp [flatGenericShift, F, hv, pderiv_X_of_ne hne]
  have hC : ∀ c, E (F (E.symm (C c))) = C (D c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C r =>
      simp [E, derivation_C]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p v hp =>
      simp only [map_mul, E, sumRingEquiv_symm_C_X, Derivation.leibniz, smul_eq_mul,
        map_add, F, D, mkDerivation_X, Sum.elim_inr, apply_ite, map_zero,
        sumRingEquiv_X_inr] at hp ⊢
      rw [RingEquiv.apply_symm_apply, hp]
  have hX (v : Fin (n + 1)) : F (E.symm (X v)) = 0 := by
    simp [E, F]
  have hpow (v : Fin (n + 1)) (k : ℕ) : F (E.symm (X v ^ k)) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ, map_mul, Derivation.leibniz, hX, ih, smul_zero, add_zero]
  have hprod (b : Fin (n + 1) →₀ ℕ) :
      F (E.symm (∏ v ∈ b.support, X v ^ b v)) = 0 := by
    induction b.support using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      simp only [Finset.prod_insert hv, map_mul, Derivation.leibniz, hpow, ih,
        smul_zero, add_zero]
  have hmono (b : Fin (n + 1) →₀ ℕ) c :
      E (F (E.symm (monomial b c))) = monomial b (D c) := by
    let p : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) :=
      ∏ v ∈ b.support, X v ^ b v
    have hp : F (E.symm p) = 0 := hprod b
    change E (F (E.symm (monomial b c))) = monomial b (D c)
    rw [monomial_eq, monomial_eq]
    change E (F (E.symm (C c * p))) = C (D c) * p
    rw [map_mul, Derivation.leibniz, hp, smul_zero, zero_add, smul_eq_mul, map_mul,
      RingEquiv.apply_symm_apply, hC, mul_comm]
  let g := ∑ b ∈ f.support, monomial b (D (f.coeff b))
  refine ⟨g, ?_, ?_⟩
  · intro b hb
    by_contra hbf
    exact (mem_support_iff.mp hb) (by
      simp only [g, coeff_sum, coeff_monomial]
      exact Finset.sum_eq_zero fun c hc =>
        if_neg (fun he => hbf (by simpa only [← he] using hc)))
  · have hg : E (F (E.symm f)) = g := by
      conv_lhs => rw [← support_sum_monomial_coeff f]
      simp only [map_sum, hmono, g]
    rw [hshift, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, map_sub, map_mul,
      hg, ← pderiv_sumRingEquiv, RingEquiv.apply_symm_apply, sumRingEquiv_X_inl]

private theorem genericShift_mem_matrixSubstitutedIdeal (i j : Fin (n + 1))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    let R := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun r s => X (r, s)
    let I := (J.map (MvPolynomial.map (C : ℂ →+* R))).map
      (s2v_i2a_matrixSubstitution R (n + 1) B).toRingHom
    ∀ f ∈ I, ∃ g, g.support ⊆ f.support ∧ X i * pderiv j f - g ∈ I := by
  classical
  dsimp only
  intro f hf
  let E := sumRingEquiv ℂ (Fin (n + 1)) (Fin (n + 1) × Fin (n + 1))
  let R := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun r s => X (r, s)
  let I := (J.map (MvPolynomial.map (C : ℂ →+* R))).map
    (s2v_i2a_matrixSubstitution R (n + 1) B).toRingHom
  let L := J.map (flatGenericSubstitution n).toRingHom
  have hcomp : E.toRingHom.comp (flatGenericSubstitution n).toRingHom =
      (s2v_i2a_matrixSubstitution R (n + 1) B).toRingHom.comp
        (MvPolynomial.map (C : ℂ →+* R)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [E, R, flatGenericSubstitution, s2v_i2a_matrixSubstitution]
    · intro r
      simp [E, B, flatGenericSubstitution, s2v_i2a_matrixSubstitution, map_sum]
  have hmap : L.map E.toRingHom = I := by
    change (J.map (flatGenericSubstitution n).toRingHom).map E.toRingHom = I
    rw [Ideal.map_map, hcomp, ← Ideal.map_map]
  have hpre : E.symm f ∈ L := by
    change f ∈ I at hf
    rw [← hmap] at hf
    obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective).mp hf
    change E.symm (E q) ∈ L
    rw [RingEquiv.symm_apply_apply]
    exact hq
  obtain ⟨g, hsupport, hshift⟩ := flatGenericShift_transport i j f
  change E (flatGenericShift i j (E.symm f)) = _ at hshift
  refine ⟨g, hsupport, ?_⟩
  change X i * pderiv j f - g ∈ I
  rw [← hshift, ← hmap]
  exact Ideal.mem_map_of_mem E.toRingHom (flatGenericShift_mem_map i j J hpre)

#print axioms genericShift_mem_matrixSubstitutedIdeal

/-- A nonzero polynomial on complex matrix space is nonzero at some invertible matrix. -/
theorem exists_invertible_matrix_on_principal_open (n : ℕ)
    (P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) (hP : P ≠ 0) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      A.det ≠ 0 ∧ eval (fun ij => A ij.1 ij.2) P ≠ 0 := by
  classical
  let B : Matrix (Fin (n + 1)) (Fin (n + 1))
      (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) := fun i j => X (i, j)
  have hdet (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      eval (fun ij => A ij.1 ij.2) B.det = A.det := by
    let ev := eval (fun ij : Fin (n + 1) × Fin (n + 1) => A ij.1 ij.2)
    have hmap : B.map ev = A := by
      apply Matrix.ext
      intro i j
      exact eval_X (i, j)
    exact (ev.map_det B).trans (congrArg Matrix.det hmap)
  have hB : B.det ≠ 0 := by
    intro hz
    have h := hdet 1
    rw [hz, map_zero, Matrix.det_one] at h
    exact zero_ne_one h
  have hpoint : ∃ x : Fin (n + 1) × Fin (n + 1) → ℂ, eval x (B.det * P) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hB hP (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  obtain ⟨x, hx⟩ := hpoint
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j => x (i, j)
  change eval (fun ij => A ij.1 ij.2) (B.det * P) ≠ 0 at hx
  rw [map_mul, hdet A] at hx
  exact ⟨A, (mul_ne_zero_iff.mp hx).1, (mul_ne_zero_iff.mp hx).2⟩

#print axioms exists_invertible_matrix_on_principal_open

/-- The initial ideal of a homogeneous ideal is constant on a principal open of matrix space.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (generic coordinates). -/
private theorem monomialSpan_eq_on_principal_open (n : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ (S : Finset (Fin (n + 1) →₀ ℕ))
      (P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ), P ≠ 0 ∧
      monomialSpan (FractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ)) S =
        initialIdeal m (genericMatrixTransform n _ J) ∧
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
          initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom) =
            monomialSpan ℂ S := by
  classical
  let K := FractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ)
  let I := genericMatrixTransform n K J
  let E : Set (Fin (n + 1) →₀ ℕ) := {a | ∃ f ∈ I, f ≠ 0 ∧ m.degree f = a}
  let u : (Fin (n + 1) →₀ ℕ) → MvPolynomial (Fin (n + 1)) K :=
    fun a => monomial a 1
  have hfg : (Ideal.span (u '' E)).FG :=
    (Ideal.span (u '' E)).fg_of_isNoetherianRing
  obtain ⟨F, hF, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  let a (f : F) := (hF f.property).choose
  have ha (f : F) : u (a f) = f.val := (hF f.property).choose_spec.2
  let S := Finset.univ.image a
  have hS : monomialSpan K S =
      GotzmannInitialIdeal.initialIdeal m I := by
    change Ideal.span (u '' (S : Set _)) = Ideal.span (u '' E)
    change Ideal.span (u '' E) = Ideal.span (F : Set _) at hspan
    rw [hspan]
    congr 1
    ext f
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (show b ∈ S from hb)
      exact (ha q).symm ▸ q.property
    · intro hf
      exact ⟨a ⟨f, hf⟩, Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, rfl⟩,
        ha ⟨f, hf⟩⟩
  obtain ⟨P, hP, hspecial⟩ :=
    initialIdeal_specialize_generators_aux m K J S hS
  let M := monomialSpan ℂ S
  have hM : M.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨b, _, rfl⟩
    exact ⟨b.degree, isHomogeneous_monomial 1 rfl⟩
  refine ⟨S, P, hP, hS, fun A hA hAP => ?_⟩
  let g := HodgeLean.Foundations.Program.s2v_i2a_matrixCoordinateEquiv
    ℂ (n + 1) A (isUnit_iff_ne_zero.mpr hA)
  have hg : ∀ e f, f.IsHomogeneous e →
      (g f).IsHomogeneous e ∧ (g.symm f).IsHomogeneous e := by
    intro e f hf
    exact ⟨matrixSubstitution_homogeneous A hf, matrixSubstitution_homogeneous A⁻¹ hf⟩
  let L := J.map g.toRingHom
  let N := GotzmannInitialIdeal.initialIdeal m L
  have hL : L.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    homogeneous_ideal_map_homogeneous g.toAlgHom (fun e f hf => (hg e f hf).1) J hJ
  have hN := (GotzmannInitialIdeal.initialIdeal_data m L).1
  have hle : M ≤ N := hspecial A hA hAP
  change N = M
  apply le_antisymm _ hle
  intro f hf
  apply (mem_iff_homogeneousComponent_mem hM f).mpr
  intro e
  have hq : quotientHilbertFunction n M e = quotientHilbertFunction n N e :=
    (genericGenerators_quotientHilbertFunction_aux m K J hJ S hS e).trans
      (((GotzmannInitialIdeal.initialIdeal_degree_quotient_finrank m L hL e :
        quotientHilbertFunction n N e = quotientHilbertFunction n L e).trans
          (homogeneous_map_hilbertFunction g hg J e)).symm)
  let p : homogeneousSubmodule (Fin (n + 1)) ℂ e :=
    ⟨homogeneousComponent e f, homogeneousComponent_mem e f⟩
  have hp : p ∈ equationSpace n N e :=
    (mem_iff_homogeneousComponent_mem hN f).mp hf e
  rw [← GotzmannCrystallizationProofs.equationSpace_eq_of_quotientHilbertFunction_eq n e M N hle hq] at hp
  exact hp

/-- The initial ideal of a homogeneous ideal is constant on a principal open of matrix space.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (generic coordinates). -/
theorem initialIdeal_eq_on_principal_open (n : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ (M : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
      (P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ), P ≠ 0 ∧
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
          GotzmannInitialIdeal.initialIdeal m
            (J.map (HodgeLean.Foundations.Program.s2v_i2a_matrixSubstitution
              ℂ (n + 1) A).toRingHom) = M := by
  obtain ⟨S, P, hP, _, hS⟩ := monomialSpan_eq_on_principal_open n m J hJ
  exact ⟨monomialSpan ℂ S, P, hP, hS⟩

/-- A generic initial ideal over the complex numbers is strongly stable.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (Borel fixedness and strong stability). -/
theorem genericInitial_stronglyStable_aux (m : MonomialOrder (Fin (n + 1)))
    (horder : ∀ i j : Fin (n + 1), i < j →
      m.toSyn (Finsupp.single j 1) < m.toSyn (Finsupp.single i 1))
    (J M : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ)
    (hP : P ≠ 0)
    (hgeneric : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
        initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom) = M)
    (a : Fin (n + 1) →₀ ℕ) (ha : monomial a (1 : ℂ) ∈ M)
    (i j : Fin (n + 1)) (hij : i < j) (hj : 0 < a j) :
    monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M := by
  classical
  let R := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ
  let K := FractionRing R
  obtain ⟨S, Q, hQ, hS, hopen⟩ := monomialSpan_eq_on_principal_open n m J hJ
  obtain ⟨A, hA, hAPQ⟩ := exists_invertible_matrix_on_principal_open n (P * Q)
    (mul_ne_zero hP hQ)
  rw [map_mul] at hAPQ
  obtain ⟨hAP, hAQ⟩ := mul_ne_zero_iff.mp hAPQ
  have hM := (hgeneric A hA hAP).symm.trans (hopen A hA hAQ)
  rw [hM] at ha ⊢
  have haK : monomial a (1 : K) ∈ initialIdeal m (genericMatrixTransform n K J) := by
    rw [← hS]
    exact (monomial_mem_monomialSpan_iff S a).mpr ((monomial_mem_monomialSpan_iff S a).mp ha)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun r s => X (r, s)
  let I := (J.map (MvPolynomial.map (C : ℂ →+* R))).map
    (s2v_i2a_matrixSubstitution R (n + 1) B).toRingHom
  have hmap : I.map (algebraMap (MvPolynomial (Fin (n + 1)) R)
      (MvPolynomial (Fin (n + 1)) K)) = genericMatrixTransform n K J := by
    rw [MvPolynomial.algebraMap_def]
    exact map_matrixSubstitutedIdeal C (algebraMap R K) B J
  rw [← hmap] at haK
  obtain ⟨f, hfI, hf, hfa⟩ := exists_integral_initial_lift m I a haK
  obtain ⟨g, hgf, hgI⟩ := genericShift_mem_matrixSubstitutedIdeal i j J f hfI
  let p := X i * pderiv j f - g
  let b := a - Finsupp.single j 1 + Finsupp.single i 1
  have hpdeg : m.degree p = b := by
    simpa only [p, b, hfa] using
      degree_X_mul_pderiv_sub m f g hgf i j (horder i j hij) hf (hfa.symm ▸ hj)
  have hb : b ≠ 0 := by
    intro hz
    have hbi := congrArg (fun c : Fin (n + 1) →₀ ℕ => c i) hz
    simp [b, Finsupp.add_apply] at hbi
  let q := MvPolynomial.map (algebraMap R K) p
  have hqI : q ∈ genericMatrixTransform n K J := by
    rw [← hmap, MvPolynomial.algebraMap_def]
    exact Ideal.mem_map_of_mem _ hgI
  have hp : p ≠ 0 := by
    intro hz
    exact hb (hpdeg.symm.trans (hz ▸ m.degree_zero))
  have hcoeff : q.coeff b ≠ 0 := by
    rw [show q.coeff b = algebraMap R K (p.coeff b) from coeff_map _ _ _]
    exact fun hz => (hpdeg ▸ m.coeff_degree_ne_zero_iff.mpr hp)
      (IsFractionRing.injective R K (hz.trans (map_zero _).symm))
  have hqdeg : m.degree q = b := by
    apply m.toSyn.injective
    refine le_antisymm (m.degree_le_iff.mpr ?_) (m.le_degree (mem_support_iff.mpr hcoeff))
    intro c hc
    rw [← hpdeg]
    apply m.le_degree
    rw [mem_support_iff] at hc ⊢
    exact fun hz => hc (by simp only [q, coeff_map, hz, map_zero])
  apply (monomial_mem_monomialSpan_iff S b).mpr
  apply (monomial_mem_monomialSpan_iff (k := K) S b).mp
  rw [hS]
  exact (GotzmannInitialIdeal.mem_initialIdeal_monomial_iff m _ b).mpr
    ⟨q, hqI, fun hz => hcoeff (by rw [hz]; rfl), hqdeg⟩

/-- An invertible specialization on the generic open gives homogeneous coordinates
whose initial ideal is strongly stable.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (generic coordinates). -/
theorem exists_homogeneous_coordinates_with_strongly_stable_initialIdeal
    (m : MonomialOrder (Fin (n + 1)))
    (horder : ∀ i j : Fin (n + 1), i < j →
      m.toSyn (Finsupp.single j 1) < m.toSyn (Finsupp.single i 1))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ g : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ,
      (∀ e f, f.IsHomogeneous e →
        (g f).IsHomogeneous e ∧ (g.symm f).IsHomogeneous e) ∧
      (let M := initialIdeal m (J.map g.toRingHom)
       ∀ a : Fin (n + 1) →₀ ℕ, monomial a (1 : ℂ) ∈ M →
        ∀ i j : Fin (n + 1), i < j → 0 < a j →
          monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M) := by
  obtain ⟨M, P, hP, hgeneric⟩ := initialIdeal_eq_on_principal_open n m J hJ
  obtain ⟨A, hA, hAP⟩ := exists_invertible_matrix_on_principal_open n P hP
  let g := HodgeLean.Foundations.Program.s2v_i2a_matrixCoordinateEquiv
    ℂ (n + 1) A (isUnit_iff_ne_zero.mpr hA)
  refine ⟨g, ?_, ?_⟩
  · intro e f hf
    exact ⟨matrixSubstitution_homogeneous A hf, matrixSubstitution_homogeneous A⁻¹ hf⟩
  · let I := initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom)
    change ∀ a : Fin (n + 1) →₀ ℕ, monomial a (1 : ℂ) ∈ I →
      ∀ i j : Fin (n + 1), i < j → 0 < a j →
        monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ I
    rw [show I = M from hgeneric A hA hAP]
    exact genericInitial_stronglyStable_aux m horder J M hJ P hP hgeneric

#print axioms exists_homogeneous_coordinates_with_strongly_stable_initialIdeal

#print axioms genericInitial_stronglyStable_aux

#print axioms initialIdeal_specialize_generators_aux

end HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitial
