module

public import HodgeLean.Adapters.IntersectionProductChowRing
public import HodgeLean.Foundations.ChowCorrespondenceValuation

@[expose] public section

/-! # Local lengths and degrees after field base change
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Restriction along the structure homomorphism recovers the given scalar action in a tower. -/
theorem compHom_algebraMap_module
    {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    Module.compHom M (algebraMap A B) = (inferInstance : Module A M) := by
  apply Module.ext
  funext a m
  exact IsScalarTower.algebraMap_smul B a m

universe u

/-- Finite dimension decomposes into local lengths weighted by the quotient residue dimensions. -/
theorem finrank_eq_sum_local_lengths
    {K B M : Type u} [Field K] [CommRing B] [Algebra K B] [IsNoetherianRing B]
    [AddCommGroup M] [Module B M] [Module K M] [IsScalarTower K B M]
    [Module.Finite B M] [Module.Finite K M]
    (F : Finset (PrimeSpectrum B))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, P ≤ Q → P = Q)
    (hM : Module.support B M ⊆ (F : Set (PrimeSpectrum B))) :
    Module.finrank K M = ∑ P ∈ F, (a3e_locLen P M).toNat * Module.finrank K (B ⧸ P.asIdeal) := by
  have hm : Module.compHom M (algebraMap K B) = (inferInstance : Module K M) :=
    compHom_algebraMap_module
  have hq (P : PrimeSpectrum B) : Module.compHom (B ⧸ P.asIdeal) (algebraMap K B) =
      (inferInstance : Module K (B ⧸ P.asIdeal)) := compHom_algebraMap_module
  have hlen : @Module.length K M _ _ (Module.compHom M (algebraMap K B)) ≠ ⊤ := by
    rw [hm, Module.length_eq_finrank]
    exact ENat.natCast_ne_top _
  have h := a3sv_length_restrictScalars_toNat_sum (algebraMap K B) F hF M hM hlen
  simpa +instances only [hm, hq, a2r_toNat_length_eq_finrank] using h

/-- A finite algebra's dimension is the sum of its local lengths weighted by residue dimensions.
Source: Fulton, Intersection Theory, second edition, §1.7, the local degree calculation. -/
theorem finite_algebra_degree_sum
    {K B : Type u} [Field K] [CommRing B] [Algebra K B] [Module.Finite K B] :
    ∃ F : Finset (PrimeSpectrum B), (∀ P, P ∈ F) ∧
      Module.finrank K B = ∑ P ∈ F, (a3e_locLen P B).toNat * Module.finrank K (B ⧸ P.asIdeal) := by
  classical
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite K B
  letI : IsArtinianRing B := IsArtinianRing.of_finite K B
  letI : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  refine ⟨Finset.univ, fun P => Finset.mem_univ P, ?_⟩
  apply finrank_eq_sum_local_lengths
  · intro P hP Q hQ hPQ
    apply PrimeSpectrum.ext
    exact (IsArtinianRing.isMaximal_of_isPrime P.asIdeal).eq_of_le Q.isPrime.ne_top hPQ
  · intro P hP
    exact Finset.mem_univ P

/-- Extending the base field preserves total degree, with each fibre prime weighted by its local length.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem field_tensor_degree_sum
    {K L K' : Type u} [Field K] [Field L] [Field K']
    [Algebra K L] [Algebra K K'] [Module.Finite K L] :
    ∃ F : Finset (PrimeSpectrum (K' ⊗[K] L)), (∀ P, P ∈ F) ∧
      Module.finrank K L = ∑ P ∈ F,
        (a3e_locLen P (K' ⊗[K] L)).toNat * Module.finrank K' ((K' ⊗[K] L) ⧸ P.asIdeal) := by
  obtain ⟨F, hF, hd⟩ := finite_algebra_degree_sum (K := K') (B := K' ⊗[K] L)
  refine ⟨F, hF, ?_⟩
  simpa only [Module.finrank_baseChange] using hd

/-- Finite free base change retains an Artinian base's multiplicity in the sum of local degrees.
Source: Fulton, Intersection Theory, second edition, §1.7, generic-length multiplicities. -/
theorem finite_free_artinian_degree_sum
    {A B : Type u} [CommRing A] [Nontrivial A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B] :
    ∃ F : Finset (PrimeSpectrum B), (∀ P, P ∈ F) ∧
      Module.finrank A B * (Module.length A A).toNat =
        ∑ P ∈ F, (a3e_locLen P B).toNat * (Module.length A (B ⧸ P.asIdeal)).toNat := by
  classical
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : IsArtinianRing B := IsArtinianRing.of_finite A B
  letI : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  have hF : ∀ P ∈ (Finset.univ : Finset (PrimeSpectrum B)),
      ∀ Q ∈ (Finset.univ : Finset (PrimeSpectrum B)), P ≤ Q → P = Q := by
    intro P hP Q hQ hPQ
    apply PrimeSpectrum.ext
    exact (IsArtinianRing.isMaximal_of_isPrime P.asIdeal).eq_of_le Q.isPrime.ne_top hPQ
  have hm : Module.compHom B (algebraMap A B) = (inferInstance : Module A B) :=
    compHom_algebraMap_module
  have hq (P : PrimeSpectrum B) : Module.compHom (B ⧸ P.asIdeal) (algebraMap A B) =
      (inferInstance : Module A (B ⧸ P.asIdeal)) := compHom_algebraMap_module
  have hlen : @Module.length A B _ _ (Module.compHom B (algebraMap A B)) ≠ ⊤ := by
    rw [hm]
    exact Module.length_ne_top_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  have h := a3sv_length_restrictScalars_toNat_sum (algebraMap A B) Finset.univ hF B
    (fun P hP => Finset.mem_univ P) hlen
  have he : (Module.length A B).toNat = ∑ P ∈ (Finset.univ : Finset (PrimeSpectrum B)),
      (a3e_locLen P B).toNat * (Module.length A (B ⧸ P.asIdeal)).toNat := by
    simpa +instances only [hm, hq] using h
  rw [Module.length_of_free_of_finite A B, ENat.toNat_mul, ENat.toNat_natCast] at he
  exact ⟨Finset.univ, fun P => Finset.mem_univ P, he⟩

/-- Tensoring a finite field extension with an Artinian algebra preserves degree with its generic multiplicity.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem artinian_tensor_degree_sum
    {K L A : Type u} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    [CommRing A] [Nontrivial A] [IsArtinianRing A] [Algebra K A] :
    ∃ F : Finset (PrimeSpectrum (A ⊗[K] L)), (∀ P, P ∈ F) ∧
      Module.finrank K L * (Module.length A A).toNat =
        ∑ P ∈ F, (a3e_locLen P (A ⊗[K] L)).toNat *
          (Module.length A ((A ⊗[K] L) ⧸ P.asIdeal)).toNat := by
  obtain ⟨F, hF, hd⟩ := finite_free_artinian_degree_sum (A := A) (B := A ⊗[K] L)
  refine ⟨F, hF, ?_⟩
  simpa only [Module.finrank_baseChange] using hd

/-- Localizing an algebra at any prime gives a local map from an Artinian local base.
Source: Atiyah–Macdonald, Introduction to Commutative Algebra, Proposition 8.1. -/
theorem artinian_base_isLocalHom_atPrime
    {A B : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] (P : Ideal B) [P.IsPrime] :
    IsLocalHom (algebraMap A (Localization.AtPrime P)) := by
  apply a3sv_isLocalHom_atPrime P
  exact IsLocalRing.eq_maximalIdeal
    (IsArtinianRing.isMaximal_of_isPrime (P.comap (algebraMap A B)))

/-- At a maximal prime, quotient length over an Artinian local base is the residue-field degree.
Source: Fulton, Intersection Theory, second edition, §1.7, the residue-degree weight. -/
theorem artinian_quotient_length_residue_degree
    {A B : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] (P : Ideal B) [P.IsMaximal] :
    letI : IsLocalHom (algebraMap A (Localization.AtPrime P)) :=
      artinian_base_isLocalHom_atPrime P
    (Module.length A (B ⧸ P)).toNat =
      Module.finrank (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField (Localization.AtPrime P)) := by
  letI : IsLocalHom (algebraMap A (Localization.AtPrime P)) :=
    artinian_base_isLocalHom_atPrime P
  rw [a3sv_quotient_length_residue P, a2r_toNat_length_eq_finrank]

/-- A finite free algebra over an Artinian local ring has its rank weighted by the base length.
Source: Fulton, Intersection Theory, second edition, §1.7, the local base-change degree identity. -/
theorem finite_free_local_degree_sum
    {A B : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B] :
    ∃ F : Finset (PrimeSpectrum B), (∀ P, P ∈ F) ∧
      Module.finrank A B * (Module.length A A).toNat =
        ∑ P ∈ F, (a3e_locLen P B).toNat *
          (letI : IsLocalHom (algebraMap A (Localization.AtPrime P.asIdeal)) :=
            artinian_base_isLocalHom_atPrime P.asIdeal
           Module.finrank (IsLocalRing.ResidueField A)
             (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal))) := by
  obtain ⟨F, hF, hd⟩ := finite_free_artinian_degree_sum (A := A) (B := B)
  refine ⟨F, hF, hd.trans ?_⟩
  apply Finset.sum_congr rfl
  intro P hP
  haveI : IsArtinianRing B := IsArtinianRing.of_finite A B
  haveI : P.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P.asIdeal
  exact congrArg ((a3e_locLen P B).toNat * ·)
    (artinian_quotient_length_residue_degree P.asIdeal)

end HodgeLean.Foundations.Motives
