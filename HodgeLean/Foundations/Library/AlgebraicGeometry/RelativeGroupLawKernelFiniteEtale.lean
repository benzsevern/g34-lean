/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_isClopen_setOf_forall_finComb_injective_of_isUnit.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Ported.FLT.Theorems.Thm_CerednikDrinfeld_QM_isFinite_etale_schemeKerStr_and_etale_isOpenImmersion_of_forall_nsmulPt_eq_one_of_isUnit

/-! # Finite étaleness of the torsion kernel away from the characteristic

For a commutative relative group law on an abelian scheme `f : A ⟶ Spec S` and
`n` a unit of `S`, the `n`-torsion kernel is finite and étale over `Spec S`. The
proof feeds the identity section, as level structure, into the FLT level
criterion. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.RelativeGroupLawKernelFiniteEtale

variable {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
  (L : RelativeGroupLaw S f)

/-- Multiples of the identity point are the identity point. -/
theorem nsmulPt_one {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) :
    ∀ m : ℕ, CerednikDrinfeld.QM.nsmulPt L t m (L.one t) = L.one t
  | 0 => rfl
  | m + 1 => by
    show L.mul t (CerednikDrinfeld.QM.nsmulPt L t m (L.one t)) (L.one t) = L.one t
    rw [nsmulPt_one t m, L.mul_one]

/-- The identity section of an abelian scheme is a closed immersion. -/
theorem isClosedImmersion_one (hA : AbelianSchemePropertyBundle S f) :
    IsClosedImmersion (L.one (𝟙 (Spec (CommRingCat.of S)))).1 := by
  have : IsProper f := hA.proper
  have : IsIso ((L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ f) := by
    rw [(L.one (𝟙 (Spec (CommRingCat.of S)))).2]; infer_instance
  have hfac : (L.one (𝟙 (Spec (CommRingCat.of S)))).1 =
      pullback.lift (𝟙 _) (L.one (𝟙 (Spec (CommRingCat.of S)))).1
        (Category.id_comp ((L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ f)) ≫
      pullback.snd ((L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ f) f :=
    (pullback.lift_snd _ _ _).symm
  rw [hfac]; infer_instance

/-- A point factoring through the identity section is `n`-torsion. -/
theorem nsmulPt_eq_one_of_factorsThrough_one (n : ℕ) {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of S)) (P : SchemeHomOver t f)
    (hP : CerednikDrinfeld.QM.FactorsThrough (L.one (𝟙 (Spec (CommRingCat.of S)))).1 P) :
    CerednikDrinfeld.QM.nsmulPt L t n P = L.one t := by
  obtain ⟨P₀, hP₀⟩ := hP
  have ht : P₀ = t := by
    have := P.2
    rw [← hP₀, Category.assoc, (L.one (𝟙 (Spec (CommRingCat.of S)))).2, Category.comp_id] at this
    exact this
  have hP1 : P = L.one t := by
    rw [← L.one_natural (𝟙 _) t t (Category.comp_id _)]
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, ← hP₀, ht]
  rw [hP1]
  exact nsmulPt_one L t n

/-- For a commutative relative group law on an abelian scheme over `Spec S` and
`n` a unit of `S`, the `n`-torsion kernel is finite and étale over `Spec S`.
Source: Mumford, *Abelian Varieties* (1970), §6 Application 2 (`[n]` is finite
étale when `n` is invertible); FLT at 6e837e75 (2026), Thm.
`CerednikDrinfeld.QM.isFinite_etale_schemeKerStr_and_etale_isOpenImmersion_of_forall_nsmulPt_eq_one_of_isUnit`. -/
theorem isFinite_etale_schemeKerStr (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (n : ℕ) (hn : IsUnit ((n : ℕ) : S)) :
    IsFinite (L.schemeKerStr n) ∧ Etale (L.schemeKerStr n) := by
  have hover : (L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ f = 𝟙 _ :=
    (L.one (𝟙 (Spec (CommRingCat.of S)))).2
  have hflat : Flat ((L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ f) := by
    rw [hover]; infer_instance
  have hfp : LocallyOfFinitePresentation ((L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ f) := by
    rw [hover]; infer_instance
  obtain ⟨h1, h2, -, -⟩ :=
    CerednikDrinfeld.QM.isFinite_etale_schemeKerStr_and_etale_isOpenImmersion_of_forall_nsmulPt_eq_one_of_isUnit
      L hc hA (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (isClosedImmersion_one L hA) n
      (fun t P hP => nsmulPt_eq_one_of_factorsThrough_one L n t P hP) hflat hfp hn
  exact ⟨h1, h2⟩

end HodgeLean.Foundations.Library.RelativeGroupLawKernelFiniteEtale
