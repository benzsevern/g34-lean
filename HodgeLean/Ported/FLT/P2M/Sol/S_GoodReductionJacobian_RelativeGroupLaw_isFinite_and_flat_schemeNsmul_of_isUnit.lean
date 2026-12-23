/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawFibre
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SchemeFibreEndo
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_fibre_schemeNsmul_eq_schemeFibreEndo
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_abelianSchemePropertyBundle_fibreStr
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_fibre_mul_comm
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_isUnit
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit
attribute [-instance] kmfloorsGlue_int_three_isPrime kmfloorsGlue_int_bot_isPrime instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 1600000 in
public theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) := by
  haveI : IsProper f := hJ.proper

  have hlqf : LocallyQuasiFinite (L.schemeNsmul n) := by
    refine AlgebraicGeometry.locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo f
      (L.schemeNsmul n) (L.schemeNsmul_over n) ?_
    intro s
    rw [← RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
    have hfib := GoodReductionJacobian.abelianSchemePropertyBundle_fibreStr hJ s
    haveI : Smooth (RelativeGroupLaw.fibreStr f s) := hfib.smooth
    haveI : LocallyOfFiniteType (RelativeGroupLaw.fibreStr f s) := inferInstance
    have hu : IsUnit ((n : ℕ) : RelativeGroupLaw.baseResidueField s) := by
      have h := hn.map (((Spec (CommRingCat.of R)).Γevaluation s).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
      simpa only [map_natCast] using h
    exact RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_isUnit (L.fibre s)
      (fun t' x y => RelativeGroupLaw.fibre_mul_comm L hcomm s t' x y) n hu
  haveI := hlqf
  haveI : IsProper (L.schemeNsmul n) := by
    have : IsProper (L.schemeNsmul n ≫ f) := by rw [L.schemeNsmul_over]; infer_instance
    exact IsProper.of_comp _ f
  have hfin : IsFinite (L.schemeNsmul n) := IsFinite.of_isProper_of_locallyQuasiFinite _
  refine ⟨hfin, ?_⟩

  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h01 : (0 : R) = 1 := isUnit_zero_iff.mp (by simpa using hn)
    haveI : Subsingleton R := subsingleton_of_zero_eq_one h01
    haveI : IsEmpty (Spec (CommRingCat.of R) : Scheme.{u}) :=
      inferInstanceAs (IsEmpty (PrimeSpectrum R))
    haveI : IsEmpty J := Function.isEmpty f.base
    infer_instance
  · exact RelativeGroupLaw.flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle L hJ
      (fun t x y => hcomm t x y) n hpos hfin
