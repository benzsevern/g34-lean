/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_geomFibreH0Finrank_tensor_pullback_act_eq.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_geomFibreH0Finrank_tensor_pullback_act_le.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU2Degree
public import HodgeLean.Foundations.Library.Families.WeilModuliU5
public import HodgeLean.Ported.FLT.Definitions.Def_SheafOfModules_MonoidalV2
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_eq_of_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_locIsoOnBase_iff_nonempty_iso_of_field
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq

@[expose] public section

/-! # U2 (W2-A2), h⁰ step: the h⁰ bound from the Weil Riemann-Roch identity and the degree bound

Reduction, with every body built, of `weilStructure_exists_forall_geomFibreH0Finrank_le` (`WeilModuliU2H0.lean`) to the
one  step `weilStructure_geomFibreH0Finrank_sq_eq_of_isAlgClosed` (`WeilModuliU2.lean`), taken here as the
hypothesis `hRR`, and the degree bound `weilAction_exists_endDegree_le` (`WeilModuliU2Degree.lean`, body built).

The argument is FLT's for `QMStructure.exists_forall_geomFibreH0Finrank_tensor_pullback_act_eq`
(`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_geomFibreH0Finrank_tensor_pullback_act_eq.lean`):
base change `X'` along `sk : T →+* k` (`PolarisedAbelianScheme.exists_isPullback`), carry the Weil structure along
(`WeilStructure.exists_isPullback`, U5), transport `h⁰` across the pullback square, and evaluate on the geometric fibre.
FLT evaluates through the reduced norm; here `h⁰² = d² · deg act(1 + star b · b) ≤ d² · D`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2H0Steps

/-- The action part of a Weil structure, as a `WeilAction` on its group law.
`WeilAction O f L` is the action part of `WeilStructure`. -/
def toWeilAction {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ} {S : Type} [CommRing S]
    {X : PolarisedAbelianScheme g d n S} (w : WeilStructure O star sig X) : WeilAction O X.f X.L where
  act := w.act
  act_over := w.act_over
  act_hom := w.act_hom
  act_one := w.act_one
  act_mul := w.act_mul
  act_add := w.act_add

/-- A polarised abelian scheme of relative dimension `g` is smooth of relative dimension `g`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq`
(`Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq.lean`
l.13, ported; statement checked against source). -/
theorem smoothOfRelativeDimension {g d n : ℕ} {S : Type} [CommRing S] (X : PolarisedAbelianScheme g d n S) :
    SmoothOfRelativeDimension g X.f := by
  have : Smooth X.f := X.bundle.smooth
  exact RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq X.L g X.dim_fibre

/-- `h⁰(𝓛 ⊗ act(b)^*𝓛)` at a geometric point `sk` equals the same number on the base change of the Weil structure
to `k`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_geomFibreH0Finrank_tensor_pullback_act_eq.lean`,
lemma `DegTop.transferIso` and the transport step of `solution` (checked against source), for `WeilStructure`. -/
theorem geomFibreH0Finrank_tensor_pullback_act_eq_of_isPullback {O : Type} [CommRing O] {star : O → O} {sig : ℕ}
    {g d n : ℕ} {S : Type} [CommRing S] {k : Type} [Field k] (sk : S →+* k)
    {X : PolarisedAbelianScheme g d n S} {Xk : PolarisedAbelianScheme g d n k}
    {w : WeilStructure O star sig X} {wk : WeilStructure O star sig Xk}
    (hw : WeilStructure.IsPullback sk w wk) (b : O) :
    Scheme.Modules.geomFibreH0Finrank X.f (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) k sk =
      Scheme.Modules.geomFibreH0Finrank Xk.f (Xk.pol ⊗ (Scheme.Modules.pullback (wk.act b)).obj Xk.pol) k
        (RingHom.id k) := by
  obtain ⟨c, ⟨hcpb, -, -, hloc⟩, hint⟩ := hw
  obtain ⟨e₀⟩ := (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field Xk.f _ _).1 hloc
  let e₂ : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback (w.act b)).obj X.pol) ≅
      (Scheme.Modules.pullback (wk.act b)).obj Xk.pol :=
    (Scheme.Modules.pullbackComp c (w.act b)).app X.pol ≪≫
      (Scheme.Modules.pullbackCongr (hint b).symm).app X.pol ≪≫
        ((Scheme.Modules.pullbackComp (wk.act b) c).app X.pol).symm ≪≫
          (Scheme.Modules.pullback (wk.act b)).mapIso e₀
  let eIso := Scheme.Modules.pullbackTensorObjIso c X.pol ((Scheme.Modules.pullback (w.act b)).obj X.pol) ≪≫
    tensorIso e₀ e₂
  have h := Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback sk X.f Xk.f c hcpb _ _ eIso k (RingHom.id k)
  rw [RingHom.id_comp] at h
  exact h.symm

/-- The h⁰ bound of Weil structures from the Weil Riemann-Roch identity `hRR` and the degree bound: with `D j` the
degree bound of `act(1 + star (β j) · β j)`, `e j = d · D j` bounds `h⁰(𝓛 ⊗ act(β j)^*𝓛)` at every geometric point.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_forall_geomFibreH0Finrank_tensor_pullback_act_le`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_geomFibreH0Finrank_tensor_pullback_act_le.lean` l.32)
and the proof of Thm. `…QMStructure.exists_forall_geomFibreH0Finrank_tensor_pullback_act_eq` (its `P2M/Sol` file;
statements checked against source), adapted from the reduced-norm value to the degree bound. -/
theorem exists_forall_geomFibreH0Finrank_le_of_sq_eq (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {r : ℕ} (β : Fin r → O) (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j) (g d n : ℕ) (_hn : 3 ≤ n)
    (hRR : ∀ (k : Type) [Field k] [IsAlgClosed k] (X : PolarisedAbelianScheme g d n k)
      (w : WeilStructure O star sig X) (b : O),
      Scheme.Modules.geomFibreH0Finrank X.f (X.pol ⊗ (Scheme.Modules.pullback (w.act b)).obj X.pol) k
          (RingHom.id k) ^ 2 =
        d ^ 2 * X.L.endDegree ⟨w.act (1 + star b * b), w.act_over (1 + star b * b)⟩) :
    ∃ e : Fin r → ℕ,
      ∀ (T : Type) [CommRing T] (X' : PolarisedAbelianScheme g d n T) (w : WeilStructure O star sig X')
        (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : T →+* k),
        Scheme.Modules.geomFibreH0Finrank X'.f
          (X'.pol ⊗ (Scheme.Modules.pullback (w.act (β j))).obj X'.pol) k sk ≤ e j := by
  choose D hD using fun j : Fin r =>
    HodgeLean.Foundations.Library.Families.WeilModuli.weilAction_exists_endDegree_le O β hβ g
      (1 + star (β j) * β j)
  refine ⟨fun j => d * D j, ?_⟩
  intro T _ X' w j k _ _ sk
  obtain ⟨Xk, hX⟩ := PolarisedAbelianScheme.exists_isPullback sk X'
  obtain ⟨wk, hw⟩ := HodgeLean.Foundations.Library.Families.WeilModuli.WeilStructure.exists_isPullback sk hX w
  rw [geomFibreH0Finrank_tensor_pullback_act_eq_of_isPullback sk hw (β j)]
  have : SmoothOfRelativeDimension g Xk.f := smoothOfRelativeDimension Xk
  have hdeg : Xk.L.endDegree ⟨wk.act (1 + star (β j) * β j), wk.act_over (1 + star (β j) * β j)⟩ ≤ D j :=
    hD j k Xk.f Xk.L Xk.comm Xk.bundle (toWeilAction wk)
  have hsq := hRR k Xk wk (β j)
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  rw [hsq, mul_pow]
  exact Nat.mul_le_mul_left _ (hdeg.trans (Nat.le_self_pow two_ne_zero _))

end HodgeLean.Foundations.Library.Families.WeilModuliU2H0Steps

end
