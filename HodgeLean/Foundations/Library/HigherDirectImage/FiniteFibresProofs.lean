/- CONTAINS MODIFIED CODE FOR g34-lean (2026), changed by Benjamin Severn. Source: https://github.com/AxiomMath/Weil at commit 27cdb2049be62ee2911429b47f54774078450e32; file Weil/Topology/Sheaves/Cohomology/ProperBaseChangeAbelian.lean; a step of sheafHAddEquivPushforwardOfDiscreteFibers, made a theorem of its own for finite fibres. The original has no header; its licence is the Apache License, Version 2.0. -/ module
-- shake: keep-all

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Topology TopologicalSpace.ProperBaseChange

universe u

namespace HodgeLean.Foundations.Library.HigherDirectImage

attribute [local instance] HasDerivedCategory.standard in
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso in
theorem isZero_higherDirectImage_of_finite_fibres_aux {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (hfin : ∀ y : Y, ((f.hom : X → Y) ⁻¹' {y}).Finite)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (q : ℕ) (hq : 0 < q) :
    IsZero (((pushforwardSheafFunctor f).rightDerived q).obj F) :=
  isZero_rightDerived_pushforward_of_isZero_fiber hf.isClosedMap
    (fun _ ↦ hf.isCompact_preimage isCompact_singleton) hsep F q fun y ↦
      haveI := discreteTopology_fiber_of_finite hsep y (hfin y)
      isZero_rightDerived_sections_of_discreteTopology (Z := TopCat.of (fiber f y)) _ q hq

end HodgeLean.Foundations.Library.HigherDirectImage
