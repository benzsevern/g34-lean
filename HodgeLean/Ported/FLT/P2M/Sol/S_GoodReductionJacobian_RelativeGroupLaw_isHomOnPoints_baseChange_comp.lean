/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_isHomOnPoints_baseChange_comp.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_GoodReductionJacobian_RelativeGroupLaw_isHomOnPoints_baseChange_comp

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

public theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) :
    ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
      (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of R))
      (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
      (φ : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s)
      (φ'' : pullback f s'' ⟶ A) (hφ'' : φ'' ≫ f = pullback.snd f s'' ≫ s''),
      φ'' = pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ)) (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ →
      (∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ =
          (L.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
      (∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S'')) (P Q : SchemeHomOver (t' ≫ s'') f),
        pullback.lift (L.mul (t' ≫ s'') P Q).1 t' (L.mul (t' ≫ s'') P Q).2 ≫ φ'' =
          (L.mul (t' ≫ s'')
            ⟨pullback.lift P.1 t' P.2 ≫ φ'', by rw [Category.assoc, hφ'', ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ'', by rw [Category.assoc, hφ'', ← Category.assoc, pullback.lift_snd]⟩).1) := by
  intro S' S'' _ _ ψ s s'' hs φ hφ φ'' hφ'' hG H T t' P Q
  subst hG
  have e : (t' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ s = t' ≫ s'' := by rw [Category.assoc, hs]
  have liftG : ∀ (R' : T ⟶ A) (hR : R' ≫ f = t' ≫ s''),
      pullback.lift R' t' hR ≫ pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
          (by rw [Category.assoc, hs]; exact pullback.condition) =
        pullback.lift R' (t' ≫ Spec.map (CommRingCat.ofHom ψ)) (by rw [e]; exact hR) := by
    intro R' hR
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have gen : ∀ {u v : T ⟶ Spec (CommRingCat.of R)} (huv : v = u) (X Y : SchemeHomOver u f),
      (L.mul u X Y).1 = (L.mul v ⟨X.1, X.2.trans huv.symm⟩ ⟨Y.1, Y.2.trans huv.symm⟩).1 := by
    intro u v huv X Y
    subst huv
    rfl
  rw [← Category.assoc, liftG]
  have step : pullback.lift (L.mul (t' ≫ s'') P Q).1 (t' ≫ Spec.map (CommRingCat.ofHom ψ)) (by rw [e]; exact (L.mul (t' ≫ s'') P Q).2) =
      pullback.lift (L.mul ((t' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ s) ⟨P.1, P.2.trans e.symm⟩ ⟨Q.1, Q.2.trans e.symm⟩).1
        (t' ≫ Spec.map (CommRingCat.ofHom ψ))
        (L.mul ((t' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ s) ⟨P.1, P.2.trans e.symm⟩ ⟨Q.1, Q.2.trans e.symm⟩).2 := by
    congr 1
    exact gen e P Q
  rw [step, H T (t' ≫ Spec.map (CommRingCat.ofHom ψ)) ⟨P.1, P.2.trans e.symm⟩ ⟨Q.1, Q.2.trans e.symm⟩, gen e]
  congr 2
  · apply Subtype.ext
    dsimp only
    rw [← Category.assoc (pullback.lift P.1 t' P.2), liftG]
  · apply Subtype.ext
    dsimp only
    rw [← Category.assoc (pullback.lift Q.1 t' Q.2), liftG]
