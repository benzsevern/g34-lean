/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_exists_tableScheme_of_represents_homScheme.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_CerednikDrinfeld_QM_LatticeAction_table_and_existsUnique_of_table.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_CerednikDrinfeld_QMLatticeAction.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_exists_tableScheme_of_represents_homScheme.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_LatticeAction_table_and_existsUnique_of_table.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_fibrePower_represents_tuples
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_IsClosedImmersion_isClosed_iInf_preimage_and_quasiCompact
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_exists_equalizerLocus_isClosedImmersion_of_isSeparated
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_locallyOfFinitePresentation_diagonal_of_locallyOfFiniteType
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isHomOnPoints_baseChange_comp
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_liftComp_baseChange_and_isHomOnPoints
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_exists_hom_fibrePower_homScheme_of_naturalOperation
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_prod_zpow_baseChange_and_isHomOnPoints

@[expose] public section

/-! # U1 (W2-A1), table steps: the table scheme for `r` endomorphisms, and `O`-actions from a multiplication table

Two steps of the body of `WeilModuli.weilAction_exists_represents_pieces` (`WeilModuliU1.lean`). Both adapt FLT
statements (anthropics/fermats-last-theorem at 6e837e75) whose proofs are in FLT's `P2M/Sol` files:

- `exists_tableScheme_fin_of_represents_homScheme`: FLT's `AlgebraicGeometry.exists_tableScheme_of_represents_homScheme`
  (ported on the base as `HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_exists_tableScheme_of_represents_homScheme`),
  which fixes the number of endomorphisms to `2 * 2` (a quaternion order has rank 4); here the number is any `r`. The
  proof is the ported proof with `2 * 2` replaced by `r` (every supplier it applies takes the number as an argument).
- `weilAction_table_and_existsUnique_of_table`: FLT's `CerednikDrinfeld.QM.LatticeAction.table_and_existsUnique_of_table`
  (not ported: a QM statement) for `WeilAction O` in place of `LatticeAction Λ`: an action of a ring `O` with a finite
  `ℤ`-basis `β` satisfies the multiplication table of `β`, and `r` endomorphisms satisfying that table come from exactly
  one action. The helper lemmas below are FLT's (namespace `ActDict16` of the same `P2M/Sol` file), with the quaternion
  lattice replaced by `O`; they do not mention `O` except `weilAction_ext`, `actPt`, `actHom` and `actPt_sum_zsmul`.
  The coordinates of an element of `O` in the basis `β` are chosen inside the proof (from `hβ`), not as a definition.

Each declaration is public in this file's namespace (house visibility rule).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM (pushPt mapPt mapPt_coe)
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU1Table

/-- U1 step (table scheme, `r` endomorphisms): from a scheme `H` representing group homomorphisms of base changes of
`(f, L)`, a scheme `E` over `Spec R` with `r` maps `p j : E ⟶ H` whose points are the `r`-tuples of homomorphisms
satisfying the multiplication table `c` and the unit row `u`, separated and locally of finite presentation, with closed
quasi-compact pieces cut out by pieces of `H`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `AlgebraicGeometry.exists_tableScheme_of_represents_homScheme`
(`Theorems/Thm_AlgebraicGeometry_exists_tableScheme_of_represents_homScheme.lean`; statement checked against source),
with `Fin (2 * 2)` replaced by `Fin r`; proof: its `P2M/Sol` file, ported on the base, with the same replacement. -/
theorem exists_tableScheme_fin_of_represents_homScheme
    {r : ℕ} {R : Type} [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative)
    (c : Fin r → Fin r → Fin r → ℤ) (u : Fin r → ℤ)
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
        (φ : pullback f s ⟶ A), φ ≫ f = pullback.snd f s ≫ s → SchemeHomOver s πH)
    (hHnat : (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of R))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1))
    (hHsurj : (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s),
          (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) ∧
          pt S' s φ hφ = x))
    (hHinj : (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
          (φ φ' : pullback f s ⟶ A) (hφ : φ ≫ f = pullback.snd f s ≫ s) (hφ' : φ' ≫ f = pullback.snd f s ≫ s),
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ' =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩).1) →
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ'))
    (hHsep : IsSeparated πH) (hHlft : LocallyOfFiniteType πH) (hHlfp : LocallyOfFinitePresentation πH) :
    ∃ (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R)) (p : Fin r → (E ⟶ H)),
      (∀ j, p j ≫ πH = πE) ∧ IsSeparated πE ∧ LocallyOfFiniteType πE ∧ LocallyOfFinitePresentation πE ∧
      (∀ U : Fin r → H.Opens, (∀ j, IsClosed ((U j : Set H))) → (∀ j, QuasiCompact ((U j).ι ≫ πH)) →
        IsClosed ((⨅ j, (p j) ⁻¹ᵁ (U j) : E.Opens) : Set E) ∧ QuasiCompact ((⨅ j, (p j) ⁻¹ᵁ (U j)).ι ≫ πE)) ∧
      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) (z z' : SchemeHomOver s πE),
        (∀ j, z.1 ≫ p j = z'.1 ≫ p j) → z = z') ∧
      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
          (φ : Fin r → (pullback f s ⟶ A)) (hφ : ∀ j, φ j ≫ f = pullback.snd f s ≫ s),
        (∀ j, (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ φ j =
              (L.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ j, by rw [Category.assoc, hφ j, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ j, by rw [Category.assoc, hφ j, ← Category.assoc, pullback.lift_snd]⟩).1)) →
        ((∃ z : SchemeHomOver s πE, ∀ j, z.1 ≫ p j = (pt S' s (φ j) (hφ j)).1) ↔
          (letI := L.pointCommGroup hc (pullback.snd f s ≫ s)
           (∀ j k : Fin r,
              (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (c j k l)) =
                ⟨pullback.lift (φ k) (pullback.snd f s) (hφ k) ≫ φ j, by rw [Category.assoc, hφ j, ← Category.assoc, pullback.lift_snd]⟩) ∧
           (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (u l)) = ⟨pullback.fst f s, pullback.condition⟩))) := by
  classical

  obtain ⟨P, πP, q, hq, hPuniv, hPsep, hPlft, hPlfp, hPpieces⟩ :=
    AlgebraicGeometry.Scheme.exists_fibrePower_represents_tuples πH r

  have hA := fun jk : Fin r × Fin r =>
    AlgebraicGeometry.exists_hom_fibrePower_homScheme_of_naturalOperation f L H πH pt hHnat hHsurj hHinj (GoodReductionJacobian.RelativeGroupLaw.isHomOnPoints_baseChange_comp L) r P πP q hq hPuniv
      (fun S' _ s φ hφ => (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (c jk.1 jk.2 l))).1)
      (fun S' _ s φ hφ => (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (c jk.1 jk.2 l))).2)
      ((GoodReductionJacobian.RelativeGroupLaw.prod_zpow_baseChange_and_isHomOnPoints L hc r (c jk.1 jk.2)).1)
  choose opA hopA hopAsem using hA
  have hB := fun jk : Fin r × Fin r =>
    AlgebraicGeometry.exists_hom_fibrePower_homScheme_of_naturalOperation f L H πH pt hHnat hHsurj hHinj (GoodReductionJacobian.RelativeGroupLaw.isHomOnPoints_baseChange_comp L) r P πP q hq hPuniv
      (fun S' _ s φ hφ => pullback.lift (φ jk.2) (pullback.snd f s) (hφ jk.2) ≫ φ jk.1)
      (fun S' _ s φ hφ => by rw [Category.assoc, hφ jk.1, ← Category.assoc, pullback.lift_snd])
      (fun S' S'' _ _ ψ s s'' hs φ hφ => (GoodReductionJacobian.RelativeGroupLaw.liftComp_baseChange_and_isHomOnPoints L).1 S' S'' ψ s s'' hs (φ jk.1) (φ jk.2) (hφ jk.1) (hφ jk.2))
  choose opB hopB hopBsem using hB
  obtain ⟨opU, hopU, hopUsem⟩ :=
    AlgebraicGeometry.exists_hom_fibrePower_homScheme_of_naturalOperation f L H πH pt hHnat hHsurj hHinj (GoodReductionJacobian.RelativeGroupLaw.isHomOnPoints_baseChange_comp L) r P πP q hq hPuniv
      (fun S' _ s φ hφ => (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (u l))).1)
      (fun S' _ s φ hφ => (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (u l))).2)
      ((GoodReductionJacobian.RelativeGroupLaw.prod_zpow_baseChange_and_isHomOnPoints L hc r u).1)
  obtain ⟨opI, hopI, hopIsem⟩ :=
    AlgebraicGeometry.exists_hom_fibrePower_homScheme_of_naturalOperation f L H πH pt hHnat hHsurj hHinj (GoodReductionJacobian.RelativeGroupLaw.isHomOnPoints_baseChange_comp L) r P πP q hq hPuniv
      (fun S' _ s φ hφ => pullback.fst f s)
      (fun S' _ s φ hφ => pullback.condition)
      (fun S' S'' _ _ ψ s s'' hs φ hφ => (pullback.lift_fst _ _ _).symm)

  obtain ⟨E, m, hmci, hmeq, hEuniv, hmlfp⟩ :=
    AlgebraicGeometry.exists_equalizerLocus_isClosedImmersion_of_isSeparated πP πH hHsep
      (ι := Option (Fin r × Fin r))
      (fun o => Option.elim o opU opA) (fun o => Option.elim o opI opB)
      (fun o => by cases o with | none => exact hopU | some jk => exact hopA jk)
      (fun o => by cases o with | none => exact hopI | some jk => exact hopB jk)
  have := hmci

  refine ⟨E, m ≫ πP, fun j => m ≫ q j, fun j => by rw [Category.assoc, hq], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hPsep hHsep; infer_instance
  · have := hPlft hHlft; infer_instance
  · have := hPlfp hHlfp
    have := hmlfp (by have := hHlft; exact AlgebraicGeometry.locallyOfFinitePresentation_diagonal_of_locallyOfFiniteType πH)
    infer_instance
  ·
    intro U hUc hUq
    exact AlgebraicGeometry.IsClosedImmersion.isClosed_iInf_preimage_and_quasiCompact m hmci πP (fun j => (q j) ⁻¹ᵁ (U j)) (hPpieces U hUc hUq).1 (hPpieces U hUc hUq).2
  ·
    intro S' _ s z z' hzz'
    apply Subtype.ext
    rw [← cancel_mono m]
    refine (hPuniv (Spec (CommRingCat.of S')) s (fun l => z.1 ≫ m ≫ q l)
      (fun l => by rw [Category.assoc, Category.assoc, hq]; exact z.2)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [Category.assoc]; exact z.2
    · intro l; rw [Category.assoc]
    · rw [Category.assoc]; exact z'.2
    · intro l; rw [Category.assoc]; exact (hzz' l).symm
  ·
    intro S' _ s φ hφ hhom
    have ptcongr : ∀ (a b : pullback f s ⟶ A) (ha : a ≫ f = pullback.snd f s ≫ s)
        (hb : b ≫ f = pullback.snd f s ≫ s), a = b → pt S' s a ha = pt S' s b hb := by
      rintro a b ha hb rfl; rfl
    have homI : (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
          pullback.lift (L.mul (t' ≫ s) P Q).1 t' (L.mul (t' ≫ s) P Q).2 ≫ pullback.fst f s =
            (L.mul (t' ≫ s)
              ⟨pullback.lift P.1 t' P.2 ≫ pullback.fst f s, by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.lift_snd]⟩
              ⟨pullback.lift Q.1 t' Q.2 ≫ pullback.fst f s, by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.lift_snd]⟩).1) := by
      intro T t' P Q
      simp only [pullback.lift_fst, Subtype.coe_eta]
    constructor
    · rintro ⟨z, hz⟩
      have hzP : (z.1 ≫ m) ≫ πP = s := by rw [Category.assoc]; exact z.2
      have hw : ∀ l, (⟨z.1 ≫ m, hzP⟩ : SchemeHomOver s πP).1 ≫ q l = (pt S' s (φ l) (hφ l)).1 :=
        fun l => by rw [Category.assoc]; exact hz l
      refine ⟨fun j k => ?_, ?_⟩
      · have h1 : (z.1 ≫ m) ≫ opA (j, k) = _ := hopAsem (j, k) S' s φ hφ hhom ⟨z.1 ≫ m, hzP⟩ hw
        have h2 : (z.1 ≫ m) ≫ opB (j, k) = _ := hopBsem (j, k) S' s φ hφ hhom ⟨z.1 ≫ m, hzP⟩ hw
        have h3 : m ≫ opA (j, k) = m ≫ opB (j, k) := hmeq (some (j, k))
        have h4 : (z.1 ≫ m) ≫ opA (j, k) = (z.1 ≫ m) ≫ opB (j, k) := by
          rw [Category.assoc, h3, ← Category.assoc]
        rw [h1, h2] at h4
        have homW := (GoodReductionJacobian.RelativeGroupLaw.prod_zpow_baseChange_and_isHomOnPoints L hc r (c j k)).2 S' s φ hφ hhom (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (c j k l))).1 (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (c j k l))).2 rfl
        have homC := (GoodReductionJacobian.RelativeGroupLaw.liftComp_baseChange_and_isHomOnPoints L).2 S' s (φ j) (φ k) (hφ j) (hφ k) (hhom j) (hhom k)
          (pullback.lift (φ k) (pullback.snd f s) (hφ k) ≫ φ j) (by rw [Category.assoc, hφ j, ← Category.assoc, pullback.lift_snd]) rfl
        exact Subtype.ext (hHinj S' s _ _ _ _ homW homC (Subtype.ext h4))
      · have h1 : (z.1 ≫ m) ≫ opU = _ := hopUsem S' s φ hφ hhom ⟨z.1 ≫ m, hzP⟩ hw
        have h2 : (z.1 ≫ m) ≫ opI = _ := hopIsem S' s φ hφ hhom ⟨z.1 ≫ m, hzP⟩ hw
        have h3 : m ≫ opU = m ≫ opI := hmeq none
        have h4 : (z.1 ≫ m) ≫ opU = (z.1 ≫ m) ≫ opI := by
          rw [Category.assoc, h3, ← Category.assoc]
        rw [h1, h2] at h4
        have homW := (GoodReductionJacobian.RelativeGroupLaw.prod_zpow_baseChange_and_isHomOnPoints L hc r u).2 S' s φ hφ hhom (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (u l))).1 (letI := L.pointCommGroup hc (pullback.snd f s ≫ s); (∏ l, (⟨φ l, hφ l⟩ : SchemeHomOver (pullback.snd f s ≫ s) f) ^ (u l))).2 rfl
        exact Subtype.ext (hHinj S' s _ _ _ _ homW homI (Subtype.ext h4))
    · rintro ⟨htab, huni⟩
      obtain ⟨w, hwP, hwq⟩ := (hPuniv (Spec (CommRingCat.of S')) s (fun l => (pt S' s (φ l) (hφ l)).1)
        (fun l => (pt S' s (φ l) (hφ l)).2)).exists
      have heq : ∀ o : Option (Fin r × Fin r),
          w ≫ Option.elim o opU opA = w ≫ Option.elim o opI opB := by
        rintro (_ | ⟨j, k⟩)
        · show w ≫ opU = w ≫ opI
          have h1 : w ≫ opU = _ := hopUsem S' s φ hφ hhom ⟨w, hwP⟩ hwq
          have h2 : w ≫ opI = _ := hopIsem S' s φ hφ hhom ⟨w, hwP⟩ hwq
          rw [h1, h2]
          exact congrArg Subtype.val (ptcongr _ _ _ _ (congrArg Subtype.val huni))
        · show w ≫ opA (j, k) = w ≫ opB (j, k)
          have h1 : w ≫ opA (j, k) = _ := hopAsem (j, k) S' s φ hφ hhom ⟨w, hwP⟩ hwq
          have h2 : w ≫ opB (j, k) = _ := hopBsem (j, k) S' s φ hφ hhom ⟨w, hwP⟩ hwq
          rw [h1, h2]
          exact congrArg Subtype.val (ptcongr _ _ _ _ (congrArg Subtype.val (htab j k)))
      obtain ⟨g', hg'⟩ := (hEuniv (Spec (CommRingCat.of S')) w heq).exists
      refine ⟨⟨g', ?_⟩, fun j => ?_⟩
      · show g' ≫ m ≫ πP = s
        rw [← Category.assoc, hg', hwP]
      · show g' ≫ m ≫ q j = (pt S' s (φ j) (hφ j)).1
        rw [← Category.assoc, hg', hwq j]


section ActionTable

variable {S' : Type} [CommRing S'] {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of S')}
  (L' : RelativeGroupLaw S' f') (hc' : L'.IsCommutative)

/-- U1 step helper: pushing a point along an endomorphism over the base is composing with it.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_CerednikDrinfeld_QM_LatticeAction_table_and_existsUnique_of_table.lean`, lemma `ActDict16.pushPt_eq_comp`
(checked against source). -/
theorem pushPt_eq_comp (P : SchemeHomOver f' f') {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S')}
    (X : SchemeHomOver t f') :
    pushPt P.1 P.2 X = GoodReductionJacobian.schemeHomOverComp X.1 X.2 P := rfl

/-- U1 step helper: pushing along a product of endomorphisms is the product of the pushes.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.pushPt_mul` (checked against source). -/
theorem pushPt_mul (P Q : SchemeHomOver f' f') {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S')}
    (X : SchemeHomOver t f') :
    pushPt (L'.mul f' P Q).1 (L'.mul f' P Q).2 X = L'.mul t (pushPt P.1 P.2 X) (pushPt Q.1 Q.2 X) := by
  rw [pushPt_eq_comp, pushPt_eq_comp, pushPt_eq_comp]
  exact L'.mul_natural f' t X.1 X.2 P Q

/-- U1 step helper: pushing along the unit endomorphism gives the unit point.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.pushPt_one` (checked against source). -/
theorem pushPt_one {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S')} (X : SchemeHomOver t f') :
    pushPt (L'.one f').1 (L'.one f').2 X = L'.one t := by
  rw [pushPt_eq_comp]
  exact L'.one_natural f' t X.1 X.2

/-- U1 step helper: pushing along an inverse endomorphism gives the inverse point.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.pushPt_inv` (checked against source). -/
theorem pushPt_inv (P : SchemeHomOver f' f') {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S')}
    (X : SchemeHomOver t f') :
    pushPt (L'.inv f' P).1 (L'.inv f' P).2 X = L'.inv t (pushPt P.1 P.2 X) := by
  let _ : Group (SchemeHomOver t f') := L'.pointGroup t
  have h : L'.mul t (pushPt (L'.inv f' P).1 (L'.inv f' P).2 X) (pushPt P.1 P.2 X) = L'.one t := by
    rw [← pushPt_mul, L'.inv_mul_cancel, pushPt_one]
  exact inv_eq_of_mul_eq_one_left h |>.symm

/-- U1 step helper: pushing the identity point along `e` gives `e`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.pushPt_idPt` (checked against source). -/
theorem pushPt_idPt (e : A' ⟶ A') (he : e ≫ f' = f') :
    pushPt e he (⟨𝟙 A', Category.id_comp _⟩ : SchemeHomOver f' f') = ⟨e, he⟩ := by
  apply Subtype.ext
  show 𝟙 A' ≫ e = e
  rw [Category.id_comp]

/-- U1 step helper: composition of endomorphisms over the base (FLT's `ActDict16.cmp`).
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, definition `ActDict16.cmp` (checked against source). -/
def endComp (P Q : SchemeHomOver f' f') : SchemeHomOver f' f' := ⟨P.1 ≫ Q.1, by rw [Category.assoc, Q.2, P.2]⟩

/-- U1 step helper: `endComp P Q` is the push of `P` along `Q`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.cmp_eq_pushPt` (checked against source). -/
theorem endComp_eq_pushPt (P Q : SchemeHomOver f' f') : endComp P Q = pushPt Q.1 Q.2 P := rfl

/-- U1 step helper: an endomorphism over the base respects the group law on points of every base change.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, definition `ActDict16.IsHomPt` (checked against source). -/
def IsHomPt (Q : SchemeHomOver f' f') : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (P₁ P₂ : SchemeHomOver t f'),
    pushPt Q.1 Q.2 (L'.mul t P₁ P₂) = L'.mul t (pushPt Q.1 Q.2 P₁) (pushPt Q.1 Q.2 P₂)

/-- U1 step helper: a homomorphism sends the unit point to the unit point.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.IsHomPt.map_one` (checked against source). -/
theorem IsHomPt.map_one {Q : SchemeHomOver f' f'} (hQ : IsHomPt L' Q) {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of S')) :
    pushPt Q.1 Q.2 (L'.one t) = L'.one t := by
  let _ : Group (SchemeHomOver t f') := L'.pointGroup t
  have h := hQ t (L'.one t) (L'.one t)
  rw [L'.one_mul] at h
  have : (pushPt Q.1 Q.2 (L'.one t)) * (pushPt Q.1 Q.2 (L'.one t)) = (pushPt Q.1 Q.2 (L'.one t)) * 1 := by
    rw [mul_one]; exact h.symm
  exact mul_left_cancel this

include hc' in
/-- U1 step helper: the middle-four exchange for a commutative group law.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.mul_mul_mul_comm'` (checked against source). -/
theorem mul_mul_mul_comm' {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (a b c d : SchemeHomOver t f') :
    L'.mul t (L'.mul t a b) (L'.mul t c d) = L'.mul t (L'.mul t a c) (L'.mul t b d) := by
  let _ : CommGroup (SchemeHomOver t f') := L'.pointCommGroup hc' t
  exact mul_mul_mul_comm a b c d

/-- U1 step helper: the homomorphisms form a subgroup of the endomorphisms over the base (pointwise group law).
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, definition `ActDict16.homSubgroup` (checked against source). -/
def homSubgroup : letI := L'.pointCommGroup hc' f'; Subgroup (SchemeHomOver f' f') :=
  letI := L'.pointCommGroup hc' f'
  { carrier := {Q | IsHomPt L' Q}
    one_mem' := by
      intro T t P₁ P₂
      show pushPt (L'.one f').1 (L'.one f').2 _ =
        L'.mul t (pushPt (L'.one f').1 (L'.one f').2 P₁) (pushPt (L'.one f').1 (L'.one f').2 P₂)
      rw [pushPt_one, pushPt_one, pushPt_one, L'.one_mul]
    mul_mem' := by
      intro P Q hP hQ T t P₁ P₂
      show pushPt (L'.mul f' P Q).1 (L'.mul f' P Q).2 _ =
        L'.mul t (pushPt (L'.mul f' P Q).1 (L'.mul f' P Q).2 P₁) (pushPt (L'.mul f' P Q).1 (L'.mul f' P Q).2 P₂)
      rw [pushPt_mul, pushPt_mul, pushPt_mul, hP t, hQ t, mul_mul_mul_comm' L' hc']
    inv_mem' := by
      intro P hP T t P₁ P₂
      let _ : CommGroup (SchemeHomOver t f') := L'.pointCommGroup hc' t
      show pushPt (L'.inv f' P).1 (L'.inv f' P).2 _ =
        L'.mul t (pushPt (L'.inv f' P).1 (L'.inv f' P).2 P₁) (pushPt (L'.inv f' P).1 (L'.inv f' P).2 P₂)
      rw [pushPt_inv, pushPt_inv, pushPt_inv, hP t]
      exact mul_inv _ _ }

/-- U1 step helper: membership in `homSubgroup` is `IsHomPt`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.mem_homSubgroup_iff` (checked against source). -/
theorem mem_homSubgroup_iff (Q : SchemeHomOver f' f') :
    letI := L'.pointCommGroup hc' f'; Q ∈ homSubgroup L' hc' ↔ IsHomPt L' Q := Iff.rfl

/-- U1 step helper: precomposition with `P` as a group homomorphism.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, definition `ActDict16.precompHom` (checked against source). -/
def precompHom (P : SchemeHomOver f' f') :
    letI := L'.pointCommGroup hc' f'; SchemeHomOver f' f' →* SchemeHomOver f' f' :=
  letI := L'.pointCommGroup hc' f'
  { toFun := fun Q => endComp P Q
    map_one' := by
      show endComp P (L'.one f') = L'.one f'
      rw [endComp_eq_pushPt]; exact pushPt_one L' P
    map_mul' := fun Q₁ Q₂ => by
      show endComp P (L'.mul f' Q₁ Q₂) = L'.mul f' (endComp P Q₁) (endComp P Q₂)
      rw [endComp_eq_pushPt, endComp_eq_pushPt, endComp_eq_pushPt]; exact pushPt_mul L' Q₁ Q₂ P }

/-- U1 step helper: `precompHom P Q = endComp P Q`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.precompHom_apply` (checked against source). -/
theorem precompHom_apply (P Q : SchemeHomOver f' f') :
    letI := L'.pointCommGroup hc' f'; precompHom L' hc' P Q = endComp P Q := rfl

/-- U1 step helper: postcomposition with a homomorphism `Q` as a group homomorphism.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, definition `ActDict16.postcompHom` (checked against source). -/
def postcompHom (Q : SchemeHomOver f' f') (hQ : IsHomPt L' Q) :
    letI := L'.pointCommGroup hc' f'; SchemeHomOver f' f' →* SchemeHomOver f' f' :=
  letI := L'.pointCommGroup hc' f'
  { toFun := fun P => endComp P Q
    map_one' := by
      show endComp (L'.one f') Q = L'.one f'
      rw [endComp_eq_pushPt]; exact hQ.map_one L' f'
    map_mul' := fun P₁ P₂ => by
      show endComp (L'.mul f' P₁ P₂) Q = L'.mul f' (endComp P₁ Q) (endComp P₂ Q)
      rw [endComp_eq_pushPt, endComp_eq_pushPt, endComp_eq_pushPt]; exact hQ f' P₁ P₂ }

/-- U1 step helper: `postcompHom Q hQ P = endComp P Q`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.postcompHom_apply` (checked against source). -/
theorem postcompHom_apply (Q : SchemeHomOver f' f') (hQ : IsHomPt L' Q) (P : SchemeHomOver f' f') :
    letI := L'.pointCommGroup hc' f'; postcompHom L' hc' Q hQ P = endComp P Q := rfl

variable {O : Type} [CommRing O]

/-- U1 step helper: a `WeilAction` is determined by its endomorphisms.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`Definitions/Def_CerednikDrinfeld_QMLatticeAction.lean`, theorem `CerednikDrinfeld.QM.LatticeAction.ext`
(checked against source), for `WeilAction O`. -/
theorem weilAction_ext {X Y : WeilAction O f' L'} (h : X.act = Y.act) : X = Y := by
  cases X; cases Y; cases h; rfl

/-- U1 step helper: the endomorphism `act x` of a `WeilAction` as a point of `A'` over `A'`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, definition `ActDict16.actPt` (checked against source), for
`WeilAction O` in place of `LatticeAction Λ`. -/
def actPt (i' : WeilAction O f' L') (x : O) : SchemeHomOver f' f' := ⟨i'.act x, i'.act_over x⟩

/-- U1 step helper: `act (x + y)` is the pointwise product of `act x` and `act y`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.actPt_add` (checked against source), for
`WeilAction O`. -/
theorem actPt_add (i' : WeilAction O f' L') (x y : O) :
    letI := L'.pointCommGroup hc' f'; actPt L' i' (x + y) = actPt L' i' x * actPt L' i' y := by
  have h := i'.act_add x y f' ⟨𝟙 A', Category.id_comp _⟩
  rw [pushPt_idPt, pushPt_idPt, pushPt_idPt] at h
  exact h

/-- U1 step helper: `x ↦ act x` as an additive homomorphism into the (additive) endomorphism group.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, definition `ActDict16.actHom` (checked against source), for
`WeilAction O`. -/
def actHom (i' : WeilAction O f' L') : letI := L'.pointCommGroup hc' f'; O →+ Additive (SchemeHomOver f' f') :=
  letI := L'.pointCommGroup hc' f'
  AddMonoidHom.mk' (fun x => Additive.ofMul (actPt L' i' x)) (fun x y => by
    show Additive.ofMul (actPt L' i' (x + y)) = Additive.ofMul (actPt L' i' x) + Additive.ofMul (actPt L' i' y)
    rw [actPt_add L' hc' i' x y]; rfl)

/-- U1 step helper: `act (∑ d j • v j) = ∏ (act (v j)) ^ d j`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.actPt_sum_zsmul` (checked against source), for
`WeilAction O`. -/
theorem actPt_sum_zsmul (i' : WeilAction O f' L') {ι : Type} (s : Finset ι) (d : ι → ℤ) (v : ι → O) :
    letI := L'.pointCommGroup hc' f'; actPt L' i' (∑ j ∈ s, d j • v j) = ∏ j ∈ s, actPt L' i' (v j) ^ d j := by
  let _ : CommGroup (SchemeHomOver f' f') := L'.pointCommGroup hc' f'
  have h := map_sum (actHom L' hc' i') (fun j => d j • v j) s
  simp only [map_zsmul] at h
  apply_fun Additive.toMul at h
  rw [toMul_sum] at h
  simp only [toMul_zsmul] at h
  exact h

end ActionTable

/-- U1 step helper: a power of `g` to a sum is the product of the powers.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.zpow_finsum` (checked against source). -/
theorem zpow_finsum {G : Type*} [CommGroup G] {ι : Type*} (g : G) (d : ι → ℤ) (s : Finset ι) :
    g ^ (∑ i ∈ s, d i) = ∏ i ∈ s, g ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- U1 step helper: expanding a doubly substituted table product.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.table_expand` (checked against source). -/
theorem table_expand {G : Type*} [CommGroup G] {n : ℕ} (E : Fin n → G) (c : Fin n → Fin n → Fin n → ℤ)
    (x y : Fin n → ℤ) :
    (∏ j, (∏ k, (∏ l, E l ^ c j k l) ^ y k) ^ x j) = ∏ l, E l ^ (∑ j, ∑ k, x j * y k * c j k l) := by
  simp only [← Finset.prod_zpow, ← zpow_mul, zpow_finsum]
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
  congr 1
  ring

/-- U1 step helper: coordinates of a product through the multiplication table `c` of `B`.
Source: FLT (2026) at 6e837e75, same `P2M/Sol` file, lemma `ActDict16.mul_coords` (checked against source). -/
theorem mul_coords {R : Type*} [Ring R] {n : ℕ} (B : Fin n → R) (c : Fin n → Fin n → Fin n → ℤ)
    (hc : ∀ j k, B j * B k = ∑ l, c j k l • B l) (x y : Fin n → ℤ) :
    (∑ j, x j • B j) * (∑ k, y k • B k) = ∑ l, (∑ j, ∑ k, x j * y k * c j k l) • B l := by
  rw [Finset.sum_mul_sum]
  simp_rw [smul_mul_smul_comm, hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]

/-- U1 step (action table): for a commutative ring `O` with a finite `ℤ`-basis `β`, multiplication table `c` and unit
row `u`, every `WeilAction` on a commutative group scheme `(f', L')` satisfies the table on the endomorphisms
`act (β j)`, and `r` homomorphisms `e j` satisfying the table are the `act (β j)` of exactly one `WeilAction`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `CerednikDrinfeld.QM.LatticeAction.table_and_existsUnique_of_table`
(`Theorems/Thm_CerednikDrinfeld_QM_LatticeAction_table_and_existsUnique_of_table.lean`; statement checked against
source), adapted from `LatticeAction Λ` (a lattice `Λ` in a quaternion algebra, basis of size `2 * 2`, with the order
hypothesis `hΛ`) to `WeilAction O` (a commutative ring `O`, basis of size `r`; the order hypothesis is not needed since
`O` is closed under products and contains `1`); proof: its `P2M/Sol` file, with the same replacement. -/
theorem weilAction_table_and_existsUnique_of_table (O : Type) [CommRing O] {r : ℕ} (β : Fin r → O)
    (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j)
    (c : Fin r → Fin r → Fin r → ℤ) (hc : ∀ j k : Fin r, β j * β k = ∑ l, c j k l • β l)
    (u : Fin r → ℤ) (hu : (1 : O) = ∑ l, u l • β l)
    {S' : Type} [CommRing S'] {A' : Scheme.{0}} (f' : A' ⟶ Spec (CommRingCat.of S')) (L' : RelativeGroupLaw S' f')
    (hc' : L'.IsCommutative) :
    (∀ i' : WeilAction O f' L',
        letI := L'.pointCommGroup hc' f'
        (∀ j k : Fin r,
            (∏ l, (⟨i'.act (β l), i'.act_over (β l)⟩ : SchemeHomOver f' f') ^ (c j k l)) =
              ⟨i'.act (β k) ≫ i'.act (β j), by rw [Category.assoc, i'.act_over, i'.act_over]⟩) ∧
        (∏ l, (⟨i'.act (β l), i'.act_over (β l)⟩ : SchemeHomOver f' f') ^ (u l)) = ⟨𝟙 A', Category.id_comp _⟩) ∧
    (∀ (e : Fin r → (A' ⟶ A')) (he : ∀ j, e j ≫ f' = f')
        (_hhom : ∀ (j : Fin r) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t f'),
          pushPt (e j) (he j) (L'.mul t P Q) = L'.mul t (pushPt (e j) (he j) P) (pushPt (e j) (he j) Q)),
        (letI := L'.pointCommGroup hc' f'
         (∀ j k : Fin r, (∏ l, (⟨e l, he l⟩ : SchemeHomOver f' f') ^ (c j k l)) =
            ⟨e k ≫ e j, by rw [Category.assoc, he, he]⟩) ∧
         (∏ l, (⟨e l, he l⟩ : SchemeHomOver f' f') ^ (u l)) = ⟨𝟙 A', Category.id_comp _⟩) →
        ∃! i' : WeilAction O f' L', ∀ j, i'.act (β j) = e j) := by
  classical
  let _ : CommGroup (SchemeHomOver f' f') := L'.pointCommGroup hc' f'
  refine ⟨?_, ?_⟩
  · intro i'
    refine ⟨fun j k => ?_, ?_⟩
    · change ∏ l, actPt L' i' (β l) ^ c j k l = _
      rw [← actPt_sum_zsmul L' hc' i' Finset.univ (c j k) β, ← hc j k]
      apply Subtype.ext
      exact i'.act_mul (β j) (β k)
    · change ∏ l, actPt L' i' (β l) ^ u l = _
      rw [← actPt_sum_zsmul L' hc' i' Finset.univ u β, ← hu]
      apply Subtype.ext
      exact i'.act_one
  · intro e he hhom htab
    obtain ⟨htab1, htab2⟩ := htab
    choose coord coord_spec using fun x : O => (hβ x).exists
    have coord_eq_of_eq : ∀ (x : O) (d : Fin r → ℤ), x = ∑ j, d j • β j → coord x = d :=
      fun x d h => (hβ x).unique (coord_spec x) h
    have coord_add : ∀ x y : O, coord (x + y) = coord x + coord y := fun x y => by
      apply coord_eq_of_eq
      conv_lhs => rw [coord_spec x, coord_spec y]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.add_apply, add_smul]
    have coord_basis : ∀ j : Fin r, coord (β j) = Pi.single j 1 := fun j => by
      apply coord_eq_of_eq
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    let E : Fin r → SchemeHomOver f' f' := fun j => ⟨e j, he j⟩
    have hEhom : ∀ j, IsHomPt L' (E j) := fun j => hhom j
    have hEmem : ∀ j, E j ∈ homSubgroup L' hc' := fun j => (mem_homSubgroup_iff L' hc' _).2 (hEhom j)
    let actB : O → SchemeHomOver f' f' := fun x => ∏ j, E j ^ coord x j
    have actB_def : ∀ x, actB x = ∏ j, E j ^ coord x j := fun x => rfl
    have actB_mem : ∀ x, actB x ∈ homSubgroup L' hc' := fun x =>
      (homSubgroup L' hc').prod_mem fun j _ => (homSubgroup L' hc').zpow_mem (hEmem j) _
    have actB_hom : ∀ x, IsHomPt L' (actB x) := fun x => (mem_homSubgroup_iff L' hc' _).1 (actB_mem x)
    have actB_add : ∀ x y, actB (x + y) = actB x * actB y := fun x y => by
      simp only [actB_def, coord_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    have actB_basis : ∀ j, actB (β j) = E j := fun j => by
      rw [actB_def, coord_basis, Finset.prod_eq_single j]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    have actB_one : actB 1 = ⟨𝟙 A', Category.id_comp _⟩ := by
      have hcu : coord 1 = u := coord_eq_of_eq _ u hu
      rw [actB_def, hcu]
      exact htab2
    have hcmp : ∀ j k, endComp (E k) (E j) = ∏ l, E l ^ c j k l := fun j k => by
      rw [htab1 j k]
      rfl
    have actB_mul : ∀ x y : O, actB (x * y) = endComp (actB y) (actB x) := fun x y => by
      have hco : coord (x * y) = fun l => ∑ j, ∑ k, coord x j * coord y k * c j k l := by
        apply coord_eq_of_eq
        conv_lhs => rw [coord_spec x, coord_spec y]
        exact mul_coords β c hc _ _
      rw [actB_def, hco]
      have h1 : endComp (actB y) (actB x) = ∏ j, (endComp (actB y) (E j)) ^ coord x j := by
        rw [actB_def x, ← precompHom_apply L' hc', map_prod]
        simp only [map_zpow, precompHom_apply]
      have h2 : ∀ j, endComp (actB y) (E j) = ∏ k, (endComp (E k) (E j)) ^ coord y k := fun j => by
        rw [actB_def y, ← postcompHom_apply L' hc' (E j) (hEhom j), map_prod]
        simp only [map_zpow, postcompHom_apply]
      rw [h1]
      simp only [h2, hcmp]
      exact (table_expand E c _ _).symm
    let I : WeilAction O f' L' :=
      { act := fun x => (actB x).1
        act_over := fun x => (actB x).2
        act_hom := fun x T t P Q => actB_hom x t P Q
        act_one := congrArg Subtype.val actB_one
        act_mul := fun x y => by
          show (actB (x * y)).1 = (actB y).1 ≫ (actB x).1
          rw [actB_mul x y]
          rfl
        act_add := fun x y T t P => by
          show pushPt (actB (x + y)).1 (actB (x + y)).2 P =
            L'.mul t (pushPt (actB x).1 (actB x).2 P) (pushPt (actB y).1 (actB y).2 P)
          rw [actB_add]
          exact pushPt_mul L' _ _ P }
    refine ⟨I, fun j => congrArg Subtype.val (actB_basis j), ?_⟩
    intro i'' hi''
    have hact : i''.act = I.act := by
      funext x
      show i''.act x = (actB x).1
      have hpt : actPt L' i'' x = actB x := by
        conv_lhs => rw [coord_spec x]
        rw [actPt_sum_zsmul L' hc' i'', actB_def]
        refine Finset.prod_congr rfl fun j _ => ?_
        have : actPt L' i'' (β j) = E j := Subtype.ext (hi'' j)
        rw [this]
      exact congrArg Subtype.val hpt
    exact weilAction_ext L' hact

end HodgeLean.Foundations.Library.Families.WeilModuliU1Table
