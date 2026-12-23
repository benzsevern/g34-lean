/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_OModulePresheaf_ker_d_succ_le_range_d_of_isQuasicoherent.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.BaseChange.CechCochainLocalization
public import HodgeLean.Foundations.Library.Hilbert.CechFiniteKoszul

@[expose] public section

/-! # Finite subsets and the native ordered cover indices -/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.OrderedAffineCover
variable {X : Scheme.{u}} (K : X.OrderedAffineCover)

def indexSet {q : ℕ} (s : K.Idx q) : Finset K.ι := Finset.univ.image s.1

theorem card_indexSet {q : ℕ} (s : K.Idx q) : (K.indexSet s).card = q + 1 := by
  rw [indexSet, Finset.card_image_of_injective _ s.2.injective,
    Finset.card_univ, Fintype.card_fin]

def indexOfSet {q : ℕ} (S : Finset K.ι) (hS : S.card = q + 1) : K.Idx q :=
  ⟨S.orderEmbOfFin hS, (S.orderEmbOfFin hS).strictMono⟩

theorem indexSet_indexOfSet {q : ℕ} (S : Finset K.ι) (hS : S.card = q + 1) :
    K.indexSet (K.indexOfSet S hS) = S :=
  Finset.image_orderEmbOfFin_univ S hS

theorem index_eq_of_set {q : ℕ} {s t : K.Idx q}
    (h : K.indexSet s = K.indexSet t) : s = t := by
  apply Subtype.ext
  have hs : s.1 = (K.indexSet s).orderEmbOfFin (K.card_indexSet s) :=
    Finset.orderEmbOfFin_unique _
      (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) s.2
  rw [hs]
  exact (Finset.orderEmbOfFin_unique (K.card_indexSet s)
    (fun j => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) t.2).symm

theorem indexOfSet_indexSet {q : ℕ} (s : K.Idx q) :
    K.indexOfSet (K.indexSet s) (K.card_indexSet s) = s :=
  K.index_eq_of_set (K.indexSet_indexOfSet _ _)

theorem indexSet_face {q : ℕ} (s : K.Idx (q + 1)) (j : Fin (q + 2)) :
    K.indexSet (K.face s j) = (K.indexSet s).erase (s.1 j) := by
  classical
  ext x
  simp only [indexSet, face, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨s.2.injective.ne (Fin.succAbove_ne j k), Fin.succAbove j k, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg s.1 h))
    exact ⟨k', rfl⟩

theorem card_filter_indexSet {q : ℕ} (s : K.Idx q) (j : Fin (q + 1)) :
    ((K.indexSet s).filter (· < s.1 j)).card = (j : ℕ) := by
  classical
  have hh : (K.indexSet s).filter (· < s.1 j) = (Finset.Iio j).image s.1 := by
    ext x
    simp only [indexSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      exact ⟨k, s.2.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, s.2 hk⟩
  rw [hh, Finset.card_image_of_injective _ s.2.injective, Fin.card_Iio]

theorem indexSign {q : ℕ} (s : K.Idx q) (j : Fin (q + 1)) :
    HodgeLean.Foundations.Library.Hilbert.finiteCechSign (R := ℤ)
      (K.indexSet s) (s.1 j) = (-1 : ℤ) ^ (j : ℕ) := by
  unfold HodgeLean.Foundations.Library.Hilbert.finiteCechSign
  rw [K.card_filter_indexSet]

#print axioms indexSet
#print axioms card_indexSet
#print axioms indexOfSet
#print axioms indexSet_indexOfSet
#print axioms index_eq_of_set
#print axioms indexOfSet_indexSet
#print axioms indexSet_face
#print axioms card_filter_indexSet
#print axioms indexSign
end AlgebraicGeometry.Scheme.OrderedAffineCover
