module

/- CONTAINS MODIFIED CODE FOR g34-lean (2026), changed by Benjamin Severn. Source: https://github.com/Paul-Lez/HodgeConjecture at commit 2ead713179628a3c738197d5996f51c8a9c886ac; its proofs were carried over from the complex numbers to any field.
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeConjecture.Mathlib.AlgebraicGeometry.Over.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Mathlib.RingTheory.SmoothKrullDimension
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section

/-! Relative dimension over an arbitrary field.

These arguments retain the standard-smooth polynomial factorization and chart arguments
of HodgeConjecture SmoothKrullDimension, SmoothCoordinates, DimensionFormula,
PointwiseDimension and Equidimensional at 2ead713, replacing the fixed complex field
by an arbitrary field. No upstream declarations are changed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Topology TopologicalSpace AlgebraicGeometry
namespace HodgeLean.Papers.YunG2.Draft.FieldDimension
attribute [local instance] overSpecAlgebra
lemma ringKrullDim_eq_field {k S : Type*} [Field k] [CommRing S]
    [Nontrivial S] {f : k →+* S} {d : ℕ}
    (hf : f.IsStandardSmoothOfRelativeDimension d) : ringKrullDim S = d := by
  obtain ⟨g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let : Algebra (MvPolynomial (Fin d) k) S := g.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin d) k) S :=
    RingHom.etale_algebraMap.mp hg
  obtain ⟨P, hP⟩ := Ideal.exists_maximal S
  let : P.IsMaximal := hP
  have hfiniteType : (algebraMap (MvPolynomial (Fin d) k) S).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have hunder : (P.under (MvPolynomial (Fin d) k)).IsMaximal :=
    hfiniteType.isMaximal_comap_of_isJacobsonRing P
  have hheight : P.height = d := by
    rw [Algebra.QuasiFinite.height_eq_height_under (R := MvPolynomial (Fin d) k)]
    exact MvPolynomial.height_eq_fin_of_isMaximal k d
      (P.under (MvPolynomial (Fin d) k))
  apply le_antisymm
    (by simpa only [ringKrullDim_eq_zero_of_field, WithBot.coe_zero, zero_add]
      using hf.ringKrullDim_le_add)
  change (↑(d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim S
  have hlower : (↑P.height : WithBot ℕ∞) ≤ ringKrullDim S :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  rwa [← hheight]


variable {k : Type} [Field k]
section Coordinates
variable {Y : Scheme} (f : Y ⟶ Spec ↧k)
lemma Smooth.exists_affine_isStandardSmooth [Smooth f] (x : Y) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V), x ∈ V ∧
      (f.appLE ⊤ V (by simp)).hom.IsStandardSmooth := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  have hUtop : U = ⊤ := le_antisymm le_top fun y _ ↦ by
    rw [show y = f x from Subsingleton.elim _ _]
    exact e hxV
  subst U
  exact ⟨V, hV, hxV, hf⟩

variable (X : Over (Spec ↧k))

lemma SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
    {d : ℕ} [SmoothOfRelativeDimension d f] (x : Y) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V), x ∈ V ∧
      (f.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) x
  have hUtop : U = ⊤ := le_antisymm le_top fun y _ ↦ by
    rw [show y = f x from Subsingleton.elim _ _]
    exact e hxV
  subst U
  exact ⟨V, hV, hxV, hf⟩

lemma algebraMap_isStandardSmoothOfRelativeDimension {d : ℕ} {V : X.left.Opens}
    (h : (X.hom.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension d) :
    (algebraMap k Γ(X.left, V)).IsStandardSmoothOfRelativeDimension d := by
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso ↧k).symm.commRingCatIsoToRingEquiv h


end Coordinates

variable {X : Scheme} (f : X ⟶ Spec ↧k)

section FixedDimension
variable (d : ℕ)
lemma relative_orderKrullDim_le_field
    [SmoothOfRelativeDimension d f] : Order.krullDim X ≤ d := by
  apply Scheme.orderKrullDim_le_of_exists_open_orderKrullDim_le X d
  intro x
  obtain ⟨U, hU, hxU, hsmooth⟩ :=
    SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
      (d := d) f x
  refine ⟨U, hxU, ?_⟩
  rw [orderKrullDim_affineOpen_eq_ringKrullDim U hU]
  have hle := (algebraMap_isStandardSmoothOfRelativeDimension
    (d := d) (Over.mk f) hsmooth).ringKrullDim_le_add
  change ringKrullDim Γ(X, U) ≤ ringKrullDim k + d at hle
  simp only [ringKrullDim_eq_zero_of_field, WithBot.coe_zero, zero_add] at hle
  exact hle

lemma relative_orderKrullDim_eq_field [IsIntegral X]
    [SmoothOfRelativeDimension d f] : Order.krullDim X = d := by
  apply le_antisymm
    (relative_orderKrullDim_le_field (f := f) (d := d))
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hU, hxU, hsmooth⟩ :=
    SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
      (d := d) f x
  let : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hUdim : Order.krullDim U = d := by
    rw [orderKrullDim_affineOpen_eq_ringKrullDim U hU]
    exact ringKrullDim_eq_field (algebraMap_isStandardSmoothOfRelativeDimension
      (d := d) (Over.mk f) hsmooth)
  rw [← hUdim, ← Scheme.topologicalKrullDim_eq_orderKrullDim U.toScheme,
    ← Scheme.topologicalKrullDim_eq_orderKrullDim X]
  exact U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le


end FixedDimension

/-- A standard-smooth ring map is standard smooth of some relative dimension, read off from any
submersive presentation. -/
lemma RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension {R S : Type*}
    [CommRing R] [CommRing S] {φ : R →+* S} (h : φ.IsStandardSmooth) :
    ∃ n : ℕ, φ.IsStandardSmoothOfRelativeDimension n := by
  let := φ.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

/-- Shrinking an affine chart to a basic open preserves the relative dimension, because sections
over the basic open are a localization away of the sections over the chart. -/
lemma isStandardSmoothOfRelativeDimension_appLE_basicOpen {U : X.Opens} {n : ℕ}
    (hU : IsAffineOpen U) (g : Γ(X, U))
    (h : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n) :
    (f.appLE ⊤ (X.basicOpen g) (by simp)).hom.IsStandardSmoothOfRelativeDimension n := by
  have hloc := hU.isLocalization_basicOpen g
  have key :=
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).2
      Γ(X, X.basicOpen g) g (f.appLE ⊤ U (by simp)).hom h
  have hcomp : (f.appLE ⊤ (X.basicOpen g) (by simp)).hom =
      (algebraMap Γ(X, U) Γ(X, X.basicOpen g)).comp (f.appLE ⊤ U (by simp)).hom := by
    have := f.appLE_map (U := ⊤) (V := U) (V' := X.basicOpen g) (by simp)
      (homOfLE (X.basicOpen_le g)).op
    rw [← this]
    rfl
  rwa [hcomp]

/-- On a nonempty affine chart where the structure map is standard smooth of relative dimension
`n`, the Krull dimension of the chart is `n`. -/
lemma orderKrullDim_eq_of_isStandardSmoothOfRelativeDimension {U : X.Opens} {n : ℕ}
    (hU : IsAffineOpen U) [Nonempty U]
    (h : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n) :
    Order.krullDim U = n := by
  rw [orderKrullDim_affineOpen_eq_ringKrullDim U hU]
  exact ringKrullDim_eq_field (algebraMap_isStandardSmoothOfRelativeDimension (Over.mk f) h)

/-- The Krull dimension of an open subscheme does not exceed that of the ambient scheme. -/
lemma orderKrullDim_mono {U V : X.Opens} (h : U ≤ V) : Order.krullDim U ≤ Order.krullDim V := by
  rw [← Scheme.topologicalKrullDim_eq_orderKrullDim U.toScheme,
    ← Scheme.topologicalKrullDim_eq_orderKrullDim V.toScheme]
  exact (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- Half of the chart-independence, given a point in both charts: shrink the first chart to a basic
open contained in the second. -/
private lemma isStandardSmoothOfRelativeDimension_le {U V : X.Opens} {n m : ℕ}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) [Nonempty V]
    (hn : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n)
    (hm : (f.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension m)
    {x : X} (hxU : x ∈ U) (hxV : x ∈ V) : n ≤ m := by
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hxU
  have hne : Nonempty (X.basicOpen g) := ⟨⟨x, hxg⟩⟩
  have hZ : Order.krullDim (X.basicOpen g) = n :=
    orderKrullDim_eq_of_isStandardSmoothOfRelativeDimension f (hU.basicOpen g)
      (isStandardSmoothOfRelativeDimension_appLE_basicOpen f hU g hn)
  have hVdim : Order.krullDim V = m :=
    orderKrullDim_eq_of_isStandardSmoothOfRelativeDimension f hV hm
  have := orderKrullDim_mono (X := X) hgV
  rw [hZ, hVdim] at this
  exact_mod_cast this

/-- On an integral scheme, the relative dimension of a standard-smooth affine chart does not depend
on the chart. -/
lemma isStandardSmoothOfRelativeDimension_eq [IsIntegral X] {U V : X.Opens} {n m : ℕ}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) [Nonempty U] [Nonempty V]
    (hn : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n)
    (hm : (f.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension m) : n = m := by
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨y⟩ := ‹Nonempty V›
  obtain ⟨z, hzU, hzV⟩ : ((U : Set X) ∩ (V : Set X)).Nonempty := by
    obtain ⟨z, -, hz⟩ := (IrreducibleSpace.isIrreducible_univ X).2 (U : Set X) (V : Set X) U.2 V.2
      ⟨x.1, trivial, x.2⟩ ⟨y.1, trivial, y.2⟩
    exact ⟨z, hz⟩
  exact le_antisymm (isStandardSmoothOfRelativeDimension_le f hU hV hn hm hzU hzV)
    (isStandardSmoothOfRelativeDimension_le f hV hU hm hn hzV hzU)

/-- A smooth integral scheme over a field is smooth of a single relative dimension. -/
lemma Smooth.exists_smoothOfRelativeDimension [IsIntegral X] [Smooth f] :
    ∃ n : ℕ, SmoothOfRelativeDimension n f := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨V₀, hV₀, hx₀, hs₀⟩ := Smooth.exists_affine_isStandardSmooth f x₀
  have hne₀ : Nonempty V₀ := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨n, hn⟩ := RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs₀
  refine ⟨n, ⟨fun x ↦ ?_⟩⟩
  obtain ⟨V, hV, hxV, hs⟩ := Smooth.exists_affine_isStandardSmooth f x
  have hne : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨m, hm⟩ := RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs
  refine ⟨⊤, isAffineOpen_top _, V, hV, hxV, by simp, ?_⟩
  rwa [isStandardSmoothOfRelativeDimension_eq f hV₀ hV hn hm]

/-- The relative dimension of a smooth integral scheme over a field is unique: any `d` certifying
smoothness of relative dimension is `dim X`. This is the converse direction of
`SmoothOfRelativeDimension.of_isIntegral`, and it is what lets a bound relative dimension be
eliminated in favour of the canonical one. -/
theorem SmoothOfRelativeDimension.dim_eq [IsIntegral X] [Smooth f] (d : ℕ)
    [SmoothOfRelativeDimension d f] : dim X = d := by
  rw [TopologicalSpace.dim_eq_krullDim,
    relative_orderKrullDim_eq_field (f := f) (d := d)]
  simp

/-- A smooth integral scheme over a field is smooth of relative dimension `dim X`.

This is what makes the relative dimension of a smooth integral scheme over a field redundant data: it
is recovered from the scheme as `dim X`. -/
instance SmoothOfRelativeDimension.of_isIntegral [IsIntegral X] [Smooth f] :
    SmoothOfRelativeDimension (dim X) f := by
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension f
  have hdim : dim X = n := by
    rw [TopologicalSpace.dim_eq_krullDim,
      relative_orderKrullDim_eq_field (f := f) (d := n)]
    simp
  rwa [hdim]


end HodgeLean.Papers.YunG2.Draft.FieldDimension

#print axioms HodgeLean.Papers.YunG2.Draft.FieldDimension.SmoothOfRelativeDimension.dim_eq
