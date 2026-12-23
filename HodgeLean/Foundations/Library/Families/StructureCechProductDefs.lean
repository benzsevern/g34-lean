module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Defs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProduct

open WeilModuliSmallLiftAxisH1
open WeilModuliSmallLiftRosatiRigid (OneCochain)

/-- Pull back a cochain and restrict it to the overlaps of a specified refinement.
Source: Stacks Project (2026), Section 20.9 (Tag 01ED). -/
def refinedPullbackOneCochain {X Y : Scheme.{u}} (g : Y ⟶ X)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (index : L.ι → K.ι)
    (h : ∀ a, L.U a ≤ g ⁻¹ᵁ K.U (index a)) (z : OneCochain K.U) : OneCochain L.U :=
  fun a b => (g.appLE (K.U (index a) ⊓ K.U (index b)) (L.U a ⊓ L.U b)
    (inf_le_inf (h a) (h b))).hom (z (index a) (index b))

/-- The affine-cover comparison, including naturality with respect to a refinement
of a preimage cover.
Source: Stacks Project (2026), Lemmas 20.11.2, 20.11.3, 20.24.1 and 30.2.2
(Tags 01EQ, 0B8R, 02FU and 01XB, checked against source). -/
def StructureCechAffineH1Comparison : Prop :=
  ∃ compare : ∀ (X : Scheme.{u}) (K : X.OrderedAffineCover),
      structureCechCocycles K.U →+ StructureH1 X,
    (∀ X K, Function.Surjective (compare X K)) ∧
    (∀ X K (z : structureCechCocycles K.U),
      compare X K z = 0 ↔ IsStructureCechCoboundary K.U z.1) ∧
    ∀ {X Y : Scheme.{u}} (g : Y ⟶ X) (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover)
        (index : L.ι → K.ι) (h : ∀ a, L.U a ≤ g ⁻¹ᵁ K.U (index a))
        (z : structureCechCocycles K.U)
        (hz : IsStructureCechCocycle L.U (refinedPullbackOneCochain g K L index h z.1)),
      compare Y L ⟨_, hz⟩ = structureH1Pullback g (compare X K z)

/-- Sections of the structure sheaf with their action by the affine base ring.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ). -/
abbrev RelativeSections {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (U : X.Opens) :=
  (OModulePresheaf.unit (f ≫ S.isoSpec.hom)).obj U

/-- All ordered pairs of indices are used so cochains can be evaluated under arbitrary
refinement maps. The scalar action is induced by the structure morphism.
Source: Stacks Project (2026), Section 20.9 (Tag 01ED). -/
abbrev RelativeOneCochain {S X : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (K : X.OrderedAffineCover) :=
  ∀ a b, RelativeSections f (K.U a ⊓ K.U b)

/-- The two external products of degree-one cochains with degree-zero global sections,
together with their formulas on pure tensors and their behavior on cocycles and boundaries.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ). -/
def StructureCechExternalCups {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) : Prop :=
  let R := Γ(S, ⊤)
  ∃ (cupLeft : RelativeOneCochain f K ⊗[R] RelativeSections g ⊤ →ₗ[R]
        RelativeOneCochain (p ≫ f) M)
    (cupRight : RelativeSections f ⊤ ⊗[R] RelativeOneCochain g L →ₗ[R]
        RelativeOneCochain (p ≫ f) M),
    (∀ x s a b, cupLeft (x ⊗ₜ[R] s) a b =
      refinedPullbackOneCochain p K M left hleft x a b *
        (q.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s) ∧
    (∀ s y a b, cupRight (s ⊗ₜ[R] y) a b =
      (p.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s *
        refinedPullbackOneCochain q L M right hright y a b) ∧
    (∀ x s, IsStructureCechCocycle K.U x →
      IsStructureCechCocycle M.U (cupLeft (x ⊗ₜ[R] s))) ∧
    (∀ s y, IsStructureCechCocycle L.U y →
      IsStructureCechCocycle M.U (cupRight (s ⊗ₜ[R] y))) ∧
    (∀ x s, IsStructureCechCoboundary K.U x →
      IsStructureCechCoboundary M.U (cupLeft (x ⊗ₜ[R] s))) ∧
    (∀ s y, IsStructureCechCoboundary L.U y →
      IsStructureCechCoboundary M.U (cupRight (s ⊗ₜ[R] y)))

/-- Every degree-one cocycle differs from a sum of two refined pullbacks by a boundary.
Source: Stacks Project (2026), Lemmas 20.24.1 and 36.23.1 (Tags 02FU and 0FLQ). -/
def StructureCechProjectionGeneration {X Y P : Scheme.{u}}
    (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) : Prop :=
  ∀ z : structureCechCocycles M.U,
    ∃ x : structureCechCocycles K.U, ∃ y : structureCechCocycles L.U,
      IsStructureCechCoboundary M.U
        (z.1 - (refinedPullbackOneCochain p K M left hleft x.1 +
          refinedPullbackOneCochain q L M right hright y.1))

/-- The degree-one external products are the two pullbacks multiplied by global sections
from the other factor. If both units give universal degree zero, their images with unit
coefficients, which are the two refined pullbacks, generate the product cocycles modulo
coboundaries.
Source: Stacks Project (2026), Lemmas 36.23.1 and 36.32.6 (Tags 0FLQ and 0E0L). -/
def StructureCechProductDegreeOne {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) : Prop :=
  StructureCechExternalCups f g p q K L M left right hleft hright ∧
    ((∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop) →
      (∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd g t).appTop) →
      StructureCechProjectionGeneration p q K L M left right hleft hright)

#print axioms refinedPullbackOneCochain
#print axioms StructureCechAffineH1Comparison
#print axioms RelativeSections
#print axioms RelativeOneCochain
#print axioms StructureCechExternalCups
#print axioms StructureCechProjectionGeneration
#print axioms StructureCechProductDegreeOne

end HodgeLean.Foundations.Library.Families.StructureCechProduct
