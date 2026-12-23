module

public import HodgeLean.Foundations.Program.G34Native.Assembly.SameFamilyCycleClass
public import HodgeLean.Foundations.Program.G34Native.MarkedSpreadBettiDefs
public import HodgeLean.Foundations.Program.WeilLocusSpreadingStatements
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertGrowthFromExpansion
public import HodgeLean.Foundations.Library.Hilbert.RelativeWordCycle
public import HodgeLean.Foundations.Library.Hilbert.ResolvedCycleParametrization

/-! # Same-family Hilbert incidence and boundary spreading

Assembly from explicit premises.
Implication from the effective class coverage and the proper, locally constant resolved words.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Singular
open Set MvPolynomial
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open scoped CategoryTheory.MonObj ContDiff Manifold BigOperators

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local macro "originPoint" : term => `((⟨0, wtr_zero_mem 4⟩ : B))
local macro "V(" m:term ")" : term => `(HQ ((F).univ $m).X (2 * f1_weilDegree ((F).univ $m)))
local macro "D(" m:term ")" : term => `(f1_weilDegree ((F).univ $m))
local macro "X(" m:term ")" : term => `(((F).univ $m).X.left)
local notation "Polys" => {p : Polynomial ℚ // Polynomial.natDegree p = 4}

local instance (m : B) : CompactSpace (X(m)) :=
  QuasiCompact.compactSpace_of_compactSpace ((F).univ m).X.hom

namespace Spread

/-- Assembly from explicit premises. Restrict Top’s universal ideal along a letter of a Hilbert word.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def sameFamilyRestrictedIdeal
    {M : Over (Spec ↧ℂ)}
    {relativeA : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hilbertSpace : ∀ P : Polynomial ℚ, P.natDegree = 4 → Over M.left)
    (universalIdeal : ∀ P hP, (pullback relativeA.total.hom (hilbertSpace P hP).hom).IdealSheafData)
    {m : B} {p : Polys} (a : HilbertPoint (hilbertSpace p.val p.property) (q m)) :
    (X(m)).IdealSheafData :=
  let H := hilbertSpace p.val p.property
  let lift : pullback relativeA.total.hom (q m).left ⟶
      pullback relativeA.total.hom H.hom :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a.left) (by
      have hBase : a.left ≫ H.hom = (q m).left := Over.w a
      rw [Category.assoc, hBase, pullback.condition])
  (universalIdeal p.val p.property).comap ((fibreIso m).inv.left ≫ lift)

example
    {M : Over (Spec ↧ℂ)}
    {relativeA : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hilbertSpace : ∀ P : Polynomial ℚ, P.natDegree = 4 → Over M.left)
    (universalIdeal : ∀ P hP, (pullback relativeA.total.hom (hilbertSpace P hP).hom).IdealSheafData)
    {m : B} {p : Polys} (a : HilbertPoint (hilbertSpace p.val p.property) (q m)) :
    let H := hilbertSpace p.val p.property
    let lift : pullback relativeA.total.hom (q m).left ⟶
        pullback relativeA.total.hom H.hom :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a.left) (by
        have hBase : a.left ≫ H.hom = (q m).left := Over.w a
        rw [Category.assoc, hBase, pullback.condition])
    sameFamilyRestrictedIdeal fibreIso hilbertSpace universalIdeal (p := p) a =
      (universalIdeal p.val p.property).comap ((fibreIso m).inv.left ≫ lift) := rfl

/-- Assembly from explicit premises. Read a resolved algebraic slot as a Hilbert point
over the orbit point of its boundary fibre.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def sameFamilyResolvedPoint {M S : Over (Spec ↧ℂ)}
    (projection : S ⟶ M) (point : ComplexPoint S) {H : Over M.left}
    (slot : S.left ⟶ H.left) {m : ComplexPoint M}
    (hResolvedOverOrbit : Point.map projection point = m)
    (hResolvedSlotOver : slot ≫ H.hom = projection.left) : HilbertPoint H m :=
  Over.homMk (point.left ≫ slot) (by
    change (point.left ≫ slot) ≫ H.hom = m.left
    rw [Category.assoc, hResolvedSlotOver]
    exact congrArg (fun a : ComplexPoint M ↦ a.left) hResolvedOverOrbit)

example {M S : Over (Spec ↧ℂ)}
    (projection : S ⟶ M) (point : ComplexPoint S) {H : Over M.left}
    (slot : S.left ⟶ H.left) {m : ComplexPoint M}
    (hOrbit : Point.map projection point = m) (hSlot : slot ≫ H.hom = projection.left) :
    (sameFamilyResolvedPoint projection point slot hOrbit hSlot).left = point.left ≫ slot := rfl


end Spread

set_option maxHeartbeats 400000 in
/-- Assembly from explicit premises. Derive exact incidence from coverage and the classes of restricted Hilbert words.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_same_family_word_incidence
    {M : Over (Spec ↧ℂ)}
    {relativeA : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hilbertSpace : ∀ P : Polynomial ℚ, P.natDegree = 4 → Over M.left)
    (universalIdeal : ∀ P hP, (pullback relativeA.total.hom (hilbertSpace P hP).hom).IdealSheafData)
    {W : Type} [AddCommGroup W] [Module ℚ W]
    (frame : ∀ m, V(m) ≃ₗ[ℚ] W)
    {Index : Type} {N : Index → Type}
    (π : ∀ i, N i → B) (cls : ∀ i, N i → W)
    (length : ∀ i, N i → ℕ) (poly : ∀ i (n : N i), Fin (length i n) → Polys)
    (resolution : ∀ i (n : N i) (j : Fin (length i n)),
      Spread.HilbertPoint
        (hilbertSpace (poly i n j).val (poly i n j).property) (q (π i n)))
    [cycleNoetherian : ∀ m : B, IsNoetherian ((F).univ m).X.left]
    (hClass : ∀ i n,
      cls i n = frame (π i n) (∑ j : Fin (length i n),
        let A := (F).univ (π i n)
        let J := Spread.sameFamilyRestrictedIdeal fibreIso hilbertSpace universalIdeal
          (p := poly i n j) (resolution i n j)
        Spread.fibreCycleClass A (codimensionFundamentalCycle J (f1_weilDegree A))))
    (hEffectiveClassCoverage : ∀ m v, v ∈ f1_fibreClasses (F).univ frame m →
      ∃ i, ∃ n : N i, π i n = m ∧ cls i n = v)
    : Spread.ExactIncidence (F).univ frame π cls := by
  intro m v
  refine ⟨hEffectiveClassCoverage m v, ?_⟩
  rintro ⟨i, n, rfl, rfl⟩
  rw [hClass i n]
  refine ⟨_, AddSubmonoid.sum_mem _ (fun j _ ↦ ?_), rfl⟩
  exact Spread.restrictedCycleClassEffective _ (Spread.sameFamilyRestrictedIdeal fibreIso
    hilbertSpace universalIdeal (p := poly i n j) (resolution i n j))

set_option maxHeartbeats 400000 in
/-- Assembly from explicit premises. Spread the Weil-algebraic locus using the same relative Hilbert witness as Top.
Source: G34 v1.5, §6, Lemma 6.1 and Theorem 6.2 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_same_family_spread_of_premises
    {M : Over (Spec ↧ℂ)}
    {relativeA : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hilbertSpace : ∀ P : Polynomial ℚ, P.natDegree = 4 → Over M.left)
    (universalIdeal : ∀ P hP, (pullback relativeA.total.hom (hilbertSpace P hP).hom).IdealSheafData)
    (L : d1_LocalSystem B)
    (mark : ∀ m, V(m) ≃ₗ[ℚ] L.fiber m)
    (originPath : ∀ m, Path.Homotopic.Quotient m originPoint)
    (hflat : ∀ m,
      (weilClassOf (finiteBetti_abelian ((F).univ m).X)
        (spec_bettiDeRhamIso_abelian ((F).univ m).X)
        (hodgeDecomposition_of_abelian ((F).univ m).X)
        (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
        ((F).member m).polarized.isWeilType).map
        ((mark m).trans (L.transport (originPath m))).toLinearMap =
      (weilClassOf (finiteBetti_abelian ((F).univ originPoint).X)
        (spec_bettiDeRhamIso_abelian ((F).univ originPoint).X)
        (hodgeDecomposition_of_abelian ((F).univ originPoint).X)
        (torusCohomology_cupProductOf ((F).univ originPoint).X) ((F).univ originPoint).W
        ((F).member originPoint).polarized.isWeilType).map (mark originPoint).toLinearMap)
    {Index : Type} [Countable Index] (dim : Index → ℕ)
    {N : Index → Type} [∀ i, TopologicalSpace (N i)] [∀ i, T2Space (N i)]
    [∀ i, ChartedSpace (Fin (dim i) → ℂ) (N i)]
    [∀ i, IsManifold 𝓘(ℂ, Fin (dim i) → ℂ) ω (N i)]
    (π : ∀ i, N i → B) (cls : ∀ i, N i → L.fiber originPoint)
    (hProper : ∀ i, IsProperMap (π i))
    (hHolomorphic : ∀ i, ContMDiff 𝓘(ℂ, Fin (dim i) → ℂ) 𝓘(ℂ, Fin (4 ^ 2) → ℂ) ω (π i))
    (hLocalConstancy : ∀ i, IsLocallyConstant (cls i))
    (length : Index → ℕ) (poly : ∀ i, Fin (length i) → Polys)
    (resolvedSource : Index → Over (Spec ↧ℂ))
    (resolvedProjection : ∀ i, resolvedSource i ⟶ M)
    (resolvedPoint : ∀ i, N i → ComplexPoint (resolvedSource i))
    (resolvedSlot : ∀ i j,
      (resolvedSource i).left ⟶ (hilbertSpace (poly i j).val (poly i j).property).left)
    (hResolvedOverOrbit : ∀ i n, Point.map (resolvedProjection i) (resolvedPoint i n) = q (π i n))
    (hResolvedSlotOver : ∀ i j,
      resolvedSlot i j ≫ (hilbertSpace (poly i j).val (poly i j).property).hom =
        (resolvedProjection i).left)
    [cycleNoetherian : ∀ m : B, IsNoetherian ((F).univ m).X.left]
    (hClass : ∀ i n,
      cls i n = ((mark (π i n)).trans (L.transport (originPath (π i n)))) (∑ j : Fin (length i),
        let A := (F).univ (π i n)
        let J := Spread.sameFamilyRestrictedIdeal fibreIso hilbertSpace universalIdeal
          (p := poly i j)
          (Spread.sameFamilyResolvedPoint (resolvedProjection i) (resolvedPoint i n)
            (resolvedSlot i j) (hResolvedOverOrbit i n) (hResolvedSlotOver i j))
        Spread.fibreCycleClass A (codimensionFundamentalCycle J (f1_weilDegree A))))
    (hEffectiveClassCoverage : ∀ m v, v ∈ f1_fibreClasses (F).univ
        (fun m ↦ (mark m).trans (L.transport (originPath m))) m →
      ∃ i, ∃ n : N i, π i n = m ∧ cls i n = v)
    : ∃ C : Set (Set B), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧
        {m | wtr_WeilAlg ((F).univ m)} = ⋃₀ C := by
  let frame := fun m ↦ (mark m).trans (L.transport (originPath m))
  let W := (weilClassOf (finiteBetti_abelian ((F).univ originPoint).X)
    (spec_bettiDeRhamIso_abelian ((F).univ originPoint).X)
    (hodgeDecomposition_of_abelian ((F).univ originPoint).X)
    (torusCohomology_cupProductOf ((F).univ originPoint).X) ((F).univ originPoint).W
    ((F).member originPoint).polarized.isWeilType).map (mark originPoint).toLinearMap
  exact weilAlgLocusSpreading (E := Fin (4 ^ 2) → ℂ) (V := L.fiber originPoint)
    (F).univ frame W (fun m _ ↦ hflat m)
    (fun m ↦ ((F).member m).polarized.isWeilType)
    { «ι» := Index
      dim := dim
      P := N
      π := π
      proper := hProper
      holomorphic := hHolomorphic
      cls := cls
      cls_locallyConstant := hLocalConstancy
      incidence := g34_same_family_word_incidence fibreIso hilbertSpace universalIdeal frame π cls
        (fun i _ ↦ length i) (fun i _ ↦ poly i)
        (fun i n j ↦ Spread.sameFamilyResolvedPoint (resolvedProjection i) (resolvedPoint i n)
          (resolvedSlot i j) (hResolvedOverOrbit i n) (hResolvedSlotOver i j))
        hClass hEffectiveClassCoverage }

end HodgeLean.Foundations.Program.G34Native
