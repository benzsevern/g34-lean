module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Analytic.HolomorphicPullback
import HodgeLean.Foundations.Library.Analytic.AlgebraicManifoldFamilyProofs
import HodgeLean.Foundations.Library.Analytic.IntegralComponentResolution
import HodgeLean.Foundations.Library.Hilbert.FiniteFibreProduct
import HodgeLean.Foundations.Library.Hilbert.FiniteFibreProductComponents
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.List.OfFn

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open HodgeLean.Papers HodgeLean.Foundations.Analytic HodgeLean.Foundations.Library.Hilbert
open TopologicalSpace
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34ResolvedHilbertWords

local notation "B" => wtr_Domain 4
local notation "E" => (Fin (4 ^ 2) → ℂ)
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "F" => boundary_g34_universalFamily
local notation "Polys" => {P : Polynomial ℚ // Polynomial.natDegree P = 4}

variable {M : Over CSpec} {A : RelativeAbelianScheme M.left}
  {q : B → ComplexPoint M} {fibreIso : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}

private def overFanLimit {S : Scheme.{0}} {k : ℕ} (X : Fin k → Over S)
    {P : WidePullbackCone (fun j ↦ (X j).hom)} (hP : IsLimit P) :
    IsLimit (Fan.mk (Over.mk P.base) (fun j ↦ Over.homMk (P.π j) (P.condition j))) := by
  let lift (s : Fan X) : s.pt ⟶ Over.mk P.base :=
    Over.homMk (WidePullbackCone.IsLimit.lift hP s.pt.hom (fun j ↦ (s.proj j).left)
      (fun j ↦ Over.w (s.proj j))) (WidePullbackCone.IsLimit.lift_base hP _ _ _)
  have hlift (s : Fan X) (j : Fin k) : (lift s).left ≫ P.π j = (s.proj j).left :=
    WidePullbackCone.IsLimit.lift_π hP s.pt.hom (fun j ↦ (s.proj j).left)
      (fun j ↦ Over.w (s.proj j)) j
  refine Fan.IsLimit.mk _ lift (fun s j ↦ Over.OverMorphism.ext (hlift s j)) ?_
  intro s m hm
  apply Over.OverMorphism.ext
  refine WidePullbackCone.IsLimit.hom_ext hP ((Over.w m).trans (Over.w (lift s)).symm) ?_
  intro j
  exact (congrArg (fun a : s.pt ⟶ X j ↦ a.left) (hm j)).trans (hlift s j).symm

private theorem componentsAsIdeals {S : Scheme.{0}} [IsNoetherian S]
    {k : ℕ} {X : Fin k → Scheme.{0}} {f : ∀ j, X j ⟶ S}
    (P : FiniteFibreProduct.Product f)
    (hft : ∀ j, LocallyOfFiniteType (f j)) (hqc : ∀ j, QuasiCompact (f j)) :
    ∃ (n : ℕ) (I : Fin n → P.cone.pt.IdealSheafData),
      (∀ j, IsIntegral (I j).subscheme ∧
        Set.range (I j).subschemeι ∈ irreducibleComponents P.cone.pt) ∧
      ∀ z : CSpec ⟶ P.cone.pt, ∃ j, ∃ w : CSpec ⟶ (I j).subscheme,
        w ≫ (I j).subschemeι = z := by
  obtain ⟨n, e, Y, ι, hι, hcover⟩ :=
    FiniteFibreProductComponents.exists_reducedIrreducibleComponents P.cone P.isLimit hft hqc
  let (j : Fin n) : IsClosedImmersion (ι j) := (hι j).2.1
  refine ⟨n, fun j ↦ (ι j).ker, ?_, ?_⟩
  · intro j
    let := (hι j).1
    refine ⟨IsIntegral.of_isIso (ι j).toImage, ?_⟩
    have hr : Set.range (ι j).ker.subschemeι = Set.range (ι j) := by
      calc
        Set.range (ι j).ker.subschemeι =
            Set.range ((ι j).toImage ≫ (ι j).ker.subschemeι) := by
          rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
            ((ι j).toImage).surjective.range_eq, Set.image_univ]
        _ = Set.range (ι j) := congrArg (fun f : Y j ⟶ P.cone.pt ↦ Set.range f)
          (ι j).toImage_imageι
    rw [hr, (hι j).2.2]
    exact (e j).property
  · intro z
    obtain ⟨j, w, hw⟩ := hcover z
    exact ⟨j, w ≫ (ι j).toImage, by rw [Category.assoc, (ι j).toImage_imageι, hw]⟩

private theorem listWord_eq (H : HilbertModel M A q fibreIso) {m : B}
    {k : ℕ} (polys : Fin k → Polys)
    (points : ∀ j, Spread.HilbertPoint (H.representative (polys j).1 (polys j).2).space (q m))
    (l : List Polys) (hl : l.length = k)
    (hpoly : ∀ j : Fin l.length, l.get j = polys (Fin.cast hl j)) :
    (⟨l.length, l.get, fun j ↦ (hpoly j).symm ▸ points (Fin.cast hl j)⟩ : HilbertWord H m) =
      ⟨k, polys, points⟩ := by
  subst k
  have h : l.get = polys := funext hpoly
  subst polys
  rfl

private theorem exists_listWord (H : HilbertModel M A q fibreIso) {m : B} (a : HilbertWord H m) :
    ∃ (l : List Polys) (points : ∀ j : Fin l.length,
      Spread.HilbertPoint (H.representative (l.get j).1 (l.get j).2).space (q m)),
      (⟨l.length, l.get, points⟩ : HilbertWord H m) = a := by
  rcases a with ⟨k, polys, points⟩
  let l := List.ofFn polys
  have hl : l.length = k := List.length_ofFn
  have hpoly (j : Fin l.length) : l.get j = polys (Fin.cast hl j) := List.get_ofFn polys j
  exact ⟨l, _, listWord_eq H polys points l hl hpoly⟩

/-- Ordered degree-four Hilbert words are covered by the analytic pullbacks of the
resolutions of their reduced product components, given local inverses on the marked base.
Source: G34 v1.5, §6, Lemma 6.1 `lem:locus`, TeX lines 357, 359 and 361 (checked against source). -/
theorem exists_resolvedHilbertWords_of_localInverses (H : HilbertModel M A q fibreIso)
    (hq : letI := H.finiteType; letI := H.quasiCompact; letI := H.separated
      HolomorphicPullback.HasAnalyticLocalInverses (an_manifoldSpace E B) (f4_analytification M) q) :
    Nonempty (ResolvedWords H) := by
  classical
  let := H.finiteType
  let := H.quasiCompact
  let := H.separated
  let X (l : List Polys) (j : Fin l.length) := (H.representative (l.get j).1 (l.get j).2).space
  let hprojective (l : List Polys) (j : Fin l.length) : IsProjective (X l j).hom :=
    (H.representative (l.get j).1 (l.get j).2).projective
  let P (l : List Polys) := FiniteFibreProduct.finiteFibreProduct
    (fun j : Fin l.length ↦ (X l j).hom) (hprojective l)
  let : IsLocallyNoetherian M.left := LocallyOfFiniteType.isLocallyNoetherian M.hom
  let : CompactSpace M.left := QuasiCompact.compactSpace_of_compactSpace M.hom
  let : IsNoetherian M.left := AlgebraicGeometry.IsNoetherian.mk
  have hcomponents (l : List Polys) := componentsAsIdeals (P l)
    (fun j ↦ inferInstanceAs (LocallyOfFiniteType (X l j).hom))
    (fun j ↦ inferInstanceAs (QuasiCompact (X l j).hom))
  choose n I hI hcover using hcomponents
  let Index := Σ l : List Polys, Fin (n l)
  let productBase (l : List Polys) : Over M.left := Over.mk (P l).cone.base
  let component (i : Index) : Over CSpec :=
    Over.mk ((I i.1 i.2).subschemeι ≫ (P i.1).cone.base ≫ M.hom)
  let incl (i : Index) : component i ⟶ M :=
    Over.homMk ((I i.1 i.2).subschemeι ≫ (P i.1).cone.base) (Category.assoc _ _ _)
  have hresolve (i : Index) : Nonempty (IntegralComponentResolution (component i)) := by
    let : IsIntegral (component i).left := (hI i.1 i.2).1
    let := (P i.1).proper
    let : LocallyOfFiniteType (component i).hom := inferInstanceAs
      (LocallyOfFiniteType ((I i.1 i.2).subschemeι ≫ (P i.1).cone.base ≫ M.hom))
    let : QuasiCompact (component i).hom := inferInstanceAs
      (QuasiCompact ((I i.1 i.2).subschemeι ≫ (P i.1).cone.base ≫ M.hom))
    let : IsSeparated (component i).hom := inferInstanceAs
      (IsSeparated ((I i.1 i.2).subschemeι ≫ (P i.1).cone.base ≫ M.hom))
    exact exists_integralComponentResolution (component i)
  let R (i : Index) := Classical.choice (hresolve i)
  let toBase (i : Index) := (R i).map ≫ incl i
  let slot (i : Index) (j : Fin i.1.length) :=
    (R i).map.left ≫ (I i.1 i.2).subschemeι ≫ (P i.1).cone.π j
  have hslot (i : Index) (j : Fin i.1.length) : slot i j ≫ (X i.1 j).hom = (toBase i).left := by
    change ((R i).map.left ≫ (I i.1 i.2).subschemeι ≫ (P i.1).cone.π j) ≫ (X i.1 j).hom =
      (R i).map.left ≫ (I i.1 i.2).subschemeι ≫ (P i.1).cone.base
    simp only [Category.assoc, (P i.1).cone.condition j]
  have hproper (i : Index) : IsProper (toBase i).left := by
    let := (R i).proper
    let := (P i.1).proper
    exact inferInstanceAs (IsProper
      ((R i).map.left ≫ (I i.1 i.2).subschemeι ≫ (P i.1).cone.base))
  let space (i : Index) := HolomorphicPullback.Pairs (Point.map (toBase i)) q
  have hcharts (i : Index) :
      ∃ c : ChartedSpace (Fin (R i).dim → ℂ) (space i), letI := c
        IsManifold 𝓘(ℂ, Fin (R i).dim → ℂ) ω (space i) ∧
        IsLocalHomeomorph (HolomorphicPullback.sourceProjection (f := Point.map (toBase i)) (q := q)) ∧
        ContMDiff 𝓘(ℂ, Fin (R i).dim → ℂ) 𝓘(ℂ, E) ω
          (HolomorphicPullback.periodProjection (f := Point.map (toBase i)) (q := q)) := by
    let := (R i).smooth
    let := (R i).locallyOfFiniteType
    let := (R i).quasiCompact
    let := (R i).separated
    let := hproper i
    let := f4_t2Space (R i).source
    let := f4_secondCountable (R i).source
    exact HolomorphicPullback.exists_pullbackManifold (f4_analytification M)
      (f4_manifold_isProperHom_aux (R i).dim (toBase i)).2 hq
  choose charts hmanifold hcontinuous hholomorphic using hcharts
  refine ⟨{
    index := Index
    countable := inferInstance
    dim := fun i ↦ (R i).dim
    space := space
    topology := fun _ ↦ inferInstance
    t2 := fun i ↦ ?_
    charts := charts
    manifold := hmanifold
    projection := fun _ ↦ HolomorphicPullback.periodProjection
    proper := ?_
    holomorphic := hholomorphic
    length := fun i ↦ i.1.length
    poly := fun i ↦ i.1.get
    source := fun i ↦ (R i).source
    smooth := fun i ↦ by
      let := (R i).smooth
      exact SmoothOfRelativeDimension.smooth (R i).dim (R i).source.hom
    quasiCompact := fun i ↦ (R i).quasiCompact
    separated := fun i ↦ (R i).separated
    toBase := toBase
    point := fun _ ↦ HolomorphicPullback.sourceProjection
    continuous_point := fun i ↦ (hcontinuous i).continuous
    pointOver := fun _ p ↦ p.property
    slot := slot
    slotOver := hslot
    resolvesComponent := ?_
    analyticPullback := ?_
    covers := ?_ }⟩
  · letI := (R i).locallyOfFiniteType
    let := (R i).separated
    let := f4_t2Space (R i).source
    infer_instance
  · intro i
    let := (R i).locallyOfFiniteType
    let := (R i).quasiCompact
    let := (R i).separated
    let := hproper i
    let := f4_t2Space M
    exact HolomorphicPullback.periodProjection_isProperMap (f4_isProperMap_of_isProper (toBase i))
      hq.forward.1
  · intro i
    exact ⟨productBase i.1, fun j ↦ Over.homMk ((P i.1).cone.π j) ((P i.1).cone.condition j),
      ⟨overFanLimit (X i.1) (P i.1).isLimit⟩, I i.1 i.2, (R i).targetIntegral, (R i).integral,
      (R i).map.left, (hI i.1 i.2).2, (R i).proper, (R i).birational, rfl, fun _ ↦ rfl⟩
  · intro i
    exact ⟨(Homeomorph.prodComm _ _).subtype (fun _ ↦ eq_comm), fun _ ↦ rfl⟩
  · intro m a
    obtain ⟨l, letters, rfl⟩ := exists_listWord H a
    obtain ⟨e, -, he⟩ := FiniteFibreProduct.exists_complexPointsOverEquiv (P l) (q m).left
    let z := e.symm (fun j ↦ ⟨(letters j).left, Over.w (letters j)⟩)
    obtain ⟨j, w, hw⟩ := hcover l z.val
    let i : Index := ⟨l, j⟩
    have hwBase : w ≫ (I l j).subschemeι ≫ (P l).cone.base = (q m).left := by
      rw [← Category.assoc, hw, z.property]
    let w' : ComplexPoint (component i) := Over.homMk w (by
      change w ≫ (I l j).subschemeι ≫ (P l).cone.base ≫ M.hom = 𝟙 CSpec
      calc
        _ = (w ≫ (I l j).subschemeι ≫ (P l).cone.base) ≫ M.hom := by
          simp only [Category.assoc]
        _ = 𝟙 CSpec := by
          rw [hwBase]
          exact Over.w (q m))
    obtain ⟨u, hu⟩ := (R i).lifts w'
    have huLeft : u.left ≫ (R i).map.left = w :=
      congrArg (fun v : ComplexPoint (component i) ↦ v.left) hu
    have huBase : Point.map (toBase i) u = q m := by
      apply Over.OverMorphism.ext
      change u.left ≫ (R i).map.left ≫ (I l j).subschemeι ≫ (P l).cone.base = (q m).left
      rw [← Category.assoc u.left, huLeft, hwBase]
    let p : space i := ⟨(u, m), huBase⟩
    refine ⟨i, p, rfl, ?_⟩
    apply congrArg (fun pts ↦ (⟨l.length, l.get, pts⟩ : HilbertWord H m))
    funext k
    apply Over.OverMorphism.ext
    change u.left ≫ (R i).map.left ≫ (I l j).subschemeι ≫ (P l).cone.π k = (letters k).left
    rw [← Category.assoc u.left, huLeft, ← Category.assoc w, hw]
    exact he _ k

#print axioms exists_resolvedHilbertWords_of_localInverses

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34ResolvedHilbertWords
