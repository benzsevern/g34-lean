module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcPrimeFibre
public import HodgeLean.Foundations.Program.G34Native.Assembly.SameFamilySpreadContracts
import HodgeLean.Foundations.Program.G34Native.Assembly.SameFamilyCycleClass
import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbeddingProofs
import HodgeLean.Foundations.ChowCorrespondenceGraph

/-! # Incidence data on the paper family's resolved Hilbert words

The cycle labels and the Hilbert slots use the resolution datum of rows 47 and 48.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian HodgeLean.Adapters HodgeLean.Papers
open HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
namespace G34PaperHmwcIncidence

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "Polys" => {P : Polynomial ℚ // Polynomial.natDegree P = 4}

variable {M : Over CSpec} {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
  {fibreIso : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
  {H : HilbertModel M A q fibreIso}

/-- Read the marked Hilbert realization from the resolved words used by W4, with their
original projection, label and slots.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
def ofResolvedWords (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin) :
    Spread.ActualIncidenceData := by
  letI := wtr_domain_simplyConnectedSpace 4
  exact
    { localSystem := topBettiL
      marking := topBettiMark
      originPath := fun m ↦ Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath m origin)
      moduli := M
      relativeA := A
      q := q
      fibreIso := fibreIso
      hilbertSpace := fun P hP ↦ (H.representative P hP).space
      universalIdeal := fun P hP ↦ (H.representative P hP).universal
      index := R.index
      countableIndex := R.countable
      resolution := R.space
      projection := R.projection
      label := cls
      length := R.length
      polynomial := R.poly
      resolvedSource := R.source
      resolvedProjection := R.toBase
      resolvedPoint := R.point
      slot := R.slot
      pointOverOrbit := R.pointOver
      slotOverBase := R.slotOver }

/-- The incidence label equation is the row equation in the fixed transport frame.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
theorem label_eq_of_rows (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin)
    (hrows : SuppliesRows R cls) (i : R.index) (p : R.space i) :
    (ofResolvedWords R cls).label i p = (ofResolvedWords R cls).wordClass i p :=
  hrows.2 transportFrame transportFrame_eq i p

set_option maxHeartbeats 400000 in
/-- A covered Hilbert word has the same transported class as the corresponding resolved word.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
theorem resolves_of_covers (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin) :
    (ofResolvedWords R cls).ResolvesHilbertWords := by
  intro m length polys points
  let D := ofResolvedWords R cls
  let a : HilbertWord H m := ⟨length, polys, points⟩
  obtain ⟨i, p, hp, ha⟩ := R.covers m a
  refine ⟨i, p, hp, ?_⟩
  subst m
  change D.wordClass i p =
    (fun w : HilbertWord H (R.projection i p) ↦
      D.frame (R.projection i p) (D.hilbertWordClass (R.projection i p) w.poly w.point)) a
  exact congrArg (fun w : HilbertWord H (R.projection i p) ↦
    D.frame (R.projection i p) (D.hilbertWordClass (R.projection i p) w.poly w.point)) ha

set_option maxHeartbeats 400000 in
private theorem primeHilbertPoint (testFamilies : IntegralFibreHilbertFamilies)
    (m : B) (x : ((F).univ m).X.left) (hx : Order.coheight x = f1_weilDegree ((F).univ m)) :
    ∃ (P : Polys) (a : Spread.HilbertPoint (H.representative P.val P.property).space (q m)),
      Spread.sameFamilyRestrictedIdeal fibreIso (fun P hP ↦ (H.representative P hP).space)
        (fun P hP ↦ (H.representative P hP).universal) (p := P) a =
          ccm3_primeIdeal ((F).univ m).X.left x := by
  let f := A.total.hom
  let t := (q m).left
  let J := G34PaperHmwcPrimeFibre.primeIdeal (fibreIso := fibreIso) m x
  let twist := G34PaperHmwcPrimeFibre.polarizationTwists H
  let inv : ((F).univ m).X.left ⟶ pullback f t := (fibreIso m).inv.left
  haveI : IsIntegral J.subscheme := a2g_primeIdeal_isIntegral (inv x)
  obtain ⟨P, _, hP, hJ⟩ := testFamilies f t J twist
    (G34PaperHmwcPrimeFibre.primeIdeal_twistsAmple H m x) 4
    (G34PaperHmwcPrimeFibre.primeIdeal_dimension H m x hx)
  let rep := H.representative P hP
  obtain ⟨a, ha⟩ := ((rep.represents (Over.mk t)).2 J).mp hJ
  have haOver : a.left ≫ rep.space.hom = t := Over.w a
  refine ⟨⟨P, hP⟩, a, ?_⟩
  let g := pullback.map f t f rep.space.hom (𝟙 _) a.left (𝟙 _)
    (by rw [Category.id_comp, Category.comp_id]) ((Category.comp_id t).trans haOver.symm)
  let g' := pullback.lift (pullback.fst f t) (pullback.snd f t ≫ a.left) (by
    rw [Category.assoc, haOver]
    exact pullback.condition)
  have heq : g = g' := by
    apply pullback.hom_ext
    · simp only [g, g', pullback.map, pullback.lift_fst, Category.comp_id]
    · simp only [g, g', pullback.map, pullback.lift_snd]
  change rep.universal.comap (inv ≫ g') = _
  change rep.universal.comap g = J at ha
  let I := ccm3_primeIdeal ((F).univ m).X.left x
  have hmap : I.map inv = J := a2g_map_primeIdeal inv x
  haveI : IsClosedImmersion inv :=
    inferInstanceAs (IsClosedImmersion (fibreIso m).inv.left)
  calc
    _ = rep.universal.comap (inv ≫ g) :=
      congrArg (fun lift ↦ rep.universal.comap (inv ≫ lift)) heq.symm
    _ = (rep.universal.comap g).comap inv := Scheme.IdealSheafData.comap_comp rep.universal inv g
    _ = J.comap inv := congrArg (·.comap inv) ha
    _ = (I.map inv).comap inv := congrArg (·.comap inv) hmap.symm
    _ = I := HilbertClosedEmbeddingProofs.comap_map_of_isClosedImmersion inv I

set_option maxHeartbeats 400000 in
/-- Reduced prime test subschemes yield Hilbert letters through the universal ideal.
Nonnegative generic lengths give the repetitions needed for any restricted fibre class.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
theorem represents_of_integralFibreHilbertFamilies (testFamilies : IntegralFibreHilbertFamilies)
    (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin) :
    (ofResolvedWords R cls).RepresentsFibreIdeals := by
  intro m J
  let D := ofResolvedWords R cls
  let C : AddSubmonoid (HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m))) :=
    { carrier := {v | ∃ (ℓ : ℕ) (P : Fin ℓ → Polys)
        (h : ∀ j, Spread.HilbertPoint (D.hilbertSpace (P j).val (P j).property) (D.q m)),
        v = D.hilbertWordClass m P h}
      zero_mem' := ⟨0, Fin.elim0, fun j ↦ j.elim0, (Finset.sum_of_isEmpty _).symm⟩
      add_mem' := by
        rintro _ _ ⟨ℓ₁, P₁, h₁, rfl⟩ ⟨ℓ₂, P₂, h₂, rfl⟩
        obtain ⟨h, hh⟩ := SameFamilySpreadContractsProofs.hilbertWordClass_append D m P₁ P₂ h₁ h₂
        exact ⟨ℓ₁ + ℓ₂, Fin.append P₁ P₂, h, hh⟩ }
  have hprime (x : ((F).univ m).X.left) (hx : Order.coheight x = f1_weilDegree ((F).univ m)) :
      cycleComponentSheafClass ((F).univ m).X x hx ∈ C := by
    obtain ⟨P, a, ha⟩ := primeHilbertPoint (H := H) testFamilies m x hx
    refine ⟨1, fun _ ↦ P, fun _ ↦ a, ?_⟩
    unfold Spread.ActualIncidenceData.hilbertWordClass
    rw [Fin.sum_univ_one, ← Spread.restrictedHilbertClass_prime m x hx]
    exact congrArg (Top.restrictedHilbertClass ((F).univ m).X (f1_weilDegree ((F).univ m))) ha.symm
  letI : CompactSpace ((F).univ m).X.left :=
    QuasiCompact.compactSpace_of_compactSpace ((F).univ m).X.hom
  have hclosure : f1_effectiveClasses ((F).univ m) (f1_weilDegree ((F).univ m)) ≤ C := by
    apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hprime x hx
  exact hclosure (Spread.restrictedCycleClassEffective ((F).univ m) J)

#print axioms ofResolvedWords
#print axioms label_eq_of_rows
#print axioms resolves_of_covers
#print axioms represents_of_integralFibreHilbertFamilies

end G34PaperHmwcIncidence
end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
