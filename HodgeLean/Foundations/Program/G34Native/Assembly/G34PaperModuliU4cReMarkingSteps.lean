module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acTarget
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cCanonical
import Mathlib.Topology.Baire.Lemmas
import HodgeLean.Foundations.Analytic.AnalytificationChowProjective

/-! # A2-W U4c-2 from transported Hodge planes and lattice realization

The countably many rational pullback maps cover the period domain. Plane coincidence and pointwise realization identify each locus.
Baire and the
identity principle supply a single map at every point. The base identification
used to index the maps is cancelled before reading the marked comparison.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open HodgeLean.Foundations.Analytic
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

open G34HModFamilyIso G34PaperModuliU4cLocus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
private theorem countable_endomorphisms (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] : Countable (V →ₗ[ℚ] V) := by
  let basis := Module.finBasis ℚ V
  have : Countable (Matrix (Fin (Module.finrank ℚ V)) (Fin (Module.finrank ℚ V)) ℚ) :=
    inferInstanceAs (Countable (Fin (Module.finrank ℚ V) → Fin (Module.finrank ℚ V) → ℚ))
  exact (LinearMap.toMatrix basis basis).injective.countable

namespace G34PaperModuliA2W

set_option maxHeartbeats 400000 in
/-- Select a compatible pointed origin identification from the globally realized marking. Source:
Mathlib `nonempty_interior_of_iUnion_of_closed` and `IsClosedAnalytic.eq_univ_of_nonempty_interior`. -/
theorem reMarking_compatibleOrigin_of_hodgePlanes
    (han : transportedHodgePlaneCoincidence_isClosedAnalytic_target)
    (hrealize : transportedLatticeHodgeIso_iff_target) :
    ∀ (M : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
      (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M),
      an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification M) q →
      ∀ (X : B → Over (Spec (CommRingCat.of ℂ))) (α : ∀ m, (b1_complexFiber relativeA (q m)).total ≅ X m),
      (∀ m, Nonempty (X m ≅ ((F).univ m).X)) →
      ∀ φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
          ComplexPoint (b1_complexFiber relativeA (q m)).total,
        φ origin = Homeomorph.refl _ →
        (∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
            {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
              Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
          ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y))) →
        ∃ (objIso0 : X origin ≅ ((F).univ origin).X)
          (hP : ∀ m : B, IsProjective (b1_complexFiber relativeA (q m)).total.hom),
          Point.map (α origin ≪≫ objIso0).hom 1 = 1 ∧
          ∀ m : B, fixedHodgePlane m =
            relativeHodgePlane M relativeA q (α origin ≪≫ objIso0) φ m (hP m) := by
  classical
  intro M _ _ _ relativeA q hq X α hIso φ hφ hΦ
  let baseIso := α origin ≪≫ (hIso origin).some
  let S := reMarkingLocus M relativeA q baseIso φ
  have hP (m : B) : IsProjective (b1_complexFiber relativeA (q m)).total.hom := by
    let β := α m ≪≫ (hIso m).some
    let e := (Over.forget (Spec (CommRingCat.of ℂ))).mapIso β
    have := e.isIso_hom
    have hpr := Analytic.AnalytificationChow_isProjective_comp_of_isClosedImmersion
      e.hom ((F).univ m).X.hom
    change IsProjective (β.hom.left ≫ ((F).univ m).X.hom) at hpr
    rwa [Over.w β.hom] at hpr
  have hS (a : (HQ ((F).univ origin).X 1) →ₗ[ℚ] (HQ ((F).univ origin).X 1)) : IsClosedAnalytic (Fin (4 ^ 2) → ℂ) (S a) := by
    by_cases ha : Function.Bijective a ∧ (∀ v, IsIntegralMarkingClass v ↔ IsIntegralMarkingClass (a v))
    · have hEq : S a = {m | (fixedHodgePlane m).map (a.baseChange ℂ) =
          relativeHodgePlane M relativeA q baseIso φ m (hP m)} := by
        apply Set.ext
        intro m
        have hm := hrealize M relativeA q baseIso φ hφ hΦ m (hP m) a
        exact hm.trans ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha.1, ha.2, h⟩⟩
      rw [hEq]
      exact han M relativeA q hq baseIso φ hφ hΦ hP a ha.1
    · have hEq : S a = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨hbij, hint, _⟩ := (hrealize M relativeA q baseIso φ hφ hΦ m (hP m) a).mp hm
        exact ha ⟨hbij, hint⟩
      rw [hEq]
      exact isClosedAnalytic_empty
  have hcover : ⋃ a, S a = univ := by
    refine eq_univ_of_forall fun m ↦ ?_
    let β := α m ≪≫ (hIso m).some
    exact mem_iUnion.2 ⟨_, β, rfl⟩
  have := (finiteBetti_abelian ((F).univ origin).X).finite 1
  have := countable_endomorphisms (HQ ((F).univ origin).X 1)
  have := wtr_baireSpace 4 (M := B)
  have := wtr_domain_connectedSpace 4
  obtain ⟨a, m, hm⟩ := nonempty_interior_of_iUnion_of_closed (fun a ↦ (hS a).isClosed) hcover
  have huniv := (hS a).eq_univ_of_nonempty_interior ⟨m, hm⟩
  have hn (m : B) : m ∈ S a := huniv.symm ▸ mem_univ m
  let realized (m : B) := G34PaperModuliU4cLocusRealization.pointedIso_of_transportedHodgePlane
    M relativeA q baseIso φ m (hP m) a ((hrealize M relativeA q baseIso φ hφ hΦ m (hP m) a).mp (hn m))
  let β (m : B) := (realized m).val
  have hβ (m : B) := (realized m).property
  let objIso0 := (α origin).symm ≪≫ β origin
  have hbase : α origin ≪≫ objIso0 = β origin := Iso.self_symm_id_assoc _ _
  have hlc := G34PaperModuliU4cCanonical.markedComparison_of_constant_marking M relativeA q baseIso φ β a
    (fun m ↦ (hβ m).2)
  refine ⟨objIso0, hP, ?_, fun m ↦ ?_⟩
  · rw [hbase]
    exact (hβ origin).1
  have hmark := G34PaperModuliU4cCanonical.transportedMarking_eq_id_of_locallyConstant M relativeA q
    (β origin) φ β rfl hφ hlc m
  have hplane := ((hrealize M relativeA q (β origin) φ hφ hΦ m (hP m) LinearMap.id).mp ⟨β m, hmark⟩).2.2
  simpa only [LinearMap.baseChange_id, Submodule.map_id, hbase] using hplane

/-- U4c-2 from the compatible origin data via the pointed lattice algebraization.
Source: G34 v1.5, §6 lem:locus l.354–360 (checked against source); Serre, GAGA (1956), Proposition 13. -/
theorem reMarking_atTransport_of_hodgePlanes : reMarking_atTransport_target := by
  intro M _ _ _ relativeA q _ X α _ objIso0 h₀ φ hφ _ hP hplane
  exact ⟨G34PaperModuliU4cCanonical.reMarkingIso M relativeA q φ X α objIso0 hP hplane,
    G34PaperModuliU4cCanonical.reMarkingIso_spec M relativeA q φ X α objIso0 hP hplane hφ h₀⟩

#print axioms reMarking_compatibleOrigin_of_hodgePlanes
#print axioms reMarking_atTransport_of_hodgePlanes

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native
