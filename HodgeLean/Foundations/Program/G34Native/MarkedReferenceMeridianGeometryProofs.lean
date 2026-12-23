module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometryDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputs
public import HodgeLean.Foundations.Program.RelativeTorusVHS

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferencePrymMotion (factorMark transport)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)
local notation "factor(" D ")" => (GeometricPrymFamily.factor Geo (index D))
local notation "char(" D ")" => (CurveFactorData.h1 (C(index D)) (factor(D)))
local notation "vhs(" D ", " j ")" =>
  (boundary_monodromy (MarkedDiagonalIntegralDataOf.variation D)
    (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j)
local notation "loop(" D ", " j ")" =>
  (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j)))
local notation "compare(" D ")" =>
  (MarkedDiagonalIntegralDataOf.compare D (boundaryAnchor D) (MarkedDiagonalIntegralDataOf.reference_pos D))
local notation "V(" D ")" => (d1_LocalSystem.fiber
  (d1_PolarizedVHS.L (MarkedDiagonalIntegralDataOf.variation D)) (boundaryAnchor D))

open MarkedFullBaseMeridianMotion (referenceSweep)

local notation "ReferenceCover" => (centreCover referenceParameter)

/-- Restrict the lifted sweep at time one to the punctured reference fibre.
Source: `liftedSweep_projects` and `TopologicalCoverFamily.sphere_fibre`. -/
private theorem liftedSweep_puncturedEndpoint (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :
    ∃ A : C((ReferenceCover).puncturedSurface, (ReferenceCover).puncturedSurface),
      (∀ z, (F.fibre referenceParameter (A z).val).val = (liftedSweep F hF j (1, z)).val) ∧
      ∀ z, ((ReferenceCover).puncturedMap (A z)).val =
        (referenceSweep j).val.2 ((ReferenceCover).puncturedMap z).val := by
  have endpoint (z : (ReferenceCover).puncturedSurface) :=
    (liftedSweep_projects F hF j 1 z).trans
      ((referenceSweep j).property.2 ((ReferenceCover).puncturedMap z))
  have parameter (z : (ReferenceCover).puncturedSurface) :
      F.projection (liftedSweep F hF j (1, z)).val = referenceParameter :=
    congrArg Prod.fst (endpoint z)
  let intoFibre : C((ReferenceCover).puncturedSurface, {x // F.projection x = referenceParameter}) :=
    ⟨fun z ↦ ⟨(liftedSweep F hF j (1, z)).val, parameter z⟩,
      (continuous_subtype_val.comp ((liftedSweep F hF j).continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk parameter⟩
  let point : C((ReferenceCover).puncturedSurface, (ReferenceCover).C) :=
    ⟨fun z ↦ (F.fibre referenceParameter).symm (intoFibre z),
      (F.fibre referenceParameter).symm.continuous.comp intoFibre.continuous⟩
  have fibre (z : (ReferenceCover).puncturedSurface) :
      (F.fibre referenceParameter (point z)).val = (liftedSweep F hF j (1, z)).val :=
    congrArg Subtype.val ((F.fibre referenceParameter).apply_symm_apply (intoFibre z))
  have projects (z : (ReferenceCover).puncturedSurface) :
      (ReferenceCover).map (point z) =
        (referenceSweep j).val.2 ((ReferenceCover).puncturedMap z).val := by
    rw [← F.sphere_fibre, fibre]
    exact congrArg Prod.snd (endpoint z)
  have mem (z : (ReferenceCover).puncturedSurface) :
      (ReferenceCover).map (point z) ∈ (ReferenceCover).puncturedBase := by
    have hz := (liftedSweep F hF j (1, z)).property
    rw [parameter z] at hz
    rw [← F.sphere_fibre, fibre]
    exact hz
  exact ⟨⟨fun z ↦ ⟨point z, mem z⟩, point.continuous.subtype_mk mem⟩, fibre, projects⟩

/-- Uniqueness of path lifting makes the punctured sweep endpoint deck equivariant.
Source: `liftedSweep_zero`, `liftedSweep_projects` and `IsCoveringMap.eq_of_comp_eq`. -/
private theorem liftedSweep_puncturedEndpoint_deck (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17)
    (A : C((ReferenceCover).puncturedSurface, (ReferenceCover).puncturedSurface))
    (hA : ∀ z, (F.fibre referenceParameter (A z).val).val = (liftedSweep F hF j (1, z)).val)
    (g : PrintedReflectionGroup) (z : (ReferenceCover).puncturedSurface) :
    A (g • z) = g • A z := by
  let T := {x : F.Total // F.sphere x ∈ (centreCover (F.projection x)).puncturedBase}
  have deck_coordinates (x : F.Total) :
      F.projection (F.deck g x) = F.projection x ∧ F.sphere (F.deck g x) = F.sphere x := by
    let c := F.projection x
    obtain ⟨y, hy⟩ := (F.fibre c).surjective (⟨x, rfl⟩ : {w // F.projection w = c})
    have hy' : (F.fibre c y).val = x := congrArg Subtype.val hy
    rw [← hy', F.deck_fibre]
    exact ⟨(F.fibre c (g • y)).property.trans (F.fibre c y).property.symm,
      (F.sphere_fibre c (g • y)).trans
        (((centreCover c).galois.1 g y).trans (F.sphere_fibre c y).symm)⟩
  have deck_mem (x : T) :
      F.sphere (F.deck g x.val) ∈ (centreCover (F.projection (F.deck g x.val))).puncturedBase := by
    rw [(deck_coordinates x.val).1, (deck_coordinates x.val).2]
    exact x.property
  let deck : C(T, T) :=
    ⟨fun x ↦ ⟨F.deck g x.val, deck_mem x⟩,
      ((F.deck g).continuous.comp continuous_subtype_val).subtype_mk deck_mem⟩
  have deck_projects (x : T) : puncturedConfigurationMap F (deck x) =
      puncturedConfigurationMap F x :=
    Subtype.ext (Prod.ext (deck_coordinates x.val).1 (deck_coordinates x.val).2)
  have base_fixed : (ReferenceCover).puncturedMap (g • z) = (ReferenceCover).puncturedMap z :=
    Subtype.ext ((ReferenceCover).galois.1 g z.val)
  have lifts_eq := hF.eq_of_comp_eq
    ((liftedSweep F hF j).continuous.comp (continuous_id.prodMk continuous_const))
    (deck.continuous.comp
      ((liftedSweep F hF j).continuous.comp (continuous_id.prodMk continuous_const)))
    (g₁ := fun t : unitInterval ↦ liftedSweep F hF j (t, g • z))
    (g₂ := fun t : unitInterval ↦ deck (liftedSweep F hF j (t, z)))
    (by
      funext t
      change puncturedConfigurationMap F (liftedSweep F hF j (t, g • z)) =
        puncturedConfigurationMap F (deck (liftedSweep F hF j (t, z)))
      apply Subtype.ext
      rw [deck_projects, liftedSweep_projects, liftedSweep_projects, base_fixed])
    0 (by
      rw [liftedSweep_zero, liftedSweep_zero]
      exact Subtype.ext (F.deck_fibre g referenceParameter z.val).symm)
  apply Subtype.ext
  apply (F.fibre referenceParameter).injective
  apply Subtype.ext
  change (F.fibre referenceParameter (A (g • z)).val).val =
    (F.fibre referenceParameter (g • (A z).val)).val
  rw [hA, ← F.deck_fibre, hA]
  exact congrArg Subtype.val (congrFun lifts_eq 1)

set_option maxHeartbeats 400000 in
theorem compact_lift_of_sweep_aux
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :
    Nonempty (CompactLift F hF j) := by
  obtain ⟨A, hA, hbase⟩ := liftedSweep_puncturedEndpoint F hF j
  let D := centreCover referenceParameter
  let m := (referenceSweep j).val.2
  have hdeck := liftedSweep_puncturedEndpoint_deck F hF j A hA
  have hq := D.puncturedMap_isQuotientCoveringMap
  have forwards (x : OnePoint ℂ) (hx : x ∈ D.puncturedBase) : m x ∈ D.puncturedBase := by
    obtain ⟨z, hz⟩ := hq.surjective ⟨x, hx⟩
    have hzx : (D.puncturedMap z).val = x := congrArg Subtype.val hz
    rw [← hzx, ← hbase z]
    exact (D.puncturedMap (A z)).property
  let B := Set.range D.branch
  letI : Finite B := (Set.finite_range D.branch).to_subtype
  have backwards (x : B) : m.symm x.val ∈ B := by
    by_contra h
    have hm := forwards (m.symm x.val) h
    rw [m.apply_symm_apply] at hm
    exact hm x.property
  let back : B → B := fun x ↦ ⟨m.symm x.val, backwards x⟩
  have back_surj : Function.Surjective back := Finite.surjective_of_injective (by
    intro x y h
    exact Subtype.ext (m.symm.injective (congrArg Subtype.val h)))
  have preserves (x : OnePoint ℂ) : x ∈ D.puncturedBase ↔ m x ∈ D.puncturedBase := by
    refine ⟨forwards x, ?_⟩
    intro hx hxB
    obtain ⟨y, hy⟩ := back_surj ⟨x, hxB⟩
    have hyx : m.symm y.val = x := congrArg Subtype.val hy
    rw [← hyx, m.apply_symm_apply] at hx
    exact hx y.property
  let M : D.puncturedBase ≃ₜ D.puncturedBase := m.subtype preserves
  have commutes (z : D.puncturedSurface) : D.puncturedMap (A z) = M (D.puncturedMap z) :=
    Subtype.ext (hbase z)
  have inj : Function.Injective A := by
    intro x y hxy
    have hproj : D.puncturedMap x = D.puncturedMap y :=
      M.injective ((commutes x).symm.trans ((congrArg D.puncturedMap hxy).trans (commutes y)))
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp hproj
    change g • y = x at hg
    have he : g • A y = (1 : PrintedReflectionGroup) • A y := by
      rw [← hdeck g y, hg, hxy, one_smul]
    have hg1 := hq.isCancelSMul.right_cancel' g 1 (A y) he
    exact hg.symm.trans (hg1 ▸ one_smul PrintedReflectionGroup y)
  have surj : Function.Surjective A := by
    intro y
    obtain ⟨z, hz⟩ := hq.surjective (M.symm (D.puncturedMap y))
    have hproj : D.puncturedMap y = D.puncturedMap (A z) :=
      ((commutes z).trans ((congrArg M hz).trans (M.apply_symm_apply _))).symm
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp hproj
    exact ⟨g • z, (hdeck g z).trans hg⟩
  have pLocal := hq.isCoveringMap.isLocalHomeomorph
  have compLocal : IsLocalHomeomorph (D.puncturedMap ∘ A) := by
    rw [show D.puncturedMap ∘ A = M ∘ D.puncturedMap from funext commutes]
    exact M.isLocalHomeomorph.comp pLocal
  have aLocal := compLocal.of_comp pLocal A.continuous
  let e := (Equiv.ofBijective A ⟨inj, surj⟩).toHomeomorphOfContinuousOpen
    A.continuous aLocal.isOpenMap
  obtain ⟨E, hE, hEbase, hEdeck⟩ := compact_cover_extend_over_motion D D m e hbase hdeck
  exact ⟨⟨E, fun z ↦ (congrArg (fun w ↦ (F.fibre referenceParameter w).val)
    (hE z)).trans (hA z), hEbase, hEdeck⟩⟩

set_option maxHeartbeats 400000 in
theorem meridian_character_flat_of_periods_aux
    (D : Data) (j : Fin 17)
    (E : C(index D).C ≃ₜ C(index D).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (m : H.fiber (boundaryAnchor D) ≃+ (factor(D)).lattice (C(index D)))
    (e : V(D) ≃ₗ[ℚ] b2b_dual (H.fiber (boundaryAnchor D)))
    (hdual : ∀ x, e (vhs(D, j) x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath (loop(D, j))) (e x))
    (heval : ∀ x l, char(D) (compare(D) x) (m l) = e x l)
    (hperiod : ∀ l, factorMark (a := index D) (b := index D) E hE (m l) =
      m ((H.transport (FundamentalGroup.toPath (loop(D, j)))).symm l)) :
    ∀ x, compare(D) (vhs(D, j) x) =
      transport (a := index D) (b := index D) E hE (compare(D) x) := by
  intro x
  apply (char(D)).injective
  apply AddMonoidHom.ext
  intro period
  have hmarked (l : H.fiber (boundaryAnchor D)) :
      char(D) (compare(D) (vhs(D, j) x)) (m l) =
        char(D) (transport (a := index D) (b := index D) E hE (compare(D) x)) (m l) := by
    let γ : Path.Homotopic.Quotient (boundaryAnchor D) (boundaryAnchor D) :=
      FundamentalGroup.toPath (loop(D, j))
    have hcontragredient :
        e (vhs(D, j) x) = (e x) ∘ₗ (H.transport γ).symm.toIntLinearEquiv.toLinearMap :=
      (hdual x).trans (b2b_dualTransport_apply H γ (e x))
    calc
      _ = e (vhs(D, j) x) l := heval _ l
      _ = e x ((H.transport γ).symm l) :=
        congrArg (fun f : b2b_dual (H.fiber (boundaryAnchor D)) ↦ f l) hcontragredient
      _ = char(D) (compare(D) x) (m ((H.transport γ).symm l)) := (heval _ _).symm
      _ = char(D) (compare(D) x) (factorMark (a := index D) (b := index D) E hE (m l)) :=
        congrArg (fun p ↦ char(D) (compare(D) x) p) (hperiod l).symm
      _ = _ := (MarkedReferencePrymMotion.transport_apply (a := index D) (b := index D)
        E hE (compare(D) x) (m l)).symm
  simpa only [m.apply_symm_apply] using hmarked (m.symm period)

#print axioms compact_lift_of_sweep_aux
#print axioms meridian_character_flat_of_periods_aux

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
