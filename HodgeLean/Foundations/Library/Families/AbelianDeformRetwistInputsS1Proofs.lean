module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.Frames
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import all HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
import HodgeLean.Ported.Hironaka.Scheme.Smooth.SmoothAmbientLift
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleExactness
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_iso_glueOfCocycle_app_eq_glueFrame

/-! # Steps of the S1 retwist input

Private steps of `exists_liftAtlas_transitions_lineCocycle_of_squareZero_aux`
(`AbelianDeformRetwistInputsProofs`, which reaches them through `import all`):

* S1a: a finite standard-smooth affine cover on which an invertible sheaf has frames,
  and the lift atlas with transitions over it;
* S1b: frames on a cover give a unit cocycle whose glued module is the sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs

open AbelianDeformGluing (LiftAtlas ChartLift)

universe u

/-- S1a, cover step: a finite ordered affine cover by standard-smooth charts of `f`
on each of which the invertible sheaf `L` has a frame (the trivialising variant of
`AbelianDeformAtlas.exists_standardSmooth_cover`). -/
private theorem s1_exists_standardSmooth_frame_cover
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [QuasiCompact f] (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ K : X.OrderedAffineCover, ∀ i,
      (f.appLE ⊤ (K.U i) le_top).hom.IsStandardSmooth ∧
        ∃ s : Γ(L, K.U i), Scheme.Modules.IsFrameOn s (K.U i) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨U₀, s₀, hs₀, hU₀⟩ := hL.exists_frame_cover
  have H (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      (f.appLE ⊤ V le_top).hom.IsStandardSmooth ∧
        ∃ s : Γ(L, V), Scheme.Modules.IsFrameOn s V := by
    have hx : x ∈ ⨆ y, U₀ y := by rw [hU₀]; trivial
    obtain ⟨y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := U₀ y) hy
    have e : V ≤ f ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
    obtain ⟨t, ht, hstd⟩ :=
      exists_basicOpen_isStandardSmooth_appLE f (isAffineOpen_top _) hV e hxV
    have hle : X.basicOpen t ≤ U₀ y := (X.basicOpen_le t).trans (show V ≤ U₀ y from hVU)
    exact ⟨X.basicOpen t, hV.basicOpen t, ht, hstd,
      L.presheaf.map (homOfLE hle).op (s₀ y), ((hs₀ y).mono hle).map (homOfLE hle)⟩
  choose V hV hx hstd s hs using H
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).2) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let order := Fintype.equivFin (↥S)
  refine ⟨{
    ι := ↥S
    instLinearOrder := LinearOrder.lift' order order.injective
    U := fun i => V i
    isAffineOpen := fun i => hV i
    iSup_eq_top := top_unique ?_
  }, fun i => ⟨hstd i, s i, hs i⟩⟩
  intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ x))
  obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, his⟩, hix⟩

/-- S1a: a lift atlas with overlap transitions over a finite affine cover on whose
members the invertible sheaf `L` has frames. -/
private theorem s1_exists_liftAtlas_transitions_frames
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ (K : X.OrderedAffineCover) (A : LiftAtlas π f K), Nonempty A.Transitions ∧
      ∀ i, ∃ s : Γ(L, K.U i), Scheme.Modules.IsFrameOn s (K.U i) := by
  classical
  obtain ⟨K, hK⟩ := s1_exists_standardSmooth_frame_cover f L hL
  let chart : ∀ i, ChartLift f π (K.U i) := fun i =>
    (AbelianDeformAtlas.exists_chartLift π hπ hI f (K.isAffineOpen i) (hK i).1).some
  let A : LiftAtlas π f K := {
    chart := chart
    idealSections := fun i W h hW =>
      (AbelianDeformAtlas.nonempty_idealSections_of_affine_liftOpen (chart i) h hπ hI
        (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (chart i) h hπ hI hW)).some
  }
  exact ⟨K, A, AbelianDeformAtlas.nonempty_transitions_of_squareZero hπ hI A, fun i => (hK i).2⟩

/-- S1b: frames on the members of a cover give a unit cocycle whose glued module is
the framed sheaf. -/
private theorem s1_exists_unitCocycle_glue_iso {X : Scheme.{u}} (K : X.OrderedAffineCover)
    (L : X.Modules) (hframe : ∀ i, ∃ s : Γ(L, K.U i), Scheme.Modules.IsFrameOn s (K.U i)) :
    ∃ g : Scheme.Modules.UnitCocycle K.U, Nonempty (Scheme.Modules.glueOfCocycle g ≅ L) := by
  choose s hs using hframe
  obtain ⟨g, hg⟩ := WeilModuliSmallLiftLineObstruction.exists_frameUnitCocycle s hs
  obtain ⟨φ, -⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame
      K.iSup_eq_top g s hs hg
  exact ⟨g, ⟨φ.symm⟩⟩

#print axioms s1_exists_standardSmooth_frame_cover
#print axioms s1_exists_liftAtlas_transitions_frames
#print axioms s1_exists_unitCocycle_glue_iso

end HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs
