module

public import HodgeLean.Adapters.AbelianHomPullback
public import HodgeLean.Foundations.CupProductOfNatural
import HodgeLean.Adapters.GagaMaps
import Other.AlgebraicTopology.Singular.SupportNaturality
import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexPointExt
import HodgeLean.Foundations.Library.AnalyticAlbanese.Basic
import HodgeLean.Adapters.ExpHolomorphic
import HodgeLean.Foundations.Connected
import Mathlib.Geometry.Manifold.Complex

/-! # Pointed degree-one uniqueness for the re-marking of the G34 fibres

A pointed holomorphic map between the fibres is a homomorphism. Its rational
period action determines its complex-linear lift and hence its complex-point map.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Manifold TopologicalSpace Set
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.AnalyticAlbanese
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_id)
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cPointed

variable {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]

set_option maxHeartbeats 400000 in
/-- A morphism preserving zero on complex points is a homomorphism of abelian varieties.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2. -/
theorem isMonHom_of_pointed
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (hf : Point.map f 1 = 1) : IsMonHom f := by
  let : PathConnectedSpace (ComplexPoint X) := HodgeLean.Foundations.pathConnectedSpace_complexPoint X
  let IX := modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ)
  let IY := modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)
  have : LieGroup IX ω (ComplexPoint X) := spec_lieGroup_complexPoint X (dim X.left)
  have : LieGroup IY ω (ComplexPoint Y) := spec_lieGroup_complexPoint Y (dim Y.left)
  let D : ComplexPoint X × ComplexPoint X → ComplexPoint Y :=
    fun p ↦ Point.map f (p.1 * p.2) / (Point.map f p.1 * Point.map f p.2)
  have hfcont := Point.continuous_map f
  have hDcont : Continuous D :=
    (hfcont.comp (continuous_fst.mul continuous_snd)).div'
      ((hfcont.comp continuous_fst).mul (hfcont.comp continuous_snd))
  have hslice (y : ComplexPoint X) :
      ContMDiff IX IY ω (fun x ↦ D (x, y)) := by
    have ha := spec_contMDiff_pointMap X Y (dim X.left) (dim Y.left) f
    have ht : ContMDiff IX IX ω (fun x : ComplexPoint X ↦ x * y) :=
      contMDiff_id.mul contMDiff_const
    have hc : ContMDiff IX IY ω (fun _ : ComplexPoint X ↦ Point.map f y) := contMDiff_const
    exact (ha.comp ht).div (ha.mul hc)
  have hleft (y : ComplexPoint X) : D (1, y) = 1 := by
    simp only [D, one_mul, hf, div_self']
  have hright (x : ComplexPoint X) : D (x, 1) = 1 := by
    simp only [D, mul_one, hf, div_self']
  let S : Set (ComplexPoint X) := ⋂ x : ComplexPoint X, {y | D (x, y) = 1}
  have hclosed : IsClosed S :=
    isClosed_iInter fun x ↦ isClosed_eq (hDcont.comp (continuous_const.prodMk continuous_id))
      continuous_const
  let e := extChartAt IY (1 : ComplexPoint Y)
  have he : (1 : ComplexPoint Y) ∈ e.source := mem_extChartAt_source _
  have heopen : IsOpen e.source := by
    change IsOpen (extChartAt IY (1 : ComplexPoint Y)).source
    rw [extChartAt_source]
    exact (chartAt _ _).open_source
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hsubset : (Set.univ : Set (ComplexPoint X)) ×ˢ {y} ⊆ D ⁻¹' e.source := by
      rintro ⟨x, z⟩ ⟨_, hz⟩
      have hz' : z = y := Set.mem_singleton_iff.mp hz
      subst z
      have hx : D (x, y) = 1 := Set.mem_iInter.mp hy x
      change D (x, y) ∈ e.source
      rw [hx]
      exact he
    obtain ⟨U, V, _, hV, hU, hyv, hUV⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := y)) (heopen.preimage hDcont) hsubset
    refine Filter.mem_of_superset (hV.mem_nhds (hyv (Set.mem_singleton y))) fun z hz ↦ ?_
    have hmem (x : ComplexPoint X) : D (x, z) ∈ e.source :=
      hUV ⟨hU (Set.mem_univ x), hz⟩
    have hd : MDifferentiable IX IY (fun x ↦ e (D (x, z))) := by
      intro x
      have hchart : MDifferentiableAt IY IY e (D (x, z)) :=
        mdifferentiableAt_extChartAt (by simpa only [e, extChartAt_source] using hmem x)
      exact hchart.comp x (((hslice z).mdifferentiable (by simp)) x)
    apply Set.mem_iInter.mpr
    intro x
    change D (x, z) = 1
    exact (e.injOn (hmem x) he) ((hd.apply_eq_of_compactSpace x 1).trans (congrArg e (hleft z)))
  have hS : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, Set.mem_iInter.mpr hright⟩
  apply (faithful_group_reflection X Y).2 f hf
  intro x y
  have hy : y ∈ S := hS.symm ▸ Set.mem_univ y
  exact div_eq_one.mp (Set.mem_iInter.mp hy x)

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

private theorem lattice_eq_of_periods {a b : abelianPeriodLattice Y}
    (h : ∀ x, abelianPeriod Y x a = abelianPeriod Y x b) : a = b := by
  obtain ⟨e, he⟩ := spec_abelianPeriod_equiv Y
  refine (abelianLatticeBasis Y).ext_elem fun i ↦ ?_
  let χ : abelianPeriodLattice Y →+ ℚ :=
    (Int.castAddHom ℚ).comp ((abelianLatticeBasis Y).coord i).toAddMonoidHom
  have hχ := h (e.symm χ)
  rw [← he, ← he, LinearEquiv.apply_symm_apply] at hχ
  have hcoord : ((abelianLatticeBasis Y).repr a i : ℚ) = (abelianLatticeBasis Y).repr b i := hχ
  exact_mod_cast hcoord

set_option maxHeartbeats 400000 in
/-- Pointed fibre maps are determined by their degree-one pullbacks.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2,
the analytic and rational representations, and `CategoryTheory.Over.hom_ext_of_point_map`. -/
theorem pointed_hom_ext_of_homPullback (f g : X ⟶ Y)
    (hf : Point.map f 1 = 1) (hg : Point.map g 1 = 1)
    (hfg : homPullback f 1 = homPullback g 1) : f = g := by
  let : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  let : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
    (complexSelfProductIntegral_of_isIntegral Y)
  let : IsMonHom f := isMonHom_of_pointed f hf
  let : IsMonHom g := isMonHom_of_pointed g hg
  obtain ⟨L, hL⟩ := spec_abelianHom_analyticRepresentation f
  obtain ⟨K, hK⟩ := spec_abelianHom_analyticRepresentation g
  have hΛ (l : abelianPeriodLattice X) : L l = K l := by
    have h := lattice_eq_of_periods
      (a := ⟨L l, homPullback_analyticRepresentation_mem_lattice f L hL l⟩)
      (b := ⟨K l, homPullback_analyticRepresentation_mem_lattice g K hK l⟩)
      (fun x ↦ by
        rw [← abelianPeriod_homPullback_analyticRepresentation f L hL,
          ← abelianPeriod_homPullback_analyticRepresentation g K hK, hfg])
    exact congrArg Subtype.val h
  have hLK : L.restrictScalars ℝ = K.restrictScalars ℝ := by
    let := isZLattice_complexExponentialLattice X (dim X.left)
    refine LinearMap.ext_on (IsZLattice.span_top (L := abelianPeriodLattice X)) ?_
    intro w hw
    exact hΛ ⟨w, hw⟩
  apply CategoryTheory.Over.hom_ext_of_point_map
  funext p
  obtain ⟨v, hv⟩ := surjective_complexExponential X (dim X.left) (Additive.ofMul p)
  have hp : (complexExponential X (dim X.left) v).toMul = p := congrArg Additive.toMul hv
  have hval : L v = K v := LinearMap.congr_fun hLK v
  rw [← hp, ← hL, ← hK, hval]

/-- Left translation descends to an algebraic isomorphism.
Source: Serre, *Géométrie algébrique et géométrie analytique* (1956), Proposition 13. -/
theorem exists_translation (Y : Over (Spec (CommRingCat.of ℂ))) [GrpObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (p : ComplexPoint Y) :
    ∃ e : Y ≅ Y, Point.map e.hom = fun x ↦ p * x := by
  obtain ⟨t, ht⟩ := gagam_algebraize Y Y (fun x ↦ p * x) (spec_contMDiff_mul_left Y (dim Y.left) p)
  obtain ⟨u, hu⟩ := gagam_algebraize Y Y (fun x ↦ p⁻¹ * x) (spec_contMDiff_mul_left Y (dim Y.left) p⁻¹)
  have htu : t ≫ u = 𝟙 Y := by
    apply CategoryTheory.Over.hom_ext_of_point_map
    funext x
    rw [Point.map_comp_apply, Point.map_id, ht, hu]
    change p⁻¹ * (p * x) = x
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hut : u ≫ t = 𝟙 Y := by
    apply CategoryTheory.Over.hom_ext_of_point_map
    funext x
    rw [Point.map_comp_apply, Point.map_id, hu, ht]
    change p * (p⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  exact ⟨⟨t, u, htu, hut⟩, ht⟩

/-- A translation induces the identity on rational degree-one cohomology.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), §II.11, homotopy invariance. -/
theorem translation_sheafPullback (Y : Over (Spec (CommRingCat.of ℂ))) [GrpObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (p : ComplexPoint Y) (e : Y ≅ Y)
    (he : Point.map e.hom = fun x ↦ p * x) (v : HQ Y 1) :
    sheafPullback (TopCat.isoOfHomeo (Point.isoMapHomeomorph e)).hom 1 v = v := by
  let : PathConnectedSpace (ComplexPoint Y) := HodgeLean.Foundations.pathConnectedSpace_complexPoint Y
  let I := modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)
  have : LieGroup I ω (ComplexPoint Y) := spec_lieGroup_complexPoint Y (dim Y.left)
  let pathToOne : Path p 1 := PathConnectedSpace.somePath p 1
  let t : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Y) :=
    (TopCat.isoOfHomeo (Point.isoMapHomeomorph e)).hom
  let H : TopCat.Homotopy t (𝟙 _) :=
    { toFun := fun x ↦ pathToOne x.1 * x.2
      continuous_toFun := (pathToOne.continuous.comp continuous_fst).mul continuous_snd
      map_zero_left := fun x ↦ by
        change pathToOne 0 * x = Point.map e.hom x
        rw [pathToOne.source, he]
      map_one_left := fun x ↦ by
        change pathToOne 1 * x = x
        rw [pathToOne.target, one_mul] }
  have h := AlgebraicTopology.Singular.cohomologyMap_eq_of_homotopy ℚ 1 H
  let c := rationalCohomologyLinearEquivSingular Y 1
  have hv : c.symm (c v) = v := c.symm_apply_apply v
  have naturality (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Y)) :
      c.symm (AlgebraicTopology.Singular.cohomologyMap ℚ 1 f (c v)) = sheafPullback f 1 v :=
    (comparisonSing_natural Y Y f 1 (c v)).trans (congrArg (sheafPullback f 1) hv)
  exact (naturality t).symm.trans ((congrArg c.symm (LinearMap.congr_fun h (c v))).trans
    ((naturality (𝟙 _)).trans (sheafPullback_id _ 1 v)))

#print axioms isMonHom_of_pointed
#print axioms pointed_hom_ext_of_homPullback
#print axioms exists_translation
#print axioms translation_sheafPullback

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cPointed
