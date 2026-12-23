module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatNeighbourhood
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteRank
public import HodgeLean.Foundations.Program.SchoenCycleC1ComplexGenericEtaleHelpers

@[expose] public section

/-! # Finite etale affine target opens for original proper generically finite maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A dominant proper equal-dimensional integral complex map has an actual
nonempty affine target open on which the original map is finite etale.
Source: Fulton, Intersection Theory, §1.4; generic separability in characteristic zero. -/
theorem proper_generic_finite_etale_affine_open {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hgen : f.left (genericPoint X.left) = genericPoint Y.left)
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left)) :
    ∃ W : Y.left.Opens, (W : Set Y.left).Nonempty ∧ IsAffineOpen W ∧
      IsFinite (f.left ∣_ W) ∧ Etale (f.left ∣_ W) := by
  obtain ⟨V, hyV, hV, hfin, hflat⟩ := proper_finite_generic_fibre_flat_neighbourhood f.left
    (generic_fibre_finite f hdim)
  let XV := openScheme X (f.left ⁻¹ᵁ V)
  let YV := openScheme Y V
  let g : XV ⟶ YV := Over.homMk (f.left ∣_ V) (by
    change (f.left ∣_ V) ≫ (V.ι ≫ Y.hom) = (f.left ⁻¹ᵁ V).ι ≫ X.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w f])
  letI : Nonempty YV.left := ⟨⟨genericPoint Y.left, hyV⟩⟩
  letI : Nonempty XV.left := ⟨⟨genericPoint X.left, by
    change f.left (genericPoint X.left) ∈ V
    rwa [hgen]⟩⟩
  letI : IsIntegral XV.left := isIntegral_of_isOpenImmersion (f.left ⁻¹ᵁ V).ι
  letI : IsIntegral YV.left := isIntegral_of_isOpenImmersion V.ι
  letI : IsFinite g.left := hfin
  letI : Flat g.left := hflat
  have hggen : g.left (genericPoint XV.left) = genericPoint YV.left := by
    have h := flat_image_mem_genericPoints g.left (genericPoint XV.left)
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  letI : Surjective g.left := ⟨by
    intro y
    have hc : IsClosed (Set.range g.left) := by
      simpa only [Set.image_univ] using g.left.isClosedMap Set.univ isClosed_univ
    exact (genericPoint_specializes y).mem_closed hc ⟨genericPoint XV.left, hggen⟩⟩
  letI : LocallyOfFiniteType YV.hom := by
    change LocallyOfFiniteType (V.ι ≫ Y.hom)
    infer_instance
  letI : IsLocallyNoetherian YV.left := LocallyOfFiniteType.isLocallyNoetherian YV.hom
  letI : IsFinite (f.left ∣_ V) := hfin
  letI : Flat (f.left ∣_ V) := hflat
  obtain ⟨T, hT, _, hEtT⟩ :=
    HodgeLean.Foundations.Program.s2e_c1_complex_finite_exists_etale_base_open XV YV g
  obtain ⟨y, hyT⟩ := hT
  obtain ⟨U, hU, hyU, hUT⟩ := exists_isAffineOpen_mem_and_subset (X := YV.left) hyT
  letI : Etale (g.left ∣_ T) := hEtT
  have hEtU : Etale (g.left ∣_ U) := by
    have hh := (MorphismProperty.arrow_mk_iso_iff @Etale
      (morphismRestrictRestrict g.left T (T.ι ⁻¹ᵁ U))).mp
      (inferInstanceAs (Etale ((g.left ∣_ T) ∣_ (T.ι ⁻¹ᵁ U))))
    have he : T.ι ''ᵁ (T.ι ⁻¹ᵁ U) = U := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, hUT hz⟩, hz, rfl⟩
    rwa [he] at hh
  letI : Etale ((f.left ∣_ V) ∣_ U) := hEtU
  have hEtW : Etale (f.left ∣_ (V.ι ''ᵁ U)) :=
    (MorphismProperty.arrow_mk_iso_iff @Etale (morphismRestrictRestrict f.left V U)).mp
      inferInstance
  have hfinW := (finite_flat_morphismRestrict_image f.left V U).1
  exact ⟨V.ι ''ᵁ U, ⟨V.ι y, ⟨y, hyU, rfl⟩⟩,
    hU.image_of_isOpenImmersion V.ι, hfinW, hEtW⟩

end HodgeLean.Foundations.Motives
