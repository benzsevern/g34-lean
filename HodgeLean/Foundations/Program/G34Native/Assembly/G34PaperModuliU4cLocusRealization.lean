module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusLattice

/-! # The pointwise U4c-2 lattice realization in the markings
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.AnalyticAlbanese.Realization
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear)
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocusRealization

open G34PaperModuliU4cLocus G34PaperModuliU4cLocusReduction G34PaperModuliU4cLocusLattice

private theorem mark_plane_iff
    {A B V : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup V] [Module ℚ V]
    (s : B ≃ₗ[ℚ] V) (t : V ≃ₗ[ℚ] A) (e : A →ₗ[ℚ] B)
    (P : Submodule ℂ (ℂ ⊗[ℚ] A)) (Q : Submodule ℂ (ℂ ⊗[ℚ] B)) :
    (P.map (t.symm.toLinearMap.baseChange ℂ)).map
        ((s.toLinearMap.comp (e.comp t.toLinearMap)).baseChange ℂ) =
      Q.map (s.toLinearMap.baseChange ℂ) ↔ P.map (e.baseChange ℂ) = Q := by
  have ht : t.toLinearMap.comp t.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext t.apply_symm_apply
  rw [← Submodule.map_comp, ← LinearMap.baseChange_comp,
    LinearMap.comp_assoc, LinearMap.comp_assoc, ht, LinearMap.comp_id, LinearMap.baseChange_comp,
    Submodule.map_comp]
  exact (Submodule.map_injective_of_injective
    (s.baseChange ℚ ℂ B V).injective).eq_iff

private def pointed_iso_of_marked_hodge {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    {V : Type} [AddCommGroup V] [Module ℚ V] (I : V → Prop)
    (s : HQ X 1 ≃ₗ[ℚ] V) (t : V ≃ₗ[ℚ] HQ Y 1)
    (hs : ∀ x, HasIntegralPeriods x ↔ I (s x))
    (ht : ∀ v, I v ↔ HasIntegralPeriods (t v))
    (a : V →ₗ[ℚ] V)
    (hgeom : Function.Bijective a ∧ (∀ v, I v ↔ I (a v)) ∧
        ((complexHolomorphicH1 Y).map (t.symm.toLinearMap.baseChange ℂ)).map (a.baseChange ℂ) =
          (complexHolomorphicH1 X).map (s.toLinearMap.baseChange ℂ)) :
    {f : X ≅ Y // IsMonHom f.hom ∧
      s.toLinearMap.comp ((homPullback f.hom 1).comp t.toLinearMap) = a} := by
  obtain ⟨ha, hInt, hH⟩ := hgeom
  let e := (t.symm.trans (LinearEquiv.ofBijective a ha)).trans s.symm
  have hmark : s.toLinearMap.comp (e.toLinearMap.comp t.toLinearMap) = a := by
    ext v
    change s (s.symm (a (t.symm (t v)))) = a v
    rw [t.symm_apply_apply, s.apply_symm_apply]
  have he : ∀ x, HasIntegralPeriods x ↔ HasIntegralPeriods (e x) := by
    intro x
    have hbefore : HasIntegralPeriods x ↔ I (t.symm x) := by
      simpa only [t.apply_symm_apply] using (ht (t.symm x)).symm
    refine hbefore.trans (Iff.trans ?_ (hs (e x)).symm)
    change I (t.symm x) ↔ I (s (s.symm (a (t.symm x))))
    rw [s.apply_symm_apply]
    exact hInt (t.symm x)
  have hplane := (mark_plane_iff s t e.toLinearMap
    (complexHolomorphicH1 Y) (complexHolomorphicH1 X)).mp (hmark.symm ▸ hH)
  obtain ⟨f, hf, hp⟩ := pointedIso_of_integral_hodge_equiv e he hplane
  exact ⟨f, hf, by rw [hp]; exact hmark⟩

private theorem marked_iso_iff {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    {V : Type} [AddCommGroup V] [Module ℚ V] (I : V → Prop)
    (s : HQ X 1 ≃ₗ[ℚ] V) (t : V ≃ₗ[ℚ] HQ Y 1)
    (hs : ∀ x, HasIntegralPeriods x ↔ I (s x))
    (ht : ∀ v, I v ↔ HasIntegralPeriods (t v))
    (a : V →ₗ[ℚ] V) :
    (∃ f : X ≅ Y, s.toLinearMap.comp ((homPullback f.hom 1).comp t.toLinearMap) = a) ↔
      Function.Bijective a ∧ (∀ v, I v ↔ I (a v)) ∧
        ((complexHolomorphicH1 Y).map (t.symm.toLinearMap.baseChange ℂ)).map (a.baseChange ℂ) =
          (complexHolomorphicH1 X).map (s.toLinearMap.baseChange ℂ) := by
  constructor
  · rintro ⟨f, rfl⟩
    let u := pullbackHomeomorph (Point.isoMapHomeomorph f)
    have hu : u.toLinearMap = homPullback f.hom 1 := pullbackHomeomorph_iso f
    refine ⟨by rw [← hu]; exact ((t.trans u).trans s).bijective, fun v ↦ ?_, ?_⟩
    · rw [← hu]
      exact (ht v).trans ((pullbackHomeomorph_integral (Point.isoMapHomeomorph f) (t v)).trans
        (hs (u (t v))))
    · exact (mark_plane_iff s t _ _ _).mpr (iso_pullback_holomorphic f)
  · intro h
    obtain ⟨f, _, hf⟩ := pointed_iso_of_marked_hodge I s t hs ht a h
    exact ⟨f, hf⟩

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local macro "fixedMark" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

private theorem compare_integral (m : B) (x : b2b_dual Λ) :
    HasIntegralPeriods (TopBetti.ingredients.compare m x) ↔ ∀ l : Λ, ∃ z : ℤ, x l = (z : ℚ) := by
  constructor
  · intro h l
    obtain ⟨z, hz⟩ := h (fixedMark m l)
    have hp : abelianPeriodEquiv ((F).univ m).X (TopBetti.ingredients.compare m x) (fixedMark m l) =
        x l := TopBetti.ingredients_periods m x l
    exact ⟨z, hp.symm.trans hz⟩
  · intro h l
    obtain ⟨u, rfl⟩ := (fixedMark m).surjective l
    obtain ⟨z, hz⟩ := h u
    have hp : abelianPeriodEquiv ((F).univ m).X (TopBetti.ingredients.compare m x) (fixedMark m u) =
        x u := TopBetti.ingredients_periods m x u
    exact ⟨z, hp.trans hz⟩

private theorem fixed_mark_integral (m : B) (v : HQ ((F).univ origin).X 1) :
    IsIntegralMarkingClass v ↔
      HasIntegralPeriods (((TopBetti.ingredients.compare origin).symm.trans
        (TopBetti.ingredients.compare m)) v) := by
  let e := TopBetti.ingredients.compare origin
  let x := e.symm v
  have h₀ := compare_integral origin x
  have hv : e x = v := e.apply_symm_apply v
  change HasIntegralPeriods (e x) ↔ _ at h₀
  rw [hv] at h₀
  exact h₀.trans (compare_integral m x).symm

set_option maxHeartbeats 400000 in
/-- The normalized pointwise lattice criterion in the cohomology markings.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Prop. 1.2.1
(checked against source), and `TopBetti.ingredients_periods`. -/
theorem transportedLatticeHodgeIso_of_periods : transportedLatticeHodgeIso_iff_target := by
  intro M relativeA q baseIso φ _ _ m hP a
  let X := (b1_complexFiber relativeA (q m)).total
  let Y := ((F).univ m).X
  let R := ((F).univ origin).X
  let : IsProjective X.hom := hP
  let : IsIntegral X.left := b1_baseChange_isIntegral_of_field relativeA (q m).left
  let h : ComplexPoint R ≃ₜ ComplexPoint X := (Point.isoMapHomeomorph baseIso).symm.trans (φ m)
  let s := pullbackHomeomorph h
  let t := (TopBetti.ingredients.compare origin).symm.trans (TopBetti.ingredients.compare m)
  have hmark (f : X ≅ Y) : transportedMarking M relativeA q baseIso φ m f =
      s.toLinearMap.comp ((homPullback f.hom 1).comp t.toLinearMap) := by
    have h₁ := pullbackHomeomorph_comp h (Point.isoMapHomeomorph f)
    have h₂ := pullbackHomeomorph_iso f
    change (pullbackHomeomorph (h.trans (Point.isoMapHomeomorph f))).toLinearMap.comp t.toLinearMap = _
    rw [h₁, h₂, LinearMap.comp_assoc]
  have ht : ∀ v, IsIntegralMarkingClass v ↔ HasIntegralPeriods (t v) :=
    fixed_mark_integral m
  have hs : ∀ v, HasIntegralPeriods v ↔ IsIntegralMarkingClass (s v) :=
    pullbackHomeomorph_integral h
  change (∃ f : X ≅ Y, transportedMarking M relativeA q baseIso φ m f = a) ↔ _
  simp only [hmark]
  exact marked_iso_iff IsIntegralMarkingClass s t hs ht a

set_option maxHeartbeats 400000 in
/-- Every admissible transported lattice action has a zero-preserving realization, by algebraizing
its complex-linear lift.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.1 and
App. A, Cor. A.4 (checked against source); Serre, GAGA (1956), Proposition 13. -/
@[no_expose] def pointedIso_of_transportedHodgePlane
    (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
    (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (m : B) (hP : IsProjective (b1_complexFiber relativeA (q m)).total.hom)
    (a : HQ ((F).univ origin).X 1 →ₗ[ℚ] HQ ((F).univ origin).X 1)
    (ha : Function.Bijective a ∧ (∀ v, IsIntegralMarkingClass v ↔ IsIntegralMarkingClass (a v)) ∧
      (fixedHodgePlane m).map (a.baseChange ℂ) = relativeHodgePlane M relativeA q baseIso φ m hP) :
    {f : (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X //
      Point.map f.hom 1 = 1 ∧ transportedMarking M relativeA q baseIso φ m f = a} := by
  let X := (b1_complexFiber relativeA (q m)).total
  let R := ((F).univ origin).X
  let : IsProjective X.hom := hP
  let : IsIntegral X.left := b1_baseChange_isIntegral_of_field relativeA (q m).left
  let h : ComplexPoint R ≃ₜ ComplexPoint X := (Point.isoMapHomeomorph baseIso).symm.trans (φ m)
  let s := pullbackHomeomorph h
  let t := (TopBetti.ingredients.compare origin).symm.trans (TopBetti.ingredients.compare m)
  have ht : ∀ v, IsIntegralMarkingClass v ↔ HasIntegralPeriods (t v) := fixed_mark_integral m
  have hs : ∀ v, HasIntegralPeriods v ↔ IsIntegralMarkingClass (s v) := pullbackHomeomorph_integral h
  obtain ⟨f, hf, hfa⟩ := pointed_iso_of_marked_hodge IsIntegralMarkingClass s t hs ht a ha
  let : IsMonHom f.hom := hf
  refine ⟨f, MonObj.one_comp f.hom, ?_⟩
  change (pullbackHomeomorph (h.trans (Point.isoMapHomeomorph f))).toLinearMap.comp t.toLinearMap = a
  rw [pullbackHomeomorph_comp, pullbackHomeomorph_iso, LinearMap.comp_assoc]
  exact hfa

#print axioms pointedIso_of_transportedHodgePlane

#print axioms transportedLatticeHodgeIso_of_periods

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocusRealization
