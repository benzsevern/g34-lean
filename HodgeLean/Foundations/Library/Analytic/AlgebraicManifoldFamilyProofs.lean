module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Analytic.Analytification
import HodgeLean.Foundations.Library.Analytic.IntegralComponentResolution
import HodgeLean.Ported.Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Analytic

theorem exists_proper_smooth_family_over_complex_aux (X : Over (Spec ↧ℂ)) [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (Y : Fin n → Over (Spec ↧ℂ))
      (smooth : ∀ j, SmoothOfRelativeDimension (d j) (Y j).hom)
      (ft : ∀ j, LocallyOfFiniteType (Y j).hom)
      (qc : ∀ j, QuasiCompact (Y j).hom) (sep : ∀ j, IsSeparated (Y j).hom)
      (f : ∀ j, Y j ⟶ X),
      (∀ j, IsProper (f j).left) ∧
        ∀ x : ComplexPoint X, ∃ j, ∃ y : ComplexPoint (Y j), Point.map (f j) y = x := by
  classical
  let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let : IsNoetherian X.left := AlgebraicGeometry.IsNoetherian.mk
  let C := ↥(irreducibleComponents X.left)
  let : Fintype C := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.fintype
  let e := Fintype.equivFin C
  let I (c : C) := X.left.irreducibleComponentIdeal c.val c.property
  let Z (c : C) : Over (Spec ↧ℂ) := Over.mk ((I c).subschemeι ≫ X.hom)
  let i (c : C) : Z c ⟶ X := Over.homMk (I c).subschemeι
  have hresolve (c : C) : Nonempty (IntegralComponentResolution (Z c)) := by
    have : IsIntegral (Z c).left :=
      Hironaka.Resolution.isIntegral_irreducibleComponent_of_isReduced c.val c.property
    have : LocallyOfFiniteType (Z c).hom :=
      inferInstanceAs (LocallyOfFiniteType ((I c).subschemeι ≫ X.hom))
    have : QuasiCompact (Z c).hom :=
      inferInstanceAs (QuasiCompact ((I c).subschemeι ≫ X.hom))
    have : IsSeparated (Z c).hom :=
      inferInstanceAs (IsSeparated ((I c).subschemeι ≫ X.hom))
    exact exists_integralComponentResolution (Z c)
  let R (c : C) := Classical.choice (hresolve c)
  refine ⟨Fintype.card C, fun j => (R (e.symm j)).dim, fun j => (R (e.symm j)).source,
    fun j => (R (e.symm j)).smooth, fun j => (R (e.symm j)).locallyOfFiniteType,
    fun j => (R (e.symm j)).quasiCompact, fun j => (R (e.symm j)).separated,
    fun j => (R (e.symm j)).map ≫ i (e.symm j), ?_, ?_⟩
  · intro j
    let c := e.symm j
    have : IsProper (R c).map.left := (R c).proper
    change IsProper ((R c).map.left ≫ (I c).subschemeι)
    infer_instance
  · intro x
    let c : C := ⟨irreducibleComponent x.underlying, irreducibleComponent_mem_irreducibleComponents _⟩
    have : IsClosedImmersion (i c).left := inferInstanceAs (IsClosedImmersion (I c).subschemeι)
    have hx : x ∈ Set.range (Point.map (i c)) := by
      rw [range_map_of_closedImmersion (i c)]
      change x.underlying ∈ Set.range (I c).subschemeι
      rw [Scheme.IdealSheafData.range_subschemeι,
        Hironaka.Resolution.support_irreducibleComponentIdeal' c.val c.property]
      exact mem_irreducibleComponent
    obtain ⟨z, hz⟩ := hx
    obtain ⟨y, hy⟩ := (R c).lifts z
    refine ⟨e c, ?_⟩
    change ∃ w : ComplexPoint (R (e.symm (e c))).source,
      Point.map ((R (e.symm (e c))).map ≫ i (e.symm (e c))) w = x
    rw [e.symm_apply_apply]
    exact ⟨y, by rw [Point.map_comp_apply, hy, hz]⟩

theorem f4_manifold_isProperHom_aux {Y X : Over (Spec ↧ℂ)} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (f : Y ⟶ X) [IsProper f.left] :
    letI := f4_t2Space Y
    letI := f4_secondCountable Y
    an_IsProperHom (an_manifoldSpace (Fin d → ℂ) (ComplexPoint Y))
      (f4_analytification X) (Point.map f) := by
  letI : T2Space (ComplexPoint Y) := f4_t2Space Y
  letI : SecondCountableTopology (ComplexPoint Y) := f4_secondCountable Y
  have hf := f4_isProperHom f
  refine ⟨hf.1, ?_⟩
  have hid := AnalytificationAn3.manifoldToF4_isHom Y d (f4_covers Y)
    (f4_t2Space Y) (f4_secondCountable Y) (f4_atlas_isAnalytic Y (f4_covers Y))
  simpa only [Function.comp_id] using
    AnalytificationAn3.isHom_comp (an_manifoldSpace (Fin d → ℂ) (ComplexPoint Y))
      (f4_analytification Y) (f4_analytification X) hid hf.2

theorem an_exists_proper_manifold_family_of_algebraic_aux (X : Over (Spec ↧ℂ)) [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] :
    ∃ (J : Type) (_ : Countable J) (dim : J → ℕ) (N : J → Type)
      (top : ∀ j, TopologicalSpace (N j)),
      letI := top
      ∃ (charts : ∀ j, ChartedSpace (Fin (dim j) → ℂ) (N j))
        (hausdorff : ∀ j, T2Space (N j))
        (secondCountable : ∀ j, SecondCountableTopology (N j)),
        letI := charts
        letI := hausdorff
        letI := secondCountable
        ∃ (smooth : ∀ j, IsManifold 𝓘(ℂ, Fin (dim j) → ℂ) ω (N j)),
          letI := smooth
          ∃ f : ∀ j, N j → ComplexPoint X,
            (∀ j, an_IsProperHom (an_manifoldSpace (Fin (dim j) → ℂ) (N j))
              (f4_analytification X) (f j)) ∧
              ∀ x : ComplexPoint X, ∃ j, ∃ y : N j, f j y = x := by
  obtain ⟨n, d, Y, hs, hft, hqc, hsep, f, hp, hlift⟩ :=
    exists_proper_smooth_family_over_complex_aux X
  letI := hs
  letI := hft
  letI := hqc
  letI := hsep
  letI := hp
  refine ⟨Fin n, inferInstance, d, fun j => ComplexPoint (Y j), fun _ => inferInstance,
    fun _ => inferInstance, fun j => f4_t2Space (Y j), fun j => f4_secondCountable (Y j),
    fun _ => inferInstance, fun j => Point.map (f j), ?_, hlift⟩
  exact fun j => f4_manifold_isProperHom_aux (d j) (f j)

#print axioms exists_proper_smooth_family_over_complex_aux
#print axioms f4_manifold_isProperHom_aux
#print axioms an_exists_proper_manifold_family_of_algebraic_aux

end HodgeLean.Foundations.Analytic
