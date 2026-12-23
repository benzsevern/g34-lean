module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleChartsDefs
public import HodgeLean.Foundations.Library.Families.SmoothPullbackAffineMaps
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.EtaleHolomorphicEvaluation
public import HodgeLean.Foundations.Program.SchoenCycleComplexSectionPullback
public import HodgeLean.Foundations.Program.SchoenCycleSectionEvaluation
public import HodgeLean.Adapters.NormalConeB4aGysinOpenEvaluation

/-! # Holomorphic inverse sheets in relative étale coordinates

The inverse reads polynomial constants from the holomorphic base map
and polynomial variables from the vertical coordinates on its target.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open AlgebraicGeometry.SingularCycles
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

private theorem inverse_evaluates_holomorphically
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    {p : X ⟶ M} {q : B → ComplexPoint M}
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    {V : X.left.Opens} {r : ℕ}
    (U : M.left.Opens) (hVU : V ≤ p.left ⁻¹ᵁ U)
    (a : MvPolynomial (Fin r) Γ(M.left, U) →+* Γ(X.left, V))
    (ha : a.Etale) (haC : a.comp MvPolynomial.C = (p.left.appLE U V hVU).hom)
    (d : OpenPartialHomeomorph (AnalyticPullback p q) (B × (Fin r → ℂ)))
    (hd : ∀ y ∈ d.source, y.val.2 ∈ Point.overOpen V ∧
      d y = (y.val.1, fun i ↦ Point.evaluate V (a (MvPolynomial.X i)) y.val.2))
    (b : Γ(X.left, V)) :
    (manifoldProduct E (Fin r → ℂ) B (Fin r → ℂ)).IsHolFun
      (fun z : d.target ↦ Point.evaluate V b (d.symm z).val.2) := by
  let F := Fin r → ℂ
  let : ChartedSpace (E × F) (B × F) := prodChartedSpace E B F F
  let : IsManifold 𝓘(ℂ, E × F) ω (B × F) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod B F
  let S := manifoldProduct E F B F
  let s : d.target → ComplexPoint X := fun z ↦ (d.symm z).val.2
  have hs : Continuous s := (continuous_snd.comp continuous_subtype_val).comp
    (d.continuousOn_symm.comp_continuous continuous_subtype_val fun z ↦ z.2)
  have hsV (z : d.target) : s z ∈ Point.overOpen V := (hd _ (d.map_target z.2)).1
  have hsbase (z : d.target) : Point.map p (s z) = q z.val.1 := by
    have h := (hd _ (d.map_target z.2)).2
    rw [d.right_inv z.2] at h
    exact (d.symm z).property.trans (congrArg (fun v : B ↦ q v) (congrArg Prod.fst h).symm)
  have hscoord (z : d.target) (i : Fin r) :
      Point.evaluate V (a (MvPolynomial.X i)) (s z) = z.val.2 i := by
    have h := (hd _ (d.map_target z.2)).2
    rw [d.right_inv z.2] at h
    exact (congrArg (fun w : B × F ↦ w.2 i) h).symm
  let A := Γ(M.left, U)
  let P := MvPolynomial (Fin r) A
  let D := Γ(X.left, V)
  let : Algebra ℂ A := s2e_step1_sectionAlgebra M U
  let : Algebra ℂ D := s2e_step1_sectionAlgebra X V
  let : Algebra P D := a.toAlgebra
  let : IsScalarTower ℂ P D := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℂ D c = a (MvPolynomial.C (algebraMap ℂ A c))
    exact ((s2e_complex_section_pullback X M p U V hVU).commutes c).symm.trans
      (DFunLike.congr_fun haC _).symm
  let : Algebra.Etale P D := RingHom.etale_algebraMap.mp ha
  let ev (z : d.target) := s2e_step1_pointEvaluation X V (s z)
    (s2e_step1_point_preimage X (s z) V (hsV z))
  have hev (z : d.target) (c : D) : ev z c = Point.evaluate V c (s z) :=
    (s2e_regular_evaluation_eq_pointEvaluation X V (s z) (hsV z) _ c).symm
  have hevc (c : D) : Continuous (fun z ↦ ev z c) := by
    simp_rw [hev]
    exact (anb_isHolFun_continuous _ (f4_isHolFun_evaluate X V c)).comp (hs.subtype_mk hsV)
  have hfst : an_IsHom S (an_manifoldSpace E B) (Prod.fst : B × F → B) := by
    apply (an_manifold_isHom_iff _).2
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hb : an_IsHom S (f4_analytification M) (q ∘ (Prod.fst : B × F → B)) :=
    anrem_isHom_comp S _ _ hfst hq
  have hC (c : A) : S.IsHolFun (fun z : d.target ↦ ev z (a (MvPolynomial.C c))) := by
    have hsub : d.target ⊆ (q ∘ (Prod.fst : B × F → B)) ⁻¹' Point.overOpen U := by
      intro z hz
      change q z.1 ∈ Point.overOpen U
      rw [← hsbase ⟨z, hz⟩]
      exact hVU (hsV ⟨z, hz⟩)
    have h := anrem_isHolFun_restrict S hsub (hb.2 _ (Point.isOpen_overOpen U) _
      (f4_isHolFun_evaluate M U c))
    convert h using 2 with z
    have hac : a (MvPolynomial.C c) = (p.left.appLE U V hVU).hom c :=
      DFunLike.congr_fun haC c
    rw [hev, hac]
    exact (Point.evaluate_res hVU (p.left.app U c) (s z) (hsV z)).symm.trans
      ((Point.evaluate_map p U c (s z)).symm.trans
        (congrArg (Point.evaluate U c) (hsbase z)))
  have hX (i : Fin r) : S.IsHolFun (fun z : d.target ↦ ev z (a (MvPolynomial.X i))) := by
    have hmd : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, ℂ) ω (fun z : B × F ↦ z.2 i) := by
      rw [modelWithCornersSelf_prod]
      exact (ContinuousLinearMap.proj i : F →L[ℂ] ℂ).contMDiff.comp contMDiff_snd
    have h : S.IsHolFun (fun z : d.target ↦ z.val.2 i) :=
      (an_manifold_isHolFun_iff (fun z : B × F ↦ z.2 i) d.open_target).2 hmd.contMDiffOn
    convert h using 2 with z
    exact (hev z _).trans (hscoord z i)
  have hpol (c : P) : S.IsHolFun (fun z : d.target ↦ ev z (a c)) := by
    induction c using MvPolynomial.induction_on with
    | C c => exact hC c
    | add c d hc hd =>
      simp only [map_add]
      exact (S.atlas.holSubring _).add_mem hc hd
    | mul_X c i hc =>
      simp only [map_mul]
      exact (S.atlas.holSubring _).mul_mem hc (hX i)
  have h := etale_holomorphic_evaluation S d.open_target ev hevc hpol b
  change S.IsHolFun (fun z : d.target ↦ Point.evaluate V b (s z))
  simpa only [hev] using h

/-- A topological sheet that reads relative étale coordinates has holomorphic inverse
into the total scheme's analytification, over any holomorphic base map.
Source: SGA 1 (1971), Exposé XII, §3, Proposition 3.1 (checked against source). -/
theorem inverse_isHom_of_etaleCoordinateChart
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    {p : X ⟶ M} {q : B → ComplexPoint M}
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    {W : M.left.Opens} {V : X.left.Opens} {r : ℕ} {coord : Fin r → Γ(X.left, V)}
    (hcoord : IsEtaleCoordinateChart p W V coord)
    (d : OpenPartialHomeomorph (AnalyticPullback p q) (B × (Fin r → ℂ)))
    (hd : ∀ y ∈ d.source, y.val.2 ∈ Point.overOpen V ∧
      d y = (y.val.1, fun i ↦ Point.evaluate V (coord i) y.val.2)) :
    an_IsHom (anrem_openSpace (manifoldProduct E (Fin r → ℂ) B (Fin r → ℂ)) d.open_target)
      (f4_analytification X) (fun z : d.target ↦ (d.symm z).val.2) := by
  obtain ⟨hV, U, _, hVU, a, ha, haC, hXa⟩ := hcoord
  have hfield (y : AnalyticPullback p q) (hy : y ∈ d.source) :
      y.val.2 ∈ Point.overOpen V ∧
        d y = (y.val.1, fun i ↦ Point.evaluate V (a (MvPolynomial.X i)) y.val.2) := by
    simpa only [hXa] using hd y hy
  let S := manifoldProduct E (Fin r → ℂ) B (Fin r → ℂ)
  let R := anrem_openSpace S d.open_target
  let Z := ComplexPoint.openScheme X V
  let : IsAffine Z.left := hV
  let : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X.hom))
  let : IsSeparated Z.hom := inferInstanceAs (IsSeparated (V.ι ≫ X.hom))
  let : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (V.ι ≫ X.hom))
  let e := ComplexPoint.openHomeomorph X V
  let s : d.target → ComplexPoint X := fun z ↦ (d.symm z).val.2
  have hs : Continuous s := (continuous_snd.comp continuous_subtype_val).comp
    (d.continuousOn_symm.comp_continuous continuous_subtype_val fun z ↦ z.2)
  have hsV (z : d.target) : s z ∈ Point.overOpen V := (hd _ (d.map_target z.2)).1
  let f : d.target → ComplexPoint Z := fun z ↦ e.symm ⟨s z, hsV z⟩
  let j := ComplexPoint.openInclusion X V
  have hj (z : d.target) : Point.map j (f z) = s z := congrArg Subtype.val (e.apply_symm_apply _)
  have hf : an_IsHom R (f4_analytification Z) f := by
    apply affine_isHom_of_evaluate R f (e.continuous_symm.comp (hs.subtype_mk hsV))
    intro b
    let c : Γ(X.left, V) := V.topIso.hom b
    have h := anrem_isHolFun_openSpace S d.open_target
      (inverse_evaluates_holomorphically hq U.1 hVU a ha haC d hfield c)
    have hsub : (univ : Set d.target) ⊆ Subtype.val ⁻¹' d.target := fun z _ ↦ z.2
    convert anrem_isHolFun_restrict R hsub h using 2 with z
    change Point.evaluate ⊤ b (f z) = Point.evaluate V c (s z)
    rw [← hj z]
    have htop : V.topIso.inv c = b := by
      change V.topIso.inv (V.topIso.hom b) = b
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
      rfl
    rw [HodgeLean.Adapters.a3b4a_gysin_open_top_evaluation X.hom V c (f z), htop]
  have h := anrem_isHom_comp R (f4_analytification Z) (f4_analytification X) hf (f4_map_isHom j)
  have hEq : Point.map j ∘ f = s := funext hj
  simpa only [hEq] using h

#print axioms inverse_isHom_of_etaleCoordinateChart

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
