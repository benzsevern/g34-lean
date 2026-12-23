module

public import HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodVariation
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryGraphChartNormalization
import HodgeLean.Foundations.Program.VariationHodgePeriod
import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmertProper

/-! # Holomorphy of a marked period in graph coordinates

The graph is the transported degree-one Hodge plane of the actual family. In a fixed graph
chart the matrix readout is independent of the local frame used to compute it.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open scoped ContDiff TensorProduct Matrix

namespace HodgeLean.Foundations.Library.Families.MarkedPeriodGraph

private theorem graph_tail {r s : ℕ} (Z : Matrix (Fin s) (Fin r) ℂ)
    {v : Fin r ⊕ Fin s → ℂ}
    (hv : v ∈ Submodule.span ℂ (Set.range (boundary_graphFrame Z))) (k : Fin s) :
    v (Sum.inr k) = ∑ i, Z k i * v (Sum.inl i) := by
  classical
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  simp only [Finset.sum_apply, Pi.smul_apply, boundary_graphFrame, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_comm]

/-- A graph subspace determines its matrix in the chosen splitting. Source: Griffiths–Harris,
*Principles of Algebraic Geometry* (1978), ch. 1, §5 (citation not checked against the text). -/
theorem graph_coordinates_injective {r s : ℕ} {Z W : Matrix (Fin s) (Fin r) ℂ}
    (h : Submodule.span ℂ (Set.range (boundary_graphFrame Z)) =
      Submodule.span ℂ (Set.range (boundary_graphFrame W))) : Z = W := by
  ext k i
  have hi : boundary_graphFrame Z i ∈ Submodule.span ℂ (Set.range (boundary_graphFrame W)) :=
    h ▸ Submodule.subset_span ⟨i, rfl⟩
  simpa only [boundary_graphFrame, Sum.elim_inl, Sum.elim_inr, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using graph_tail W hi k

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B]

private theorem isHolomorphicOn_proj {ι : Type} [Fintype ι] {f : B → ι → ℂ} {U : Set B}
    (h : d1_IsHolomorphicOn E f U) (j : ι) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun b ↦ f b j) U := by
  let p := ((LinearMap.proj j).comp (d1_coord (ι → ℂ)).symm.toLinearMap).toContinuousLinearMap
  exact (p.contMDiff.comp_contMDiffOn h).congr (fun b _ ↦ by
    change f b j = ((d1_coord (ι → ℂ)).symm (d1_coord (ι → ℂ) (f b))) j
    rw [LinearEquiv.symm_apply_apply])

/-- The coordinates of a holomorphic family in a fixed graph chart are holomorphic. Source:
Griffiths–Harris, *Principles of Algebraic Geometry* (1978), ch. 1, §5 (citation not checked against
the text). -/
theorem contMDiffOn_of_graphs {r s : ℕ} {U : Set B} (Z : B → Fin s → Fin r → ℂ)
    (hZ : d1_IsHolomorphicFamilyOn E
      (fun b ↦ Submodule.span ℂ (Set.range (boundary_graphFrame (Z b)))) U) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin s → Fin r → ℂ) ω Z U := by
  classical
  intro b hb
  obtain ⟨W, hW, hbW, -, n, f, hf, hspan⟩ := hZ b hb
  change ∀ x ∈ W, LinearIndependent ℂ (fun i ↦ f i x) ∧
    Submodule.span ℂ (Set.range fun i ↦ f i x) =
      Submodule.span ℂ (Set.range (boundary_graphFrame (Z x))) at hspan
  have hn : n = r := calc
    n = Module.finrank ℂ (Submodule.span ℂ (Set.range fun i ↦ f i b)) := by
      simpa only [Fintype.card_fin] using (finrank_span_eq_card (hspan b hbW).1).symm
    _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (boundary_graphFrame (Z b)))) :=
      congrArg (fun S : Submodule ℂ (Fin r ⊕ Fin s → ℂ) ↦ Module.finrank ℂ S) (hspan b hbW).2
    _ = r := boundary_graphFrame_finrank (Z b)
  subst n
  let A : B → Matrix (Fin r) (Fin r) ℂ := fun x ↦ Matrix.of fun i j ↦ f j x (Sum.inl i)
  let C : B → Matrix (Fin s) (Fin r) ℂ := fun x ↦ Matrix.of fun k j ↦ f j x (Sum.inr k)
  have hdet (x : B) (hx : x ∈ W) : IsUnit (A x).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    let t := ∑ j, (u j - v j) • f j x
    have htmem : t ∈ Submodule.span ℂ (Set.range (boundary_graphFrame (Z x))) := by
      rw [← (hspan x hx).2]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hhead (i : Fin r) : t (Sum.inl i) = 0 := by
      have h := congrFun (show A x *ᵥ (u - v) = 0 by rw [Matrix.mulVec_sub, huv, sub_self]) i
      simpa only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply,
        t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
    have ht : t = 0 := by
      funext i
      cases i with
      | inl i => exact hhead i
      | inr k => simp only [graph_tail (Z x) htmem k, hhead, mul_zero, Finset.sum_const_zero,
          Pi.zero_apply]
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (hspan x hx).1 _ ht j)
  have hformula (x : B) (hx : x ∈ W) : C x * (A x)⁻¹ = Z x := by
    apply graph_coordinates_injective
    rw [boundary_graph_chart_span (A x) (C x) (hdet x hx), ← (hspan x hx).2]
    have hcols : (Matrix.fromRows (A x) (C x)).col = fun i ↦ f i x := by
      funext i j
      cases j <;> rfl
    rw [hcols]
  have hA i j := isHolomorphicOn_proj (hf j) (Sum.inl i)
  have hC (k : Fin s) j := isHolomorphicOn_proj (hf j) (Sum.inr k)
  have hcoord (k : Fin s) (i : Fin r) :
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun x ↦ (C x * (A x)⁻¹) k i) W := by
    simp only [Matrix.mul_apply]
    exact contMDiffOn_finsetSum fun j _ ↦ (hC k j).mul
      (d1per_contMDiffOn_inv hA (fun x hx ↦ (hdet x hx).ne_zero) j i)
  have hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin s → Fin r → ℂ) ω Z W := by
    exact contMDiffOn_pi_space.mpr fun k ↦ contMDiffOn_pi_space.mpr fun i ↦
      (hcoord k i).congr fun x hx ↦ congrFun (congrFun (hformula x hx).symm k) i
  exact (hs.contMDiffAt (hW.mem_nhds hbW)).contMDiffWithinAt

/-- The marked period readout of a relative abelian scheme is holomorphic on a manifold
chart. The graph comparison fixes the map pointwise and the open target fixes its chart.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source in the period-coordinate supplier). G34 v1.5, proof of `thm:transfer`
(checked against source). -/
theorem isHom_of_markedGraph [FiniteDimensional ℂ E] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (X : Over (Spec ↧ℂ)) [Module.Finite ℚ (HQ X 1)]
    (φ : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total)
    (hφ : ∃ Φ : B × ComplexPoint X ≃ₜ
        {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
          Point.map (relTorus_totalProj M A) x.2 = q x.1},
      ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y)))
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) {r s : ℕ}
    (c : (ℂ ⊗[ℚ] HQ X 1) ≃ₗ[ℂ] (Fin r ⊕ Fin s → ℂ))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {D : Opens F} (period : B → D) (Z : B → Fin s → Fin r → ℂ)
    (read : (Fin s → Fin r → ℂ) →L[ℂ] F)
    (hread : ∀ b, read (Z b) = (period b).val)
    (hgraph : ∀ b, (RelativeDegreeOneFrames.transportedDegreeOneHodgePlane A (q b) (hP b)
        (φ b)).map c.toLinearMap =
      Submodule.span ℂ (Set.range (boundary_graphFrame (Z b))))
    (S : an_ReducedSpace B) (hS : an_IsHom S (an_manifoldSpace E B) id) :
    an_IsHom S (an_manifoldSpace F D) period := by
  have hcoord := RelativeDegreeOnePeriodCoordinates.relTorus_degreeOne_hasLocalPeriodCoordinates
    M A q hq X φ hφ hP
  have hframe := RelativeDegreeOnePeriodCoordinates.localFrames_of_periodCoordinates E A q φ hP hcoord
  have hFam : d1_IsHolomorphicFamilyOn E
      (fun b ↦ Submodule.span ℂ (Set.range (boundary_graphFrame (Z b)))) Set.univ := by
    intro b hb
    obtain ⟨W, hW, hbW, hWU, n, f, hf, hspan⟩ := hframe b hb
    refine ⟨W, hW, hbW, hWU, n, fun i x ↦ c (f i x),
      fun i ↦ d1per_isHolomorphicOn_linear E c.toLinearMap (hf i), fun x hx ↦ ?_⟩
    refine ⟨(hspan x hx).1.map' c.toLinearMap (LinearMap.ker_eq_bot.mpr c.injective), ?_⟩
    change Submodule.span ℂ (Set.range (c.toLinearMap ∘ fun i ↦ f i x)) = _
    rw [Set.range_comp, ← Submodule.map_span, (hspan x hx).2, hgraph]
  have hval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω (Subtype.val ∘ period) := by
    rw [show Subtype.val ∘ period = read ∘ Z from funext fun b ↦ (hread b).symm]
    exact read.contMDiff.comp (contMDiffOn_univ.mp (contMDiffOn_of_graphs Z hFam))
  have hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω period := fun b ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := D) period _ _).mp (hval b)
  exact anrem_isHom_comp _ _ _ hS ((an_manifold_isHom_iff period).2 hp)

/-- On a connected product chart a flat order action has constant lattice endomorphisms and
each continuous label in a constant discrete covering has constant coordinates.
Source: G34 v1.5, `lem:constancy` (checked against source). Mathlib
`IsLocallyConstant.iff_continuous`. -/
theorem order_and_labels_eq {C R I Λ D : Type} [TopologicalSpace C] [PathConnectedSpace C]
    [AddCommGroup Λ] [TopologicalSpace D] [DiscreteTopology D]
    (act : R → ((Functor.const (FundamentalGroupoid C)).obj (AddCommGrpCat.of Λ) ⟶
      (Functor.const (FundamentalGroupoid C)).obj (AddCommGrpCat.of Λ)))
    (label : I → C → D) (hlabel : ∀ j, Continuous (label j)) (b b' : C) :
    (∀ a, (act a).app (FundamentalGroupoid.mk b) = (act a).app (FundamentalGroupoid.mk b')) ∧
      ∀ j, label j b = label j b' := by
  let γ : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b' :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b b')
  refine ⟨fun a ↦ ?_, fun j ↦ ?_⟩
  · let g : AddCommGrpCat.of Λ ⟶ AddCommGrpCat.of Λ := (act a).app (FundamentalGroupoid.mk b)
    let g' : AddCommGrpCat.of Λ ⟶ AddCommGrpCat.of Λ := (act a).app (FundamentalGroupoid.mk b')
    change g = g'
    have hg : g ≫ 𝟙 _ = 𝟙 _ ≫ g' := ((act a).naturality γ).symm
    exact (Category.comp_id g).symm.trans (hg.trans (Category.id_comp g'))
  · exact ((IsLocallyConstant.iff_continuous _).mpr (hlabel j)).apply_eq_of_preconnectedSpace b b'

#print axioms graph_coordinates_injective
#print axioms contMDiffOn_of_graphs
#print axioms isHom_of_markedGraph
#print axioms order_and_labels_eq

end HodgeLean.Foundations.Library.Families.MarkedPeriodGraph
