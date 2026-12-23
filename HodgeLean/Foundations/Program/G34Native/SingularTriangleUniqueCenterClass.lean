module

public import HodgeLean.Foundations.Program.G34Native.SingularTriangleUniqueCenter

@[expose] public section

/-! # Local triangle classes without global injectivity -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A triangle with a unique central fibre carries the same standard local
class as the domain triangle, even if other boundary points are identified.
Source: Hatcher, Algebraic Topology, §§2.1, 3.3, functoriality of local classes. -/
theorem singularTriangle_unique_center_class {X : Type} [TopologicalSpace X]
    (σ : C(StdSimplex ℝ (Fin 3), X)) (b : StdSimplex ℝ (Fin 3))
    (hb : ∀ i, b.weights i = 1 / 3) (hσ : ∀ a, σ a = σ b → a = b) :
    let hc := singularTriangle_unique_center_cycle σ b
      (by intro i; rw [hb]; norm_num) hσ
    (((relativeChainFunctor ℤ).obj (pointComplementPair (σ b))).sc 2).moduleCatHomologyClass
      ⟨((relativeChainProjection ℤ (pointComplementPair (σ b))).f 2).hom
        (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ)), hc⟩ =
      relativeHomologyMap ℤ 2
        (hga_complexLinePairIso.hom ≫
          hga_triangleExtension_pairMap (ContinuousMap.id _) Function.injective_id b hb ≫
          singularTriangleCenterPairMap σ b hσ)
        (standardComplexLocalClass ℤ 1) := by
  intro hc
  let P := pointComplementPair b
  let Q := pointComplementPair (σ b)
  let e : C(StdSimplex ℝ (Fin 3), StdSimplex ℝ (Fin 3)) := ContinuousMap.id _
  let a := Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex e)
  let f := singularTriangleCenterPairMap σ b hσ
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (.down ℕ) 2).map
    ((relativeChainFunctor ℤ).map f)
  have hc₀ := singularTriangle_unique_center_cycle e b
    (by intro i; rw [hb]; norm_num) (fun a h ↦ h)
  let z : LinearMap.ker (((relativeChainFunctor ℤ).obj P).sc 2).g.hom :=
    ⟨((relativeChainProjection ℤ P).f 2).hom a, hc₀⟩
  have hnat := TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) f
  have hm : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
      (TopPair.Hom.fst f)).f 2).hom a =
      Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ) := by
    change hg8_chainMap σ 2 a = _
    rw [Simplicial.chainOfSimplex_map]
    rfl
  have hz : ShortComplex.moduleCatCycleMap F z =
      (⟨((relativeChainProjection ℤ Q).f 2).hom
        (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ)), hc⟩ :
        LinearMap.ker (((relativeChainFunctor ℤ).obj Q).sc 2).g.hom) := by
    apply Subtype.ext
    have h := congrArg (fun m ↦ (m.f 2).hom a) hnat
    change (((relativeChainFunctor ℤ).map f).f 2).hom
        (((relativeChainProjection ℤ P).f 2).hom a) =
      ((relativeChainProjection ℤ Q).f 2).hom _ at h
    exact h.trans (congrArg ((relativeChainProjection ℤ Q).f 2).hom hm)
  have hn := ShortComplex.moduleCatHomologyClass_naturality F z
  change relativeHomologyMap ℤ 2 f _ = _ at hn
  rw [hz] at hn
  rw [← hn]
  have hid := hga_triangle_localClass e Function.injective_id b hb
  change (((relativeChainFunctor ℤ).obj P).sc 2).moduleCatHomologyClass z = _ at hid
  rw [hid]
  simp only [relativeHomologyMap_comp, LinearMap.comp_apply]
  rfl

end HodgeLean.Foundations.Program.G34Native
