module

public import HodgeLean.Foundations.Program.G34Native.SingularLocalChainVanishing
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cSurfaceFundamentalClass

@[expose] public section

/-! # Local orientation coefficients of singular surface chains -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

private abbrev integerMultiple {A : Type} [AddCommGroup A] (n : ℤ) (a : A) : A := n • a

/-- On a connected region where a two-chain has a local class, its coefficient
in the complex local generator is determined at one point.
Source: Hatcher, Algebraic Topology, §3.3, Theorem 3.26. -/
theorem surface_two_chain_local_class_of_one_point
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (a : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2)
    (U : Set T) (hU : IsPreconnected U)
    (hc : ∀ x ∈ U, (((relativeChainFunctor ℤ).obj (pointComplementPair x)).sc 2).g.hom
      (((relativeChainProjection ℤ (pointComplementPair x)).f 2).hom a) = 0)
    (x₀ : T) (hx₀ : x₀ ∈ U)
    (h₀ : (((relativeChainFunctor ℤ).obj (pointComplementPair x₀)).sc 2).moduleCatHomologyClass
      ⟨((relativeChainProjection ℤ (pointComplementPair x₀)).f 2).hom a, hc x₀ hx₀⟩ =
        b6m_surfaceLocalClass ℤ x₀) :
    ∀ x (hx : x ∈ U),
      (((relativeChainFunctor ℤ).obj (pointComplementPair x)).sc 2).moduleCatHomologyClass
        ⟨((relativeChainProjection ℤ (pointComplementPair x)).f 2).hom a, hc x hx⟩ =
          b6m_surfaceLocalClass ℤ x := by
  classical
  obtain ⟨w, hw⟩ := b6m_surface_absoluteOrientation ℤ (C := T)
  obtain ⟨c, rfl⟩ := ((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass_surjective w
  let ca : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2 := c.1
  let K (x : T) := (relativeChainFunctor ℤ).obj (pointComplementPair x)
  let az (x : U) : LinearMap.ker ((K x).sc 2).g.hom :=
    ⟨((relativeChainProjection ℤ (pointComplementPair (x : T))).f 2).hom a, hc x x.2⟩
  let F (x : T) := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (.down ℕ) 2).map
    (relativeChainProjection ℤ (pointComplementPair x))
  let cz (x : T) : LinearMap.ker ((K x).sc 2).g.hom := ShortComplex.moduleCatCycleMap (F x) c
  have hcz (x : T) : ((K x).sc 2).moduleCatHomologyClass (cz x) =
      b6m_surfaceLocalClass ℤ x := by
    have hn := ShortComplex.moduleCatHomologyClass_naturality (F x) c
    change (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom _ =
      ((K x).sc 2).moduleCatHomologyClass (cz x) at hn
    exact hn.symm.trans (hw x)
  choose f hf using fun x : U ↦ (b6m_surfaceLocalClass_smul_bijective ℤ (x : T)).2
    (((K x).sc 2).moduleCatHomologyClass (az x))
  have hf (x : U) : integerMultiple (f x) (b6m_surfaceLocalClass ℤ (x : T)) =
      ((K x).sc 2).moduleCatHomologyClass (az x) := by
    exact (int_smul_eq_zsmul
      (RelativeHomology ℤ (pointComplementPair (x : T)) 2).isModule (f x)
      (b6m_surfaceLocalClass ℤ (x : T))).symm.trans (hf x)
  have hdiff (x : U) (n : ℤ) :
      (az x - integerMultiple n (cz x) : LinearMap.ker ((K x).sc 2).g.hom).1 =
        ((relativeChainProjection ℤ (pointComplementPair (x : T))).f 2).hom
          (a - integerMultiple n ca) := by
    change (az x).1 - integerMultiple n (cz x).1 = _
    simp only [integerMultiple, map_sub, map_zsmul]
    rfl
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).2
    intro x
    let d := az x - integerMultiple (f x) (cz x)
    have hd0 : ((K x).sc 2).moduleCatHomologyClass d = 0 := by
      change ((K x).sc 2).moduleCatHomologyClass (az x - integerMultiple (f x) (cz x)) = 0
      simp only [integerMultiple, map_sub, map_zsmul, hcz]
      exact sub_eq_zero.mpr (hf x).symm
    have hcycle : ((K x).sc 2).g.hom
        (((relativeChainProjection ℤ (pointComplementPair (x : T))).f 2).hom
          (a - integerMultiple (f x) ca)) = 0 := by
      rw [← hdiff x (f x)]
      exact d.2
    have hclass : ((K x).sc 2).moduleCatHomologyClass
        ⟨((relativeChainProjection ℤ (pointComplementPair (x : T))).f 2).hom
          (a - integerMultiple (f x) ca), hcycle⟩ = 0 := by
      have he : (⟨((relativeChainProjection ℤ (pointComplementPair (x : T))).f 2).hom
          (a - integerMultiple (f x) ca), hcycle⟩ : LinearMap.ker ((K x).sc 2).g.hom) = d :=
        Subtype.ext (hdiff x (f x)).symm
      rw [he]
      exact hd0
    obtain ⟨W, hW, hxW, hz⟩ :=
      singular_two_chain_class_zero_near_point (a - integerMultiple (f x) ca) x hcycle hclass
    have hn : ∀ᶠ y : U in 𝓝 x, (y : T) ∈ W :=
      continuous_subtype_val.continuousAt.eventually (hW.mem_nhds hxW)
    filter_upwards [hn] with y hy
    have hinj : Function.Injective (fun n : ℤ ↦
        integerMultiple n (b6m_surfaceLocalClass ℤ (y : T))) := by
      intro m n h
      apply (b6m_surfaceLocalClass_smul_bijective ℤ (y : T)).1
      exact (int_smul_eq_zsmul (RelativeHomology ℤ (pointComplementPair (y : T)) 2).isModule
        m _).trans (h.trans (int_smul_eq_zsmul
          (RelativeHomology ℤ (pointComplementPair (y : T)) 2).isModule n _).symm)
    apply hinj
    change integerMultiple (f y) (b6m_surfaceLocalClass ℤ (y : T)) =
      integerMultiple (f x) (b6m_surfaceLocalClass ℤ (y : T))
    rw [hf y]
    have hcy : ((K y).sc 2).g.hom
        (((relativeChainProjection ℤ (pointComplementPair (y : T))).f 2).hom
          (a - integerMultiple (f x) ca)) = 0 := by
      rw [← hdiff y (f x)]
      exact (az y - integerMultiple (f x) (cz y)).2
    have hz' := hz y hy hcy
    have he : ((⟨((relativeChainProjection ℤ (pointComplementPair (y : T))).f 2).hom
        (a - integerMultiple (f x) ca), hcy⟩ : LinearMap.ker ((K y).sc 2).g.hom)) =
        az y - integerMultiple (f x) (cz y) := Subtype.ext (hdiff y (f x)).symm
    rw [he] at hz'
    simp only [integerMultiple, map_sub, map_zsmul, hcz] at hz'
    have heval := sub_eq_zero.mp hz'
    exact heval.trans (congrArg (integerMultiple (f x)) (hcz y))
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hf₀ : f ⟨x₀, hx₀⟩ = 1 := by
    apply (b6m_surfaceLocalClass_smul_bijective ℤ x₀).1
    have h1 : integerMultiple 1 (b6m_surfaceLocalClass ℤ x₀) =
        b6m_surfaceLocalClass ℤ x₀ := one_zsmul _
    exact (int_smul_eq_zsmul (RelativeHomology ℤ (pointComplementPair x₀) 2).isModule
      (f ⟨x₀, hx₀⟩) _).trans ((hf ⟨x₀, hx₀⟩).trans (h₀.trans
        (h1.symm.trans (int_smul_eq_zsmul
          (RelativeHomology ℤ (pointComplementPair x₀) 2).isModule 1 _).symm)))
  intro x hx
  have he := hloc.apply_eq_of_preconnectedSpace (⟨x, hx⟩ : U) ⟨x₀, hx₀⟩
  have hfx : f ⟨x, hx⟩ = 1 := he.trans hf₀
  have h := hf (⟨x, hx⟩ : U)
  simp only [hfx, integerMultiple, one_zsmul] at h
  exact h.symm

end HodgeLean.Foundations.Program.G34Native
