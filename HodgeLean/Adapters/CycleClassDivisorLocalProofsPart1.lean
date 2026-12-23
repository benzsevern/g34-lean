module

public import HodgeLean.Adapters.CycleClassDivisorLocalDefs

@[expose] public section

/-! # Local orientation product obligations
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Adapters

open CategoryTheory.Limits AlgebraicTopology.Simplicial HodgeLean.Foundations.Singular

private theorem ccm17_absolute_pullback {P Q : TopPair.{0}} (f : P ⟶ Q)
    (n : ℕ) (u : RelativeCochain ℚ Q n) :
    relativeCochainToAbsolute ℚ P n
      (u.comp (((relativeChainFunctor ℚ).map f).f n).hom) =
    cochainMap ℚ (TopCat.toSSet.map (TopPair.Hom.fst f)) n
      (relativeCochainToAbsolute ℚ Q n u) := by
  ext c
  exact congrArg u (ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)) c)

private theorem ccm17_relativeCupLift_pullback (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (S : Set Z)ᶜ) p)
    (v : RelativeCochain ℚ (TopPair.ofSubset (T : Set Z)ᶜ) q) :
    cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom f)) (p + q)
      (ccm13_relativeCupLift Z S T p q u v) =
    ccm13_relativeCupLift Y (S.preimage f.continuous) (T.preimage f.continuous) p q
      (u.comp (((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f S)).f p).hom)
      (v.comp (((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f T)).f q).hom) := by
  unfold ccm13_relativeCupLift
  rw [ccm17_absolute_pullback, ccm17_absolute_pullback]
  exact cupCochain_naturality Z (TopCat.ofHom f) p q _ _

private def ccm17_smallMap (Y Z : TopCat.{0}) (f : C(Y, Z)) (S T : Closeds Z) :
    (coverSmallSingularSubcomplex Y
      (ccm13_complementFamily Y (S.preimage f.continuous) (T.preimage f.continuous)) : SSet) ⟶
    (coverSmallSingularSubcomplex Z (ccm13_complementFamily Z S T) : SSet) := by
  apply SSet.Subcomplex.lift
    ((coverSmallSingularSubcomplex Y
      (ccm13_complementFamily Y (S.preimage f.continuous) (T.preimage f.continuous))).ι ≫
      TopCat.toSSet.map (TopCat.ofHom f))
  intro n σ hσ
  obtain ⟨σ, rfl⟩ := hσ
  obtain ⟨b, τ, hτ⟩ := (mem_coverSmallSingularSubcomplex_iff_exists_preimage Y _ σ.1).mp σ.2
  let j : TopCat.of (ccm13_complementFamily Y
      (S.preimage f.continuous) (T.preimage f.continuous) b) ⟶
      TopCat.of (ccm13_complementFamily Z S T b) :=
    TopCat.ofHom ⟨fun x => ⟨f x.1, by cases b <;> exact x.2⟩, by fun_prop⟩
  apply (mem_coverSmallSingularSubcomplex_iff_exists_preimage Z _ _).mpr
  refine ⟨b, (TopCat.toSSet.map j).app n τ, ?_⟩
  change (TopCat.toSSet.map j ≫ TopCat.toSSet.map
      (topologicalSubsetInclusion Z (ccm13_complementFamily Z S T b))).app n τ =
    (TopCat.toSSet.map (TopCat.ofHom f)).app n σ.1
  rw [← Functor.map_comp]
  have hj : j ≫ topologicalSubsetInclusion Z (ccm13_complementFamily Z S T b) =
      topologicalSubsetInclusion Y (ccm13_complementFamily Y
        (S.preimage f.continuous) (T.preimage f.continuous) b) ≫ TopCat.ofHom f := rfl
  rw [hj, Functor.map_comp]
  exact congrArg ((TopCat.toSSet.map (TopCat.ofHom f)).app n) hτ

private theorem ccm17_smallMap_inclusion (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) :
    SSet.chainComplexMap (ccm17_smallMap Y Z f S T) (ModuleCat.of ℚ ℚ) ≫
      ccm14_smallInclusion Z S T =
    ccm14_smallInclusion Y (S.preimage f.continuous) (T.preimage f.continuous) ≫
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℚ ℚ) := by
  change SSet.chainComplexMap _ _ ≫ SSet.chainComplexMap _ _ =
    SSet.chainComplexMap _ _ ≫ SSet.chainComplexMap _ _
  simp only [SSet.chainComplexMap, ← Functor.map_comp]
  rfl

def CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) :
    ccm14_smallRelativeComplex Y (S.preimage f.continuous) (T.preimage f.continuous) ⟶
      ccm14_smallRelativeComplex Z S T :=
  CategoryTheory.Limits.cokernel.desc _
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℚ ℚ) ≫
      ccm14_smallProjection Z S T) (by
    rw [← Category.assoc, ← ccm17_smallMap_inclusion, Category.assoc]
    change _ ≫ (ccm14_smallInclusion Z S T ≫ CategoryTheory.Limits.cokernel.π _) = 0
    rw [CategoryTheory.Limits.cokernel.condition, comp_zero])

private theorem ccm17_smallRelativeMap_projection (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) :
    ccm14_smallProjection Y (S.preimage f.continuous) (T.preimage f.continuous) ≫
      CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T =
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℚ ℚ) ≫
      ccm14_smallProjection Z S T := CategoryTheory.Limits.cokernel.π_desc _ _ _

private theorem ccm17_comparison_naturality (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) :
    CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T ≫ ccm14_relativeComparison Z S T =
    ccm14_relativeComparison Y (S.preimage f.continuous) (T.preimage f.continuous) ≫
      (relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f (S ⊓ T)) := by
  letI : Epi (ccm14_smallProjection Y (S.preimage f.continuous)
      (T.preimage f.continuous)) := by
    unfold ccm14_smallProjection
    infer_instance
  apply (cancel_epi (ccm14_smallProjection Y (S.preimage f.continuous)
    (T.preimage f.continuous))).mp
  rw [← Category.assoc, ccm17_smallRelativeMap_projection, Category.assoc]
  change _ ≫ (cokernel.π _ ≫ cokernel.desc _ _ _) =
    cokernel.π _ ≫ cokernel.desc _ _ _ ≫ _
  rw [cokernel.π_desc, ← Category.assoc, cokernel.π_desc]
  exact (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ)
    (ccm17_preimagePair Y Z f (S ⊓ T))).symm

theorem CycleClassDivisorLocalProofsPart1.ccm17_smallCup_pullback (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (S : Set Z)ᶜ) p)
    (v : RelativeCochain ℚ (TopPair.ofSubset (T : Set Z)ᶜ) q) :
    (ccm14_smallRelativeCup Z S T p q u v).comp
      ((CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T).f (p + q)).hom =
    ccm14_smallRelativeCup Y (S.preimage f.continuous) (T.preimage f.continuous) p q
      (u.comp (((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f S)).f p).hom)
      (v.comp (((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f T)).f q).hom) := by
  apply ModuleCat.hom_ext_iff.mp
  apply Cofork.IsColimit.hom_ext (ccm14_projectionIsCokernel Y
    (S.preimage f.continuous) (T.preimage f.continuous) (p + q))
  apply ModuleCat.hom_ext
  change ((ccm14_smallRelativeCup Z S T p q u v).comp
    ((CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T).f (p + q)).hom).comp
      ((ccm14_smallProjection Y (S.preimage f.continuous)
        (T.preimage f.continuous)).f (p + q)).hom =
    (ccm14_smallRelativeCup Y (S.preimage f.continuous) (T.preimage f.continuous) p q
      (u.comp (((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f S)).f p).hom)
      (v.comp (((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f T)).f q).hom)).comp
      ((ccm14_smallProjection Y (S.preimage f.continuous)
        (T.preimage f.continuous)).f (p + q)).hom
  rw [ccm15_smallCup_projection]
  ext c
  have h := ConcreteCategory.congr_hom (congrArg (fun g => g.f (p + q))
    (ccm17_smallRelativeMap_projection Y Z f S T)) c
  change ((CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T).f (p + q)).hom
    (((ccm14_smallProjection Y (S.preimage f.continuous)
      (T.preimage f.continuous)).f (p + q)).hom c) =
    ((ccm14_smallProjection Z S T).f (p + q)).hom
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of ℚ ℚ)).f (p + q) c) at h
  simp only [LinearMap.comp_apply]
  rw [h]
  exact (LinearMap.congr_fun (ccm15_smallCup_projection Z S T p q u v) _).trans
    (LinearMap.congr_fun (ccm17_relativeCupLift_pullback Y Z f S T p q u v) c)

def CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso K n)).toLinearEquiv.symm

def CycleClassDivisorLocalProofsPart1.ccm17_dualClass (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv K n).toLinearMap.comp (K.sc n).linearDual.moduleCatHomologyClass

theorem CycleClassDivisorLocalProofsPart1.ccm17_dualClass_naturality
    {K L : ChainComplex (ModuleCat ℚ) ℕ} (f : K ⟶ L) (n : ℕ)
    (u : LinearMap.ker (L.sc n).linearDual.g.hom) :
    HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass L n u) =
      CycleClassDivisorLocalProofsPart1.ccm17_dualClass K n (ShortComplex.moduleCatCycleMap
        (ShortComplex.linearDualMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map f)) u) := by
  apply (CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv K n).symm.injective
  have h := congrArg (ShortComplex.homologyFunctor (ModuleCat ℚ)).map
    (HomologicalComplex.linearDualCochainComplexScIso_naturality f n)
  rw [Functor.map_comp, Functor.map_comp] at h
  have hh := ConcreteCategory.congr_hom h (CycleClassDivisorLocalProofsPart1.ccm17_dualClass L n u)
  change (CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv K n).symm
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass L n u)) =
    (ShortComplex.homologyMap (ShortComplex.linearDualMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map f))).hom
      ((CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv L n).symm
      (CycleClassDivisorLocalProofsPart1.ccm17_dualClass L n u)) at hh
  rw [hh]
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_dualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact ShortComplex.moduleCatHomologyClass_naturality _ u

theorem CycleClassDivisorLocalProofsPart1.ccm17_relativeCup_class (Y : TopCat.{0}) (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom) :
    ccm15_relativeCup Y S T p q
      (CycleClassDivisorLocalProofsPart1.ccm17_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
      (CycleClassDivisorLocalProofsPart1.ccm17_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v) =
    ccm15_dualTransport Y S T S.isClosed T.isClosed (p + q)
      ((ccm15_smallDual Y S T (p + q)).moduleCatHomologyClass
        (ccm15_cycleCup Y S T p q u v)) := by
  change ccm15_dualTransport Y S T S.isClosed T.isClosed (p + q)
    ((ccm15_smallDual Y S T (p + q)).moduleCatHomologyIso.inv.hom
      (ccm15_quotientCup Y S T p q
        ((ccm15_relativeDual Y S p).moduleCatHomologyIso.hom.hom
          ((CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv _ p).symm (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ p u)))
        ((ccm15_relativeDual Y T q).moduleCatHomologyIso.hom.hom
          ((CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv _ q).symm (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ q v))))) = _
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_dualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  have hu := ConcreteCategory.congr_hom
    (ccm15_relativeDual Y S p).moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk u)
  have hv := ConcreteCategory.congr_hom
    (ccm15_relativeDual Y T q).moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk v)
  change (ccm15_relativeDual Y S p).moduleCatHomologyIso.hom.hom
    ((ccm15_relativeDual Y S p).moduleCatHomologyClass u) = Submodule.Quotient.mk u at hu
  change (ccm15_relativeDual Y T q).moduleCatHomologyIso.hom.hom
    ((ccm15_relativeDual Y T q).moduleCatHomologyClass v) = Submodule.Quotient.mk v at hv
  rw [hu, hv]
  rfl

private theorem ccm17_comparison_transport (Y : TopCat.{0}) (S T : Closeds Y)
    (n : ℕ) (w : (ccm15_smallDual Y S T n).homology) :
    HomologicalComplex.homologyMap
      (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y S T)) n
      (ccm15_dualTransport Y S T S.isClosed T.isClosed n w) =
    CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv (ccm14_smallRelativeComplex Y S T) n w := by
  letI := ccm15_dualComparison_quasiIso_aux Y S T S.isClosed T.isClosed
  exact (asIso (HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y S T)) n)).toLinearEquiv.apply_symm_apply _

attribute [local implicit_reducible] ShortComplex.moduleCatMk

private theorem ccm17_dualClass_evaluation
    (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ)
    (u : LinearMap.ker (K.sc n).f.hom.dualMap)
    (z : LinearMap.ker (K.sc n).g.hom) :
    K.linearDualHomologyEquiv n (CycleClassDivisorLocalProofsPart1.ccm17_dualClass K n u)
      ((K.sc n).moduleCatHomologyClass z) = (u.1 : Module.Dual ℚ (K.X n)) z.1 := by
  change (K.sc n).linearDualHomologyEquiv
    ((CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv K n).symm (CycleClassDivisorLocalProofsPart1.ccm17_dualClass K n u)) _ = _
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_dualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact ShortComplex.linearDualHomologyEquiv_class_apply_class (K.sc n) u z

private theorem ccm17_relativeCup_evaluation (Y : TopCat.{0})
    (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (z : LinearMap.ker ((ccm14_smallRelativeComplex Y S T).sc (p + q)).g.hom) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + q)
      (ccm15_relativeCup Y S T p q
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v))
      (HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) (p + q)
        (((ccm14_smallRelativeComplex Y S T).sc (p + q)).moduleCatHomologyClass z)) =
      ccm14_smallRelativeCup Y S T p q u.1 v.1 z.1 := by
  rw [CycleClassDivisorLocalProofsPart1.ccm17_relativeCup_class]
  change ((relativeChainFunctor ℚ).obj _).linearDualHomologyEquiv (p + q) _ _ = _
  refine (HomologicalComplex.linearDualHomologyEquiv_naturality
    (ccm14_relativeComparison Y S T) (p + q) _ _).symm.trans ?_
  rw [ccm17_comparison_transport]
  exact ccm17_dualClass_evaluation _ _ (ccm15_cycleCup Y S T p q u v) z

theorem CycleClassDivisorLocalProofsPart1.ccm17_relativeCup_evaluation_lift (Y : TopCat.{0})
    (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (z : LinearMap.ker ((ccm14_smallRelativeComplex Y S T).sc (p + q)).g.hom)
    (c : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X (p + q))
    (hc : ((ccm14_smallProjection Y S T).f (p + q)).hom c = z.1) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + q)
      (ccm15_relativeCup Y S T p q
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v))
      (HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) (p + q)
        (((ccm14_smallRelativeComplex Y S T).sc (p + q)).moduleCatHomologyClass z)) =
      ccm13_relativeCupLift Y S T p q u.1 v.1 c := by
  rw [ccm17_relativeCup_evaluation, ← hc]
  exact LinearMap.congr_fun (ccm15_smallCup_projection Y S T p q u.1 v.1) c

open scoped Simplicial in
private theorem ccm17_relativeCupLift_sum (Y : TopCat.{0})
    (S T : Set Y) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset Sᶜ) p)
    (v : RelativeCochain ℚ (TopPair.ofSubset Tᶜ) q)
    {ι : Type} (s : Finset ι) (a : ι → ℚ)
    (σ : ι → (TopCat.toSSet.obj Y) _⦋p + q⦌) :
    ccm13_relativeCupLift Y S T p q u v
      (∑ i ∈ s, a i • chainOfSimplex ℚ (σ i)) =
    ∑ i ∈ s, a i *
      (relativeCochainToAbsolute ℚ (TopPair.ofSubset Sᶜ) p u
        (chainOfSimplex ℚ (frontFace (TopCat.toSSet.obj Y) (p := p) (q := q) (σ i))) *
      relativeCochainToAbsolute ℚ (TopPair.ofSubset Tᶜ) q v
        (chainOfSimplex ℚ (backFace (TopCat.toSSet.obj Y) (p := p) (q := q) (σ i)))) := by
  simp only [map_sum, map_smul, ccm13_relativeCupLift,
    cupCochain_apply_simplex, smul_eq_mul]
  rfl

private theorem ccm17_smallCycle_representative (Y : TopCat.{0})
    (S T : Closeds Y) (n : ℕ)
    (h : RelativeHomology ℚ (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) n) :
    ∃ z : LinearMap.ker ((ccm14_smallRelativeComplex Y S T).sc n).g.hom,
      HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) n
        (((ccm14_smallRelativeComplex Y S T).sc n).moduleCatHomologyClass z) = h := by
  letI := ccm14_relativeComparison_quasiIso Y S T S.isClosed T.isClosed
  obtain ⟨w, hw⟩ := (asIso (HomologicalComplex.homologyMap
    (ccm14_relativeComparison Y S T) n)).toLinearEquiv.surjective h
  obtain ⟨z, rfl⟩ := ((ccm14_smallRelativeComplex Y S T).sc n).moduleCatHomologyClass_surjective w
  exact ⟨z, hw⟩

private theorem ccm17_smallCycle_lift (Y : TopCat.{0})
    (S T : Closeds Y) (n : ℕ)
    (z : LinearMap.ker ((ccm14_smallRelativeComplex Y S T).sc n).g.hom) :
    ∃ c : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n,
      ((ccm14_smallProjection Y S T).f n).hom c = z.1 := by
  letI : Epi (ccm14_smallProjection Y S T) := by
    unfold ccm14_smallProjection
    infer_instance
  exact (ModuleCat.epi_iff_surjective ((ccm14_smallProjection Y S T).f n)).mp
    inferInstance z.1

theorem CycleClassDivisorLocalProofsPart1.ccm17_transport_cycle_naturality (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) (n : ℕ)
    (w : LinearMap.ker (ccm15_smallDual Z S T n).g.hom) :
    relativeCohomologyMap ℚ n (ccm17_preimagePair Y Z f (S ⊓ T))
      (ccm15_dualTransport Z S T S.isClosed T.isClosed n
        ((ccm15_smallDual Z S T n).moduleCatHomologyClass w)) =
    ccm15_dualTransport Y (S.preimage f.continuous) (T.preimage f.continuous)
      (S.preimage f.continuous).isClosed (T.preimage f.continuous).isClosed n
      ((ccm15_smallDual Y (S.preimage f.continuous) (T.preimage f.continuous) n).moduleCatHomologyClass
        (ShortComplex.moduleCatCycleMap (ShortComplex.linearDualMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map
            (CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T))) w)) := by
  letI := ccm15_dualComparison_quasiIso_aux Y
    (S.preimage f.continuous) (T.preimage f.continuous)
    (S.preimage f.continuous).isClosed (T.preimage f.continuous).isClosed
  apply (asIso (HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y
      (S.preimage f.continuous) (T.preimage f.continuous))) n)).toLinearEquiv.injective
  have h := congrArg (fun g => HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap g) n) (ccm17_comparison_naturality Y Z f S T)
  simp only [HomologicalComplex.linearDualMap_comp, HomologicalComplex.homologyMap_comp] at h
  have hh := ConcreteCategory.congr_hom h
    (ccm15_dualTransport Z S T S.isClosed T.isClosed n
      ((ccm15_smallDual Z S T n).moduleCatHomologyClass w))
  change HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T)) n
    (HomologicalComplex.homologyMap
      (HomologicalComplex.linearDualMap (ccm14_relativeComparison Z S T)) n
      (ccm15_dualTransport Z S T S.isClosed T.isClosed n
        ((ccm15_smallDual Z S T n).moduleCatHomologyClass w))) = _ at hh
  change HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y
      (S.preimage f.continuous) (T.preimage f.continuous))) n _ = _
  refine hh.symm.trans ?_
  change HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T)) n
      (HomologicalComplex.homologyMap
        (HomologicalComplex.linearDualMap (ccm14_relativeComparison Z S T)) n _) =
    HomologicalComplex.homologyMap
      (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y
        (S.preimage f.continuous) (T.preimage f.continuous))) n _
  rw [ccm17_comparison_transport, ccm17_comparison_transport]
  exact CycleClassDivisorLocalProofsPart1.ccm17_dualClass_naturality (CycleClassDivisorLocalProofsPart1.ccm17_smallRelativeMap Y Z f S T) n w

theorem CycleClassDivisorLocalProofsPart1.ccm17_head_tail_zero (q : ℕ) (z : Fin (q + 1) → ℂ) :
    ccm17_head q z = 0 ∧ ccm17_tail q z = 0 ↔ z = 0 := by
  constructor
  · rintro ⟨hh, ht⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrFun hh 0
    · exact congrFun ht j
  · rintro rfl
    exact ⟨rfl, rfl⟩

def CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso (q : ℕ) :
    TopPair.ofSubset (X := TopCat.of (Fin (q + 1) → ℂ))
      ((ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q) ⊓
        ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q) :
          Closeds (Fin (q + 1) → ℂ)) : Set (Fin (q + 1) → ℂ))ᶜ ≅
      puncturedPair ℂ (q + 1) :=
  TopPair.isoOfSubset (Homeomorph.refl _) (fun z => not_congr (CycleClassDivisorLocalProofsPart1.ccm17_head_tail_zero q z).symm)

theorem CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso_hom (q : ℕ) :
    (CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso q).hom = ccm17_intersectionPair q := by
  rfl

private theorem ccm17_pointCoclass_ext (c : ℕ)
    (u v : RelativeCohomology ℚ (puncturedPair ℂ c) (2 * c))
    (h : relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (2 * c) u
        (standardComplexLocalClass ℚ c) =
      relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (2 * c) v
        (standardComplexLocalClass ℚ c)) : u = v := by
  apply (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (2 * c)).injective
  apply LinearMap.ext_on (s := {standardComplexLocalClass ℚ c})
    (span_standardComplexLocalClass_eq_top_for_chart c)
  rintro _ rfl
  exact h

/-- Pairing with the fixed real generator is evaluation on its actual affine
simplex, before the relative chain projection. -/
private theorem ccm17_standardLocalClass_evaluation (d : ℕ)
    (u : (RelativeCochainComplex ℚ (puncturedPair ℝ d)).cycles d) :
    relativeCohomologyEquivDualHomology ℚ (puncturedPair ℝ d) d
      ((RelativeCochainComplex ℚ (puncturedPair ℝ d)).homologyπ d u)
      (standardLocalClass ℚ d) =
    relativeCochainToAbsolute ℚ (puncturedPair ℝ d) d
      ((RelativeCochainComplex ℚ (puncturedPair ℝ d)).iCycles d u)
      (chainOfSimplex ℚ (standardSingularSimplex d)) := by
  change (standardLocalRelativeChainComplex ℚ d).linearDualHomologyEquiv d
    ((RelativeCochainComplex ℚ (puncturedPair ℝ d)).homologyπ d u)
    ((standardLocalRelativeChainComplex ℚ d).homologyπ d
      ((standardLocalCycle ℚ d) 1)) = _
  rw [linearDualHomologyEquiv_homologyπ_homologyπ]
  change (show Module.Dual ℚ ((standardLocalRelativeChainComplex ℚ d).X d) from
    (RelativeCochainComplex ℚ (puncturedPair ℝ d)).iCycles d u)
    ((standardLocalCycle ℚ d ≫
    (standardLocalRelativeChainComplex ℚ d).iCycles d) 1) = _
  rw [standardLocalCycle_inclusion]
  rfl

#print axioms ccm17_standardLocalClass_evaluation

/-- The complex orientation pairing is evaluation after pulling the cocycle
back to the fixed real affine simplex in consecutive real and imaginary coordinates. -/
private theorem ccm17_standardComplexLocalClassMul_evaluation (c : ℕ)
    (u : (RelativeCochainComplex ℚ (puncturedPair ℂ c)).cycles (c * 2)) :
    relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (c * 2)
      ((RelativeCochainComplex ℚ (puncturedPair ℂ c)).homologyπ (c * 2) u)
      (standardComplexLocalClassMul c) =
    relativeCochainToAbsolute ℚ (puncturedPair ℝ (c * 2)) (c * 2)
      ((relativeCochainComplexMap ℚ (standardComplexRealPairIso c).inv).f (c * 2)
        ((RelativeCochainComplex ℚ (puncturedPair ℂ c)).iCycles (c * 2) u))
      (chainOfSimplex ℚ (standardSingularSimplex (c * 2))) := by
  let f := relativeCochainComplexMap ℚ (standardComplexRealPairIso c).inv
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality f (c * 2)) u
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i f (c * 2)) u
  simp only [ConcreteCategory.comp_apply] at hπ hi
  change relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (c * 2)
    ((RelativeCochainComplex ℚ (puncturedPair ℂ c)).homologyπ (c * 2) u)
    (relativeHomologyMap ℚ (c * 2) (standardComplexRealPairIso c).inv
      (standardLocalClass ℚ (c * 2))) = _
  rw [← relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  change relativeCohomologyEquivDualHomology ℚ (puncturedPair ℝ (c * 2)) (c * 2)
    (HomologicalComplex.homologyMap f (c * 2)
      ((RelativeCochainComplex ℚ (puncturedPair ℂ c)).homologyπ (c * 2) u)) _ = _
  rw [hπ, ccm17_standardLocalClass_evaluation, hi]

#print axioms ccm17_standardComplexLocalClassMul_evaluation

private theorem ccm17_normalizedPointCoclass_evaluation (c : ℕ) :
    relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (2 * c)
      (normalizedPointCoclass c) (standardComplexLocalClass ℚ c) = 1 := by
  change (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (2 * c))
    ((relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (2 * c)).symm
      (normalizedDual (standardComplexLocalClass ℚ c) _)) _ = _
  rw [LinearEquiv.apply_symm_apply]
  exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℚ
    (standardComplexLocalClass_ne_zero_for_chart c))

theorem CycleClassDivisorLocalProofsPart1.ccm17_pairing_degree_cast {P : TopPair.{0}} {m n : ℕ}
    (h : m = n) (u : RelativeCohomology ℚ P n) (z : RelativeHomology ℚ P m) :
    relativeCohomologyEquivDualHomology ℚ P m (h.symm ▸ u) z =
      relativeCohomologyEquivDualHomology ℚ P n u (h ▸ z) := by
  subst n
  rfl

#print axioms CycleClassDivisorLocalProofsPart1.ccm17_pairing_degree_cast

/-- Choose a representative of the fixed normalized complex coclass, retaining
its value on the fixed affine simplex after transport to real coordinates. -/
private theorem ccm17_normalizedPointCoclass_representative (c : ℕ) :
    ∃ u : (RelativeCochainComplex ℚ (puncturedPair ℂ c)).cycles (c * 2),
      (RelativeCochainComplex ℚ (puncturedPair ℂ c)).homologyπ (c * 2) u =
        (Nat.mul_comm c 2).symm ▸ normalizedPointCoclass c ∧
      relativeCochainToAbsolute ℚ (puncturedPair ℝ (c * 2)) (c * 2)
        ((relativeCochainComplexMap ℚ (standardComplexRealPairIso c).inv).f (c * 2)
          ((RelativeCochainComplex ℚ (puncturedPair ℂ c)).iCycles (c * 2) u))
        (chainOfSimplex ℚ (standardSingularSimplex (c * 2))) = 1 := by
  obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective
    ((RelativeCochainComplex ℚ (puncturedPair ℂ c)).homologyπ (c * 2))).mp
    inferInstance ((Nat.mul_comm c 2).symm ▸ normalizedPointCoclass c)
  refine ⟨u, hu, ?_⟩
  rw [← ccm17_standardComplexLocalClassMul_evaluation, hu, CycleClassDivisorLocalProofsPart1.ccm17_pairing_degree_cast]
  exact ccm17_normalizedPointCoclass_evaluation c

#print axioms ccm17_normalizedPointCoclass_representative

/-- Evaluation of the normalized coclass recovers the coefficient of the fixed
complex local homology generator. -/
private theorem ccm17_pointHomology_eq_evaluation_smul (c : ℕ)
    (z : RelativeHomology ℚ (puncturedPair ℂ c) (2 * c)) :
    z = (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ c) (2 * c)
      (normalizedPointCoclass c) z) • standardComplexLocalClass ℚ c := by
  have hz : z ∈ Submodule.span ℚ {standardComplexLocalClass ℚ c} := by
    rw [span_standardComplexLocalClass_eq_top_for_chart]
    exact Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_smul, ccm17_normalizedPointCoclass_evaluation, smul_eq_mul, mul_one]

#print axioms ccm17_pointHomology_eq_evaluation_smul

theorem CycleClassDivisorLocalProofsPart1.ccm17_eq_normalized_pullback {P : TopPair.{0}} (c : ℕ)
    (e : P ≅ puncturedPair ℂ c) (u : RelativeCohomology ℚ P (2 * c))
    (h : relativeCohomologyEquivDualHomology ℚ P (2 * c) u
      (relativeHomologyMap ℚ (2 * c) e.inv (standardComplexLocalClass ℚ c)) = 1) :
    u = relativeCohomologyMap ℚ (2 * c) e.hom (normalizedPointCoclass c) := by
  have hu : relativeCohomologyMap ℚ (2 * c) e.inv u = normalizedPointCoclass c := by
    apply ccm17_pointCoclass_ext
    rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap,
      ccm17_normalizedPointCoclass_evaluation]
    exact h
  have hh := congrArg (relativeCohomologyMap ℚ (2 * c) e.hom) hu
  change ((relativeCohomologyMap ℚ (2 * c) e.hom).comp
    (relativeCohomologyMap ℚ (2 * c) e.inv)) u = _ at hh
  rw [← relativeCohomologyMap_comp, e.hom_inv_id, relativeCohomologyMap_id] at hh
  exact hh

private theorem ccm17_normalClass_comp (Y Z : TopCat.{0}) (c : ℕ)
    (f : C(Y, Z)) (g : C(Z, Fin c → ℂ)) :
    ccm17_normalClass Y c (g.comp f) =
      relativeCohomologyMap ℚ (2 * c)
        (ccm17_preimagePair Y Z f (ccm17_zeroSupport Z c g))
        (ccm17_normalClass Z c g) := by
  unfold ccm17_normalClass
  change _ = ((relativeCohomologyMap ℚ (2 * c)
    (ccm17_preimagePair Y Z f (ccm17_zeroSupport Z c g))).comp
    (relativeCohomologyMap ℚ (2 * c) (ccm17_normalPair Z c g)))
      (normalizedPointCoclass c)
  rw [← relativeCohomologyMap_comp]
  rfl

open Convexity in
/-- An affine simplex with an omitted vertex misses the origin, even when the
vertex map repeats vertices. -/
theorem CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero {m d : ℕ}
    (f : Fin (m + 1) → Fin (d + 1)) (j : Fin (d + 1))
    (hj : ∀ i, f i ≠ j) (t : StdSimplex ℝ (Fin (m + 1))) :
    standardAffineSimplex d (StdSimplex.map f t) ≠ 0 := by
  apply standardAffineSimplex_ne_zero_of_coord_zero d _ j
  rw [StdSimplex.weights_map_apply]
  exact Finset.sum_eq_zero fun i hi => False.elim (hj i (Finset.mem_filter.mp hi).2)

#print axioms CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero

open scoped Simplicial in
open Convexity in
/-- The affine singular simplex obtained from an arbitrary map of vertices. -/
private def ccm17_affineReparam {m d : ℕ} (f : Fin (m + 1) → Fin (d + 1)) :
    (TopCat.toSSet.obj (TopCat.of (Fin d → ℝ))) _⦋m⦌ :=
  ((TopCat.of (Fin d → ℝ)).toSSetObjEquiv _).symm
    ⟨fun t => standardAffineSimplex d (StdSimplex.map f t), by fun_prop⟩

/-- Relative cochains vanish on affine simplices with an omitted vertex.
This uses support, so no normalization condition on degenerate cochains is needed. -/
private theorem ccm17_affineReparam_evaluation_zero {m d : ℕ}
    (f : Fin (m + 1) → Fin (d + 1)) (j : Fin (d + 1)) (hj : ∀ i, f i ≠ j)
    (u : RelativeCochain ℚ (puncturedPair ℝ d) m) :
    relativeCochainToAbsolute ℚ (puncturedPair ℝ d) m u
      (chainOfSimplex ℚ (ccm17_affineReparam f)) = 0 := by
  let τ := ((puncturedPair ℝ d).snd.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
    ⟨fun t => ⟨standardAffineSimplex d (Convexity.StdSimplex.map f t),
      CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero f j hj t⟩, by fun_prop⟩
  have hτ : (TopCat.toSSet.map (puncturedPair ℝ d).map).app _ τ =
      ccm17_affineReparam f := by
    apply ((puncturedPair ℝ d).fst.toSSetObjEquiv _).injective
    rfl
  have h := LinearMap.congr_fun
    (cochainMap_relativeCochainToAbsolute_eq_zero ℚ (puncturedPair ℝ d) m u)
    (chainOfSimplex ℚ τ)
  simpa only [cochainMap_apply, chainOfSimplex_map, hτ, LinearMap.zero_apply] using h

#print axioms ccm17_affineReparam_evaluation_zero

/-- A `(2,n)` shuffle is specified by the positions of its two left steps. -/
abbrev CycleClassDivisorLocalProofsPart1.ccm17_Shuffle (n : ℕ) :=
  {ab : Fin (n + 2) × Fin (n + 2) // ab.1 < ab.2}

def CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (i : Fin (2 + n + 1)) : Fin 3 :=
  ⟨(if s.1.1.val < i.val then 1 else 0) + (if s.1.2.val < i.val then 1 else 0), by
    split_ifs <;> omega⟩

def CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (i : Fin (2 + n + 1)) : Fin (n + 1) :=
  ⟨i.val - (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s i).val, by
    have ha := s.1.1.isLt
    have hb := s.1.2.isLt
    have hab : s.1.1.val < s.1.2.val := s.2
    have hi := i.isLt
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft]
    split_ifs <;> omega⟩

def CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle (n : ℕ) : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩

/-- Any shuffle other than the ordered one omits the last left vertex on its
front two-face. -/
private theorem ccm17_shuffleLeft_front_omit {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s ≠ CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n) (i : Fin 3) :
    CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s ⟨i.val, by omega⟩ ≠ Fin.last 2 := by
  have hab : s.1.1.val < s.1.2.val := s.2
  have hb : 1 < s.1.2.val := by
    by_contra h
    have ha0 : s.1.1 = ⟨0, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
    have hb1 : s.1.2 = ⟨1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
    apply hs
    apply Subtype.ext
    exact Prod.ext ha0 hb1
  intro he
  have hv := congrArg Fin.val he
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, Fin.val_last] at hv
  split_ifs at hv <;> omega

#print axioms ccm17_shuffleLeft_front_omit

open scoped Simplicial in
open Convexity in
/-- The affine product simplex for the lattice path of a shuffle. -/
def CycleClassDivisorLocalProofsPart1.ccm17_shuffleSimplex {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) :
    (TopCat.toSSet.obj (TopCat.of ((Fin 2 → ℝ) × (Fin n → ℝ)))) _⦋2 + n⦌ :=
  ((TopCat.of ((Fin 2 → ℝ) × (Fin n → ℝ))).toSSetObjEquiv _).symm
    ⟨fun t => (standardAffineSimplex 2 (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s) t),
      standardAffineSimplex n (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s) t)), by fun_prop⟩

private theorem ccm17_shuffle_front_projection {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) :
    (TopCat.toSSet.map (TopCat.ofHom
      (⟨Prod.fst, continuous_fst⟩ : C((Fin 2 → ℝ) × (Fin n → ℝ), Fin 2 → ℝ)))).app _
      (frontFace _ (p := 2) (q := n) (CycleClassDivisorLocalProofsPart1.ccm17_shuffleSimplex s)) =
    ccm17_affineReparam (fun i : Fin 3 => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s ⟨i.val, by omega⟩) := by
  apply ((TopCat.of (Fin 2 → ℝ)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  change standardAffineSimplex 2
    (Convexity.StdSimplex.map _ (Convexity.StdSimplex.map _ t)) = _
  rw [← Convexity.StdSimplex.map_comp]
  rfl

private theorem ccm17_shuffle_back_projection {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) :
    (TopCat.toSSet.map (TopCat.ofHom
      (⟨Prod.snd, continuous_snd⟩ : C((Fin 2 → ℝ) × (Fin n → ℝ), Fin n → ℝ)))).app _
      (backFace _ (p := 2) (q := n) (CycleClassDivisorLocalProofsPart1.ccm17_shuffleSimplex s)) =
    ccm17_affineReparam (fun i : Fin (n + 1) =>
      CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s ⟨2 + i.val, by omega⟩) := by
  apply ((TopCat.of (Fin n → ℝ)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  change standardAffineSimplex n
    (Convexity.StdSimplex.map _ (Convexity.StdSimplex.map _ t)) = _
  rw [← Convexity.StdSimplex.map_comp]
  rfl

#print axioms ccm17_shuffle_front_projection
#print axioms ccm17_shuffle_back_projection

private theorem ccm17_affineReparam_id (d : ℕ) :
    ccm17_affineReparam (id : Fin (d + 1) → Fin (d + 1)) =
      standardSingularSimplex d := by
  apply ((TopCat.of (Fin d → ℝ)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  change standardAffineSimplex d (Convexity.StdSimplex.map id t) = _
  rw [Convexity.StdSimplex.map_id]
  rfl

private theorem ccm17_identityShuffle_front (n : ℕ) :
    (fun i : Fin 3 => CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)
      ⟨i.val, by omega⟩) = id := by
  funext i
  apply Fin.ext
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle, Function.id_def]
  split_ifs <;> omega

private theorem ccm17_identityShuffle_back (n : ℕ) :
    (fun i : Fin (n + 1) => CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)
      ⟨2 + i.val, by omega⟩) = id := by
  funext i
  apply Fin.ext
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle,
    Function.id_def]
  split_ifs <;> omega

#print axioms ccm17_affineReparam_id
#print axioms ccm17_identityShuffle_front
#print axioms ccm17_identityShuffle_back

/-- The ambient product cochain pulled back from the two punctured factors. -/
private def ccm17_productCochain (n : ℕ)
    (u : RelativeCochain ℚ (puncturedPair ℝ 2) 2)
    (v : RelativeCochain ℚ (puncturedPair ℝ n) n) :=
  cupCochain (TopCat.of ((Fin 2 → ℝ) × (Fin n → ℝ))) 2 n
    (cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom
      (⟨Prod.fst, continuous_fst⟩ : C((Fin 2 → ℝ) × (Fin n → ℝ), Fin 2 → ℝ)))) 2
      (relativeCochainToAbsolute ℚ (puncturedPair ℝ 2) 2 u))
    (cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom
      (⟨Prod.snd, continuous_snd⟩ : C((Fin 2 → ℝ) × (Fin n → ℝ), Fin n → ℝ)))) n
      (relativeCochainToAbsolute ℚ (puncturedPair ℝ n) n v))

/-- Only the ordered shuffle contributes to the Alexander–Whitney evaluation.
The other front faces avoid the left origin. -/
private theorem ccm17_productCochain_shuffle (n : ℕ)
    (u : RelativeCochain ℚ (puncturedPair ℝ 2) 2)
    (v : RelativeCochain ℚ (puncturedPair ℝ n) n) (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n) :
    ccm17_productCochain n u v (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart1.ccm17_shuffleSimplex s)) =
      if s = CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n then
        relativeCochainToAbsolute ℚ (puncturedPair ℝ 2) 2 u
          (chainOfSimplex ℚ (standardSingularSimplex 2)) *
        relativeCochainToAbsolute ℚ (puncturedPair ℝ n) n v
          (chainOfSimplex ℚ (standardSingularSimplex n))
      else 0 := by
  classical
  simp only [ccm17_productCochain, cupCochain_apply_simplex,
    cochainMap_apply, chainOfSimplex_map]
  rw [ccm17_shuffle_front_projection, ccm17_shuffle_back_projection]
  split_ifs with hs
  · subst s
    rw [ccm17_identityShuffle_front, ccm17_identityShuffle_back,
      ccm17_affineReparam_id, ccm17_affineReparam_id]
    rfl
  · exact (congrArg (fun a : ℚ => a * _)
      (ccm17_affineReparam_evaluation_zero _ (Fin.last 2)
        (ccm17_shuffleLeft_front_omit s hs) u)).trans (zero_mul _)

#print axioms ccm17_productCochain_shuffle

/-- The signed `(2,n)` affine shuffle chain, with the left factor first.
The exponent counts right steps preceding the two left steps. -/
def CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of ((Fin 2 → ℝ) × (Fin n → ℝ)))).chainComplex
      (ModuleCat.of ℚ ℚ)).X (2 + n) :=
  ∑ s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n,
    (-1 : ℚ) ^ (s.1.1.val + s.1.2.val - 1) • chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart1.ccm17_shuffleSimplex s)

/-- The signed shuffle sum evaluates to the product of the two fixed affine
simplex evaluations, including when the right factor has dimension zero. -/
private theorem ccm17_productCochain_shuffleChain (n : ℕ)
    (u : RelativeCochain ℚ (puncturedPair ℝ 2) 2)
    (v : RelativeCochain ℚ (puncturedPair ℝ n) n) :
    ccm17_productCochain n u v (CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain n) =
      relativeCochainToAbsolute ℚ (puncturedPair ℝ 2) 2 u
        (chainOfSimplex ℚ (standardSingularSimplex 2)) *
      relativeCochainToAbsolute ℚ (puncturedPair ℝ n) n v
        (chainOfSimplex ℚ (standardSingularSimplex n)) := by
  classical
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain, map_sum, map_smul, smul_eq_mul,
    ccm17_productCochain_shuffle]
  rw [Finset.sum_eq_single (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)]
  · simp only [CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle, ↓reduceIte, Nat.reduceAdd,
      Nat.reduceSub, pow_zero, one_mul]
  · intro s _ hs
    rw [if_neg hs, mul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

#print axioms ccm17_productCochain_shuffleChain

/-- Representatives of both independently normalized complex coclasses give
value one on the real signed shuffle chain after splitting complex coordinates. -/
private theorem ccm17_normalized_shuffle_evaluation (q : ℕ) :
    ∃ u : (RelativeCochainComplex ℚ (puncturedPair ℂ 1)).cycles 2,
    ∃ v : (RelativeCochainComplex ℚ (puncturedPair ℂ q)).cycles (q * 2),
      (RelativeCochainComplex ℚ (puncturedPair ℂ 1)).homologyπ 2 u =
        normalizedPointCoclass 1 ∧
      (RelativeCochainComplex ℚ (puncturedPair ℂ q)).homologyπ (q * 2) v =
        (Nat.mul_comm q 2).symm ▸ normalizedPointCoclass q ∧
      ccm17_productCochain (q * 2)
        ((relativeCochainComplexMap ℚ (standardComplexRealPairIso 1).inv).f 2
          ((RelativeCochainComplex ℚ (puncturedPair ℂ 1)).iCycles 2 u))
        ((relativeCochainComplexMap ℚ (standardComplexRealPairIso q).inv).f (q * 2)
          ((RelativeCochainComplex ℚ (puncturedPair ℂ q)).iCycles (q * 2) v))
        (CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain (q * 2)) = 1 := by
  obtain ⟨u, hu, heu⟩ := ccm17_normalizedPointCoclass_representative 1
  obtain ⟨v, hv, hev⟩ := ccm17_normalizedPointCoclass_representative q
  refine ⟨u, v, hu, hv, ?_⟩
  exact (ccm17_productCochain_shuffleChain _ _ _).trans
    ((congrArg₂ (fun a b : ℚ => a * b) heu hev).trans (one_mul 1))

#print axioms ccm17_normalized_shuffle_evaluation

/-- Join the real coordinates of the divisor factor and the remaining complex
normal coordinates in their prescribed order. -/
def CycleClassDivisorLocalProofsPart1.ccm17_complexBlock (q : ℕ) :
    C((Fin 2 → ℝ) × (Fin (q * 2) → ℝ), Fin (q + 1) → ℂ) where
  toFun t := Fin.cons ((complexRealHomeomorph 1).symm t.1 0)
    ((complexRealHomeomorph q).symm t.2)
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> fun_prop

private theorem ccm17_complexBlock_head (q : ℕ)
    (t : (Fin 2 → ℝ) × (Fin (q * 2) → ℝ)) :
    ccm17_head q (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q t) = (complexRealHomeomorph 1).symm t.1 := by
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

private theorem ccm17_complexBlock_tail (q : ℕ)
    (t : (Fin 2 → ℝ) × (Fin (q * 2) → ℝ)) :
    ccm17_tail q (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q t) = (complexRealHomeomorph q).symm t.2 := by
  funext i
  rfl

/-- The explicit signed shuffle chain transported into the coordinate normal space. -/
def CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain (q : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of (Fin (q + 1) → ℂ))).chainComplex
      (ModuleCat.of ℚ ℚ)).X (2 + q * 2) :=
  ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q)))
    (ModuleCat.of ℚ ℚ)).f (2 + q * 2)).hom (CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain (q * 2))

#print axioms ccm17_complexBlock_head
#print axioms ccm17_complexBlock_tail
#print axioms CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain

/-- The ordered block map is a homeomorphism, with inverse obtained by the
head and tail projections followed by consecutive real and imaginary coordinates. -/
private def ccm17_complexBlockHomeomorph (q : ℕ) :
    ((Fin 2 → ℝ) × (Fin (q * 2) → ℝ)) ≃ₜ (Fin (q + 1) → ℂ) where
  toFun := CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q
  invFun z := ((complexRealHomeomorph 1) (ccm17_head q z),
    (complexRealHomeomorph q) (ccm17_tail q z))
  left_inv t := by
    simp only [ccm17_complexBlock_head, ccm17_complexBlock_tail,
      Homeomorph.apply_symm_apply]
  right_inv z := by
    change Fin.cons
      ((complexRealHomeomorph 1).symm ((complexRealHomeomorph 1) (ccm17_head q z)) 0)
      ((complexRealHomeomorph q).symm ((complexRealHomeomorph q) (ccm17_tail q z))) = z
    simp only [Homeomorph.symm_apply_apply]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  continuous_toFun := (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q).continuous
  continuous_invFun := by fun_prop

#print axioms ccm17_complexBlockHomeomorph

private theorem ccm17_cochainMap_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (u : Cochain ℚ (TopCat.toSSet.obj Z) n) :
    cochainMap ℚ (TopCat.toSSet.map f) n
      (cochainMap ℚ (TopCat.toSSet.map g) n u) =
    cochainMap ℚ (TopCat.toSSet.map (f ≫ g)) n u := by
  ext c
  simp only [cochainMap_apply, Functor.map_comp, SSet.chainComplexMap,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

#print axioms ccm17_cochainMap_comp

/-- Pullback of an absolute cochain from a complex normal factor through a
real parametrization of the normal coordinates. -/
private theorem ccm17_normal_absolute_transport
    (X Y : TopCat.{0}) (c n : ℕ) (f : C(Y, Fin c → ℂ))
    (g : C(X, Y)) (r : C(X, Fin (c * 2) → ℝ))
    (h : f.comp g = (⟨(complexRealHomeomorph c).symm, (complexRealHomeomorph c).symm.continuous⟩ : C(Fin (c * 2) → ℝ, Fin c → ℂ)).comp r)
    (u : RelativeCochain ℚ (puncturedPair ℂ c) n) :
    cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom g)) n
      (relativeCochainToAbsolute ℚ
        (TopPair.ofSubset (ccm17_zeroSupport Y c f : Set Y)ᶜ) n
        ((relativeCochainComplexMap ℚ (ccm17_normalPair Y c f)).f n u)) =
    cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom r)) n
      (relativeCochainToAbsolute ℚ (puncturedPair ℝ (c * 2)) n
        ((relativeCochainComplexMap ℚ (standardComplexRealPairIso c).inv).f n u)) := by
  let k : C(Fin (c * 2) → ℝ, Fin c → ℂ) :=
    ⟨(complexRealHomeomorph c).symm, (complexRealHomeomorph c).symm.continuous⟩
  let a := relativeCochainToAbsolute ℚ (puncturedPair ℂ c) n u
  calc
    _ = cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom g)) n
        (cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom f)) n a) :=
      congrArg (cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom g)) n)
        (ccm17_absolute_pullback (ccm17_normalPair Y c f) n u)
    _ = cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom (f.comp g))) n a :=
      ccm17_cochainMap_comp (TopCat.ofHom g) (TopCat.ofHom f) n a
    _ = cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom (k.comp r))) n a := by
      rw [h]
    _ = cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom r)) n
        (cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom k)) n a) :=
      (ccm17_cochainMap_comp (TopCat.ofHom r) (TopCat.ofHom k) n a).symm
    _ = _ := congrArg (cochainMap ℚ (TopCat.toSSet.map (TopCat.ofHom r)) n)
      (ccm17_absolute_pullback (standardComplexRealPairIso c).inv n u).symm

#print axioms ccm17_normal_absolute_transport

/-- The actual relative cup lift on the transported shuffle chain is the real
product cochain, with both normal-coordinate pullbacks accounted for. -/
private theorem ccm17_relativeCupLift_complexShuffle (q : ℕ)
    (u : RelativeCochain ℚ (puncturedPair ℂ 1) 2)
    (v : RelativeCochain ℚ (puncturedPair ℂ q) (q * 2)) :
    ccm13_relativeCupLift (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q)) 2 (q * 2)
      ((relativeCochainComplexMap ℚ
        (ccm17_normalPair (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))).f 2 u)
      ((relativeCochainComplexMap ℚ
        (ccm17_normalPair (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f (q * 2) v)
      (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q) =
    ccm17_productCochain (q * 2)
      ((relativeCochainComplexMap ℚ (standardComplexRealPairIso 1).inv).f 2 u)
      ((relativeCochainComplexMap ℚ (standardComplexRealPairIso q).inv).f (q * 2) v)
      (CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain (q * 2)) := by
  unfold ccm13_relativeCupLift CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain
  rw [← cochainMap_apply, cupCochain_naturality]
  have hh : (ccm17_head q).comp (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q) =
      (⟨(complexRealHomeomorph 1).symm, (complexRealHomeomorph 1).symm.continuous⟩ :
        C(Fin 2 → ℝ, Fin 1 → ℂ)).comp ⟨Prod.fst, continuous_fst⟩ := by
    ext t i
    exact congrFun (ccm17_complexBlock_head q t) i
  have ht : (ccm17_tail q).comp (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q) =
      (⟨(complexRealHomeomorph q).symm, (complexRealHomeomorph q).symm.continuous⟩ :
        C(Fin (q * 2) → ℝ, Fin q → ℂ)).comp ⟨Prod.snd, continuous_snd⟩ := by
    ext t i
    exact congrFun (ccm17_complexBlock_tail q t) i
  have hhead := ccm17_normal_absolute_transport
    (TopCat.of ((Fin 2 → ℝ) × (Fin (q * 2) → ℝ)))
    (TopCat.of (Fin (q + 1) → ℂ)) 1 2 (ccm17_head q) (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q)
    ⟨Prod.fst, continuous_fst⟩ hh u
  have htail := ccm17_normal_absolute_transport
    (TopCat.of ((Fin 2 → ℝ) × (Fin (q * 2) → ℝ)))
    (TopCat.of (Fin (q + 1) → ℂ)) q (q * 2) (ccm17_tail q) (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q)
    ⟨Prod.snd, continuous_snd⟩ ht v
  exact congrArg₂ (fun a b =>
    cupCochain (TopCat.of ((Fin 2 → ℝ) × (Fin (q * 2) → ℝ)))
      2 (q * 2) a b (CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain (q * 2))) hhead htail

#print axioms ccm17_relativeCupLift_complexShuffle

/-- The normalized factor cocycles evaluate to one on the actual complex
shuffle chain through the relative cup lift. -/
theorem CycleClassDivisorLocalProofsPart1.ccm17_normalized_complexShuffle_evaluation (q : ℕ) :
    ∃ u : (RelativeCochainComplex ℚ (puncturedPair ℂ 1)).cycles 2,
    ∃ v : (RelativeCochainComplex ℚ (puncturedPair ℂ q)).cycles (q * 2),
      (RelativeCochainComplex ℚ (puncturedPair ℂ 1)).homologyπ 2 u =
        normalizedPointCoclass 1 ∧
      (RelativeCochainComplex ℚ (puncturedPair ℂ q)).homologyπ (q * 2) v =
        (Nat.mul_comm q 2).symm ▸ normalizedPointCoclass q ∧
      ccm13_relativeCupLift (TopCat.of (Fin (q + 1) → ℂ))
        (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
        (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q)) 2 (q * 2)
        ((relativeCochainComplexMap ℚ
          (ccm17_normalPair (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))).f 2
          ((RelativeCochainComplex ℚ (puncturedPair ℂ 1)).iCycles 2 u))
        ((relativeCochainComplexMap ℚ
          (ccm17_normalPair (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f (q * 2)
          ((RelativeCochainComplex ℚ (puncturedPair ℂ q)).iCycles (q * 2) v))
        (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q) = 1 := by
  obtain ⟨u, v, hu, hv, he⟩ := ccm17_normalized_shuffle_evaluation q
  exact ⟨u, v, hu, hv, (ccm17_relativeCupLift_complexShuffle q _ _).trans he⟩

#print axioms CycleClassDivisorLocalProofsPart1.ccm17_normalized_complexShuffle_evaluation

/-- Simultaneous transport of the second cochain and the total chain degree
leaves the cup evaluation unchanged. -/
private theorem ccm17_relativeCupLift_degree_cast (Y : TopCat.{0}) (S T : Set Y)
    (p : ℕ) {m n : ℕ} (h : m = n)
    (u : RelativeCochain ℚ (TopPair.ofSubset Sᶜ) p)
    (v : RelativeCochain ℚ (TopPair.ofSubset Tᶜ) m)
    (z : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X (p + m)) :
    ccm13_relativeCupLift Y S T p n u (h ▸ v)
      ((congrArg (p + ·) h) ▸ z) = ccm13_relativeCupLift Y S T p m u v z := by
  subst n
  rfl

#print axioms ccm17_relativeCupLift_degree_cast

/-- The complex shuffle chain at the degree used by the cup product. -/
private def ccm17_complexShuffleChainCast (q : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of (Fin (q + 1) → ℂ))).chainComplex
      (ModuleCat.of ℚ ℚ)).X (2 + 2 * q) :=
  (congrArg (2 + ·) (Nat.mul_comm q 2)) ▸ CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q

/-- The same product evaluation in degree `2 + 2*q`, including the cochain
transport from degree `q*2` to degree `2*q`. -/
private theorem ccm17_relativeCupLift_complexShuffle_cast (q : ℕ)
    (u : RelativeCochain ℚ (puncturedPair ℂ 1) 2)
    (v : RelativeCochain ℚ (puncturedPair ℂ q) (q * 2)) :
    ccm13_relativeCupLift (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q)) 2 (2 * q)
      ((relativeCochainComplexMap ℚ
        (ccm17_normalPair (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))).f 2 u)
      ((Nat.mul_comm q 2) ▸ ((relativeCochainComplexMap ℚ
        (ccm17_normalPair (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f (q * 2) v))
      (ccm17_complexShuffleChainCast q) =
    ccm17_productCochain (q * 2)
      ((relativeCochainComplexMap ℚ (standardComplexRealPairIso 1).inv).f 2 u)
      ((relativeCochainComplexMap ℚ (standardComplexRealPairIso q).inv).f (q * 2) v)
      (CycleClassDivisorLocalProofsPart1.ccm17_shuffleChain (q * 2)) := by
  exact (ccm17_relativeCupLift_degree_cast _ _ _ 2 (Nat.mul_comm q 2)
    _ _ (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)).trans
      (ccm17_relativeCupLift_complexShuffle q u v)

#print axioms ccm17_relativeCupLift_complexShuffle_cast

open scoped Simplicial in
/-- A simplex lying in either complement maps to zero in the small quotient. -/
private theorem ccm17_smallProjection_simplex_zero (Y : TopCat.{0})
    (S T : Set Y) {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    (hσ : σ ∈ (coverSmallSingularSubcomplex Y (ccm13_complementFamily Y S T)).obj (.op (.mk n))) :
    ((ccm14_smallProjection Y S T).f n).hom (chainOfSimplex ℚ σ) = 0 := by
  let τ : (coverSmallSingularSubcomplex Y (ccm13_complementFamily Y S T) : SSet) _⦋n⦌ :=
    ⟨σ, hσ⟩
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (cokernel.condition (ccm14_smallInclusion Y S T)))
    (chainOfSimplex ℚ τ)
  change ((ccm14_smallProjection Y S T).f n).hom
    (((ccm14_smallInclusion Y S T).f n).hom (chainOfSimplex ℚ τ)) = 0 at h
  have hi : (coverSmallSingularSubcomplex Y
      (ccm13_complementFamily Y S T)).ι.app _ τ = σ := rfl
  simpa only [ccm14_smallInclusion, coverSmallRationalSingularChainInclusion,
    chainOfSimplex_map, hi] using h

#print axioms ccm17_smallProjection_simplex_zero

open scoped Simplicial in
/-- Range containment in one complement suffices to kill a simplex in the
small relative quotient. -/
private theorem ccm17_smallProjection_simplex_zero_of_range (Y : TopCat.{0})
    (S T : Set Y) {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (b : Bool)
    (hσ : ∀ t, Y.toSSetObjEquiv _ σ t ∈ ccm13_complementFamily Y S T b) :
    ((ccm14_smallProjection Y S T).f n).hom (chainOfSimplex ℚ σ) = 0 := by
  apply ccm17_smallProjection_simplex_zero
  apply (mem_coverSmallSingularSubcomplex_iff_exists_preimage Y _ σ).mpr
  let τ := ((TopCat.of (ccm13_complementFamily Y S T b)).toSSetObjEquiv _).symm
    ⟨fun t => ⟨Y.toSSetObjEquiv _ σ t, hσ t⟩, by fun_prop⟩
  refine ⟨b, τ, ?_⟩
  apply (Y.toSSetObjEquiv _).injective
  rfl

#print axioms ccm17_smallProjection_simplex_zero_of_range

open scoped Simplicial in
open Convexity in
/-- A product affine simplex in complex block coordinates, with arbitrary
vertex maps on its two factors. -/
def CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex (q : ℕ) {m : ℕ}
    (a : Fin (m + 1) → Fin 3) (b : Fin (m + 1) → Fin (q * 2 + 1)) :
    (TopCat.toSSet.obj (TopCat.of (Fin (q + 1) → ℂ))) _⦋m⦌ :=
  ((TopCat.of (Fin (q + 1) → ℂ)).toSSetObjEquiv _).symm
    ⟨fun t => CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q
      (standardAffineSimplex 2 (StdSimplex.map a t),
        standardAffineSimplex (q * 2) (StdSimplex.map b t)), by fun_prop⟩

open scoped Simplicial in
/-- A face acts on both vertex maps of an affine product simplex. -/
theorem CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_face (q m : ℕ)
    (a : Fin (m + 2) → Fin 3) (b : Fin (m + 2) → Fin (q * 2 + 1))
    (i : Fin (m + 2)) :
    (TopCat.toSSet.obj (TopCat.of (Fin (q + 1) → ℂ))).δ i
      (CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q a b) =
    CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q (a ∘ i.succAbove) (b ∘ i.succAbove) := by
  apply ((TopCat.of (Fin (q + 1) → ℂ)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  change CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q
    (standardAffineSimplex 2 (Convexity.StdSimplex.map a (Convexity.StdSimplex.map _ t)),
      standardAffineSimplex (q * 2) (Convexity.StdSimplex.map b (Convexity.StdSimplex.map _ t))) = _
  rw [← Convexity.StdSimplex.map_comp, ← Convexity.StdSimplex.map_comp]
  rfl

#print axioms CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_face

/-- Omitting a left vertex puts the entire product simplex in the head
complement, so its image in the small relative complex is zero. -/
theorem CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_left_zero (q : ℕ) {m : ℕ}
    (a : Fin (m + 1) → Fin 3) (b : Fin (m + 1) → Fin (q * 2 + 1))
    (j : Fin 3) (hj : ∀ i, a i ≠ j) :
    ((ccm14_smallProjection (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f m).hom
      (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q a b)) = 0 := by
  apply ccm17_smallProjection_simplex_zero_of_range _ _ _ _ false
  intro t
  change ccm17_head q (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q _) ≠ 0
  rw [ccm17_complexBlock_head]
  intro hz
  have he := congrArg (complexRealHomeomorph 1) hz
  rw [Homeomorph.apply_symm_apply] at he
  have hz0 : complexRealHomeomorph 1 0 = 0 := (Complex.piCoordCLE 1).map_zero
  rw [hz0] at he
  exact CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero a j hj t he

#print axioms CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_left_zero

/-- Omitting a right vertex puts the entire product simplex in the tail
complement, so its image in the small relative complex is zero. -/
theorem CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_right_zero (q : ℕ) {m : ℕ}
    (a : Fin (m + 1) → Fin 3) (b : Fin (m + 1) → Fin (q * 2 + 1))
    (j : Fin (q * 2 + 1)) (hj : ∀ i, b i ≠ j) :
    ((ccm14_smallProjection (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q))).f m).hom
      (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex q a b)) = 0 := by
  apply ccm17_smallProjection_simplex_zero_of_range _ _ _ _ true
  intro t
  change ccm17_tail q (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q _) ≠ 0
  rw [ccm17_complexBlock_tail]
  intro hz
  have he := congrArg (complexRealHomeomorph q) hz
  rw [Homeomorph.apply_symm_apply] at he
  have hz0 : complexRealHomeomorph q 0 = 0 := (Complex.piCoordCLE q).map_zero
  rw [hz0] at he
  exact CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero b j hj t he

#print axioms CycleClassDivisorLocalProofsPart1.ccm17_complexProductSimplex_right_zero

#print axioms ccm17_dualClass_evaluation
#print axioms ccm17_relativeCup_evaluation
#print axioms CycleClassDivisorLocalProofsPart1.ccm17_relativeCup_evaluation_lift
#print axioms ccm17_relativeCupLift_sum
#print axioms ccm17_smallCycle_representative
#print axioms ccm17_smallCycle_lift

end HodgeLean.Adapters
