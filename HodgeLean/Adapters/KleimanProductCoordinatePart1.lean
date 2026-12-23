module

public import HodgeLean.Adapters.KleimanProductDefs
public import HodgeLean.Adapters.CycleClassDivisorLocal
public import HodgeLean.RealDefs.ComplexFundamentalClassParts.C_OpenLift

@[expose] public section

/-! # Coordinate products in every normal dimension

Associativity and the unit law of the relative cup `ccm15_relativeCup`, proved by evaluating
both sides on explicit relative cycles, and the induction from the divisor case
`ccm17_coordinate_product` to coordinate products of every normal dimension.
-/

noncomputable section
set_option maxHeartbeats 400000
-- File-wide: nine declarations here need definitional unfolding across the relative-cup and
-- supported-class wrappers, too many to scope one by one; this affects elaboration only, not
-- kernel checking.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open AlgebraicTopology.Simplicial HodgeLean.Foundations.Singular HodgeLean.RealDefs

namespace HodgeLean.Adapters

attribute [local implicit_reducible] ShortComplex.moduleCatMk

/-! ## Dual classes and evaluation -/

def KleimanProductCoordinatePart1.hc9kc_dualEquiv (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso K n)).toLinearEquiv.symm

def KleimanProductCoordinatePart1.hc9kc_dualClass (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :=
  (KleimanProductCoordinatePart1.hc9kc_dualEquiv K n).toLinearMap.comp (K.sc n).linearDual.moduleCatHomologyClass

theorem KleimanProductCoordinatePart1.hc9kc_dualClass_surjective (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ) :
    Function.Surjective (KleimanProductCoordinatePart1.hc9kc_dualClass K n) :=
  (KleimanProductCoordinatePart1.hc9kc_dualEquiv K n).surjective.comp (K.sc n).linearDual.moduleCatHomologyClass_surjective

theorem KleimanProductCoordinatePart1.hc9kc_dualClass_naturality
    {K L : ChainComplex (ModuleCat ℚ) ℕ} (f : K ⟶ L) (n : ℕ)
    (u : LinearMap.ker (L.sc n).linearDual.g.hom) :
    HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n
        (KleimanProductCoordinatePart1.hc9kc_dualClass L n u) =
      KleimanProductCoordinatePart1.hc9kc_dualClass K n (ShortComplex.moduleCatCycleMap
        (ShortComplex.linearDualMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map f)) u) := by
  apply (KleimanProductCoordinatePart1.hc9kc_dualEquiv K n).symm.injective
  have h := congrArg (ShortComplex.homologyFunctor (ModuleCat ℚ)).map
    (HomologicalComplex.linearDualCochainComplexScIso_naturality f n)
  rw [Functor.map_comp, Functor.map_comp] at h
  have hh := ConcreteCategory.congr_hom h (KleimanProductCoordinatePart1.hc9kc_dualClass L n u)
  change (KleimanProductCoordinatePart1.hc9kc_dualEquiv K n).symm
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap f) n
        (KleimanProductCoordinatePart1.hc9kc_dualClass L n u)) =
    (ShortComplex.homologyMap (ShortComplex.linearDualMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map f))).hom
      ((KleimanProductCoordinatePart1.hc9kc_dualEquiv L n).symm
      (KleimanProductCoordinatePart1.hc9kc_dualClass L n u)) at hh
  rw [hh]
  simp only [KleimanProductCoordinatePart1.hc9kc_dualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact ShortComplex.moduleCatHomologyClass_naturality _ u

private theorem hc9kc_relativeCup_class (Y : TopCat.{0}) (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom) :
    ccm15_relativeCup Y S T p q
      (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
      (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v) =
    ccm15_dualTransport Y S T S.isClosed T.isClosed (p + q)
      ((ccm15_smallDual Y S T (p + q)).moduleCatHomologyClass
        (ccm15_cycleCup Y S T p q u v)) := by
  change ccm15_dualTransport Y S T S.isClosed T.isClosed (p + q)
    ((ccm15_smallDual Y S T (p + q)).moduleCatHomologyIso.inv.hom
      (ccm15_quotientCup Y S T p q
        ((ccm15_relativeDual Y S p).moduleCatHomologyIso.hom.hom
          ((KleimanProductCoordinatePart1.hc9kc_dualEquiv _ p).symm (KleimanProductCoordinatePart1.hc9kc_dualClass _ p u)))
        ((ccm15_relativeDual Y T q).moduleCatHomologyIso.hom.hom
          ((KleimanProductCoordinatePart1.hc9kc_dualEquiv _ q).symm (KleimanProductCoordinatePart1.hc9kc_dualClass _ q v))))) = _
  simp only [KleimanProductCoordinatePart1.hc9kc_dualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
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

private theorem hc9kc_comparison_transport (Y : TopCat.{0}) (S T : Closeds Y)
    (n : ℕ) (w : (ccm15_smallDual Y S T n).homology) :
    HomologicalComplex.homologyMap
      (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y S T)) n
      (ccm15_dualTransport Y S T S.isClosed T.isClosed n w) =
    KleimanProductCoordinatePart1.hc9kc_dualEquiv (ccm14_smallRelativeComplex Y S T) n w := by
  have := ccm15_dualComparison_quasiIso_aux Y S T S.isClosed T.isClosed
  exact (asIso (HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y S T)) n)).toLinearEquiv.apply_symm_apply _

theorem KleimanProductCoordinatePart1.hc9kc_dualClass_evaluation
    (K : ChainComplex (ModuleCat ℚ) ℕ) (n : ℕ)
    (u : LinearMap.ker (K.sc n).f.hom.dualMap)
    (z : LinearMap.ker (K.sc n).g.hom) :
    K.linearDualHomologyEquiv n (KleimanProductCoordinatePart1.hc9kc_dualClass K n u)
      ((K.sc n).moduleCatHomologyClass z) = (u.1 : Module.Dual ℚ (K.X n)) z.1 := by
  change (K.sc n).linearDualHomologyEquiv
    ((KleimanProductCoordinatePart1.hc9kc_dualEquiv K n).symm (KleimanProductCoordinatePart1.hc9kc_dualClass K n u)) _ = _
  simp only [KleimanProductCoordinatePart1.hc9kc_dualClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact ShortComplex.linearDualHomologyEquiv_class_apply_class (K.sc n) u z

private theorem hc9kc_relativeCup_evaluation (Y : TopCat.{0})
    (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (z : LinearMap.ker ((ccm14_smallRelativeComplex Y S T).sc (p + q)).g.hom) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + q)
      (ccm15_relativeCup Y S T p q
        (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v))
      (HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) (p + q)
        (((ccm14_smallRelativeComplex Y S T).sc (p + q)).moduleCatHomologyClass z)) =
      ccm14_smallRelativeCup Y S T p q u.1 v.1 z.1 := by
  rw [hc9kc_relativeCup_class]
  change ((relativeChainFunctor ℚ).obj _).linearDualHomologyEquiv (p + q) _ _ = _
  refine (HomologicalComplex.linearDualHomologyEquiv_naturality
    (ccm14_relativeComparison Y S T) (p + q) _ _).symm.trans ?_
  rw [hc9kc_comparison_transport]
  exact KleimanProductCoordinatePart1.hc9kc_dualClass_evaluation _ _ (ccm15_cycleCup Y S T p q u v) z

/-- The relative class of an explicit chain whose boundary vanishes in relative chains. -/
def KleimanProductCoordinatePart1.hc9kc_chainClass (P : TopPair.{0}) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0) :
    RelativeHomology ℚ P n :=
  (((relativeChainFunctor ℚ).obj P).sc n).moduleCatHomologyClass ⟨_, hc⟩

/-- The comparison of an explicit small relative cycle is the class of its chain. -/
private theorem hc9kc_comparison_chainClass (Y : TopCat.{0}) (S T : Closeds Y) (n : ℕ)
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hx : ((ccm14_smallRelativeComplex Y S T).d n ((ComplexShape.down ℕ).next n)).hom
      (((ccm14_smallProjection Y S T).f n).hom x) = 0)
    (hx' : (((relativeChainFunctor ℚ).obj
        (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).d n
          ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ
        (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).f n).hom x) = 0) :
    HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) n
        (((ccm14_smallRelativeComplex Y S T).sc n).moduleCatHomologyClass ⟨_, hx⟩) =
      KleimanProductCoordinatePart1.hc9kc_chainClass _ n x hx' := by
  unfold KleimanProductCoordinatePart1.hc9kc_chainClass
  refine (ShortComplex.moduleCatHomologyClass_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map
      (ccm14_relativeComparison Y S T)) _).trans ?_
  congr 1
  apply Subtype.ext
  have hfac := congrArg (fun g => g.f n)
    (cokernel.π_desc _ (relativeChainProjection ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ))
      _ : ccm14_smallProjection Y S T ≫ ccm14_relativeComparison Y S T = _)
  exact ConcreteCategory.congr_hom hfac x

/-- A small relative cycle is a relative cycle modulo the complement of the intersection. -/
theorem KleimanProductCoordinatePart1.hc9kc_relativeCycle_of_small (Y : TopCat.{0}) (S T : Closeds Y) (n : ℕ)
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hx : ((ccm14_smallRelativeComplex Y S T).d n ((ComplexShape.down ℕ).next n)).hom
      (((ccm14_smallProjection Y S T).f n).hom x) = 0) :
    (((relativeChainFunctor ℚ).obj
        (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).d n
          ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ
        (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).f n).hom x) = 0 := by
  have hfac := congrArg (fun g => g.f n)
    (cokernel.π_desc _ (relativeChainProjection ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ))
      _ : ccm14_smallProjection Y S T ≫ ccm14_relativeComparison Y S T = _)
  have hx2 := ConcreteCategory.congr_hom hfac x
  change ((ccm14_relativeComparison Y S T).f n).hom
    (((ccm14_smallProjection Y S T).f n).hom x) = _ at hx2
  rw [← hx2]
  have hcomm := ConcreteCategory.congr_hom
    ((ccm14_relativeComparison Y S T).comm n ((ComplexShape.down ℕ).next n))
    (((ccm14_smallProjection Y S T).f n).hom x)
  change (((relativeChainFunctor ℚ).obj _).d n _).hom
      (((ccm14_relativeComparison Y S T).f n).hom _) =
    ((ccm14_relativeComparison Y S T).f _).hom
      (((ccm14_smallRelativeComplex Y S T).d n _).hom _) at hcomm
  refine hcomm.trans ?_
  rw [hx, map_zero]

/-- Evaluation of a relative cup on the class of an explicit chain whose boundary is small. -/
theorem KleimanProductCoordinatePart1.hc9kc_relativeCup_eval (Y : TopCat.{0}) (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X (p + q))
    (hx : ((ccm14_smallRelativeComplex Y S T).d (p + q)
      ((ComplexShape.down ℕ).next (p + q))).hom
        (((ccm14_smallProjection Y S T).f (p + q)).hom x) = 0) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + q)
      (ccm15_relativeCup Y S T p q
        (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v))
      (KleimanProductCoordinatePart1.hc9kc_chainClass _ (p + q) x (KleimanProductCoordinatePart1.hc9kc_relativeCycle_of_small Y S T (p + q) x hx)) =
      ccm13_relativeCupLift Y S T p q u.1 v.1 x := by
  refine (congrArg _ (hc9kc_comparison_chainClass Y S T (p + q) x hx _).symm).trans ?_
  refine (hc9kc_relativeCup_evaluation Y S T p q u v ⟨_, hx⟩).trans ?_
  exact LinearMap.congr_fun (ccm15_smallCup_projection Y S T p q u.1 v.1) x

/-! ## Representatives with small boundary -/

theorem KleimanProductCoordinatePart1.hc9kc_chainClass_eq_homologyπ (P : TopPair.{0}) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0)
    (z : ((relativeChainFunctor ℚ).obj P).cycles n)
    (hz : (((relativeChainFunctor ℚ).obj P).iCycles n).hom z =
      ((relativeChainProjection ℚ P).f n).hom c) :
    KleimanProductCoordinatePart1.hc9kc_chainClass P n c hc = (((relativeChainFunctor ℚ).obj P).homologyπ n).hom z := by
  let S := ((relativeChainFunctor ℚ).obj P).sc n
  have h1 : KleimanProductCoordinatePart1.hc9kc_chainClass P n c hc =
      (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom ⟨_, hc⟩ := by
    rw [ShortComplex.moduleCatCyclesIso_inv_π]
    rfl
  rw [h1]
  change S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom ⟨_, hc⟩) = S.homologyπ.hom z
  congr 1
  apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  erw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  exact hz.symm

open scoped Simplicial in
/-- Chains spanned by simplices lying in one member of a family of subsets. -/
def KleimanProductCoordinatePart1.hc9kc_smallSpan (Y : TopCat.{0}) {ι : Type} (F : ι → Set Y) (n : ℕ) :
    Submodule ℚ (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n) :=
  Submodule.span ℚ {c | ∃ (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (i : ι),
    (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) ∧ chainOfSimplex ℚ σ = c}

open scoped Simplicial in
theorem KleimanProductCoordinatePart1.hc9kc_smallSpan_le_ker (Y : TopCat.{0}) {ι : Type} (F : ι → Set Y) (n : ℕ)
    {M : Type} [AddCommGroup M] [Module ℚ M]
    (φ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n →ₗ[ℚ] M)
    (h : ∀ (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (i : ι),
      (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) → φ (chainOfSimplex ℚ σ) = 0) :
    KleimanProductCoordinatePart1.hc9kc_smallSpan Y F n ≤ LinearMap.ker φ := by
  rw [KleimanProductCoordinatePart1.hc9kc_smallSpan, Submodule.span_le]
  rintro _ ⟨σ, i, hσ, rfl⟩
  exact h σ i hσ

/-- Small chains of the complement, pushed into the ambient space, have simplices in
the family. -/
private theorem hc9kc_smallInclusion_mem (Y : TopCat.{0}) (K : Set Y)
    {ι : Type} (F : ι → Set Y) (k : ℕ)
    (w : ((coverSmallSingularSubcomplex (TopCat.of ↥Kᶜ)
      (fun i => {y : ↥Kᶜ | y.1 ∈ F i}) : SSet).chainComplex (ModuleCat.of ℚ ℚ)).X k) :
    ((SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion Y Kᶜ))
      (ModuleCat.of ℚ ℚ)).f k).hom
        (((coverSmallRationalSingularChainInclusion (TopCat.of ↥Kᶜ)
          (fun i => {y : ↥Kᶜ | y.1 ∈ F i})).f k).hom w) ∈ KleimanProductCoordinatePart1.hc9kc_smallSpan Y F k := by
  have hw := C_chain_mem_iSup_range _ k w
  suffices hle : (⨆ σ, LinearMap.range ((coverSmallSingularSubcomplex (TopCat.of ↥Kᶜ)
      (fun i => {y : ↥Kᶜ | y.1 ∈ F i}) : SSet).ιChainComplex
        (R := ModuleCat.of ℚ ℚ) σ).hom) ≤
      (KleimanProductCoordinatePart1.hc9kc_smallSpan Y F k).comap
        (((SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion Y Kᶜ))
          (ModuleCat.of ℚ ℚ)).f k).hom.comp
          ((coverSmallRationalSingularChainInclusion (TopCat.of ↥Kᶜ)
            (fun i => {y : ↥Kᶜ | y.1 ∈ F i})).f k).hom) from hle hw
  refine iSup_le fun σ => ?_
  rintro _ ⟨r, rfl⟩
  obtain ⟨i, τ, hτ⟩ := (mem_coverSmallSingularSubcomplex_iff_exists_preimage
    (TopCat.of ↥Kᶜ) (fun i => {y : ↥Kᶜ | y.1 ∈ F i}) σ.1).mp σ.2
  have hr : ((coverSmallSingularSubcomplex (TopCat.of ↥Kᶜ)
      (fun i => {y : ↥Kᶜ | y.1 ∈ F i}) : SSet).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom r =
      r • chainOfSimplex ℚ σ := by
    rw [chainOfSimplex, ← map_smul]
    simp
  simp only [Submodule.mem_comap, LinearMap.comp_apply]
  rw [hr, map_smul, map_smul]
  apply Submodule.smul_mem
  change ((SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion Y Kᶜ))
      (ModuleCat.of ℚ ℚ)).f k).hom (((SSet.chainComplexMap
        (coverSmallSingularSubcomplex (TopCat.of ↥Kᶜ)
          (fun i => {y : ↥Kᶜ | y.1 ∈ F i})).ι (ModuleCat.of ℚ ℚ)).f k).hom
        (chainOfSimplex ℚ σ)) ∈ _
  rw [chainOfSimplex_map, chainOfSimplex_map]
  apply Submodule.subset_span
  refine ⟨_, i, fun t => ?_, rfl⟩
  have hv := congrArg (fun s => ((TopCat.of ↥Kᶜ).toSSetObjEquiv _ s t)) hτ
  change ((TopCat.of ↥Kᶜ).toSSetObjEquiv _ σ.1 t).1 ∈ F i
  rw [← hv]
  exact ((TopCat.of _).toSSetObjEquiv _ τ t).2

/-- Every relative class modulo the complement of `K` is represented by a chain whose boundary
consists of simplices lying in members of an open cover of that complement. -/
theorem KleimanProductCoordinatePart1.hc9kc_exists_small_representative (Y : TopCat.{0}) (K : Set Y)
    {ι : Type} (F : ι → Set Y) (hopen : ∀ i, IsOpen (F i)) (hcover : ⋃ i, F i = Kᶜ)
    (n : ℕ) (h : RelativeHomology ℚ (TopPair.ofSubset (X := Y) Kᶜ) n) :
    ∃ (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n)
      (hx : (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := Y) Kᶜ)).d n
          ((ComplexShape.down ℕ).next n)).hom
        (((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) Kᶜ)).f n).hom x) = 0),
      KleimanProductCoordinatePart1.hc9kc_chainClass _ n x hx = h ∧
      (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d n
        ((ComplexShape.down ℕ).next n)).hom x ∈
          KleimanProductCoordinatePart1.hc9kc_smallSpan Y F ((ComplexShape.down ℕ).next n) := by
  let P := TopPair.ofSubset (X := Y) Kᶜ
  let Q := (relativeChainFunctor ℚ).obj P
  let C := (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)
  let L := (TopCat.toSSet.obj (TopCat.of ↥Kᶜ)).chainComplex (ModuleCat.of ℚ ℚ)
  let πP : C ⟶ Q := relativeChainProjection ℚ P
  let incl : L ⟶ C :=
    SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion Y Kᶜ)) (ModuleCat.of ℚ ℚ)
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ n)).mp inferInstance h
  let j := (ComplexShape.down ℕ).next n
  obtain ⟨z, hz⟩ : ∃ z : C.X n, (πP.f n).hom z = (Q.iCycles n).hom c :=
    C_relativeChainProjection_surjective P n ((Q.iCycles n).hom c)
  have hdc : (Q.d n j).hom ((Q.iCycles n).hom c) = 0 := by
    have h2 := congrArg (fun q => q.hom c) (Q.iCycles_d n j)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using h2
  have hrel : (Q.d n j).hom ((πP.f n).hom z) = 0 := (congrArg (Q.d n j).hom hz).trans hdc
  have hdz : (πP.f j).hom ((C.d n j).hom z) = 0 := by
    have h1 := congrArg (fun q => q.hom z) (πP.comm n j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact h1.symm.trans hrel
  have hπincl : ∀ k (b : L.X k), (πP.f k).hom ((incl.f k).hom b) = 0 := by
    intro k b
    have h0 := congrArg (fun g => (g.f k).hom b)
      (cokernel.condition ((chainPairFunctor ℚ).obj P).hom)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply] at h0
    exact h0
  have hclass : ∀ (x : C.X n) (hx : (Q.d n j).hom ((πP.f n).hom x) = 0),
      (πP.f n).hom x = (Q.iCycles n).hom c →
      KleimanProductCoordinatePart1.hc9kc_chainClass P n x hx = (Q.homologyπ n).hom c := fun x hx hxc =>
    KleimanProductCoordinatePart1.hc9kc_chainClass_eq_homologyπ P n x hx c hxc.symm
  by_cases hn : (ComplexShape.down ℕ).Rel n j
  · obtain ⟨b, hb⟩ : ∃ b : L.X j, (incl.f j).hom b = (C.d n j).hom z :=
      C_relativeChainProjection_exact P j _ hdz
    have hmono : Mono ((chainPairFunctor ℚ).obj P).hom := relativeChainMap_mono ℚ P
    have hinj : ∀ k, Function.Injective (incl.f k).hom := fun k =>
      (ModuleCat.mono_iff_injective (((chainPairFunctor ℚ).obj P).hom.f k)).mp inferInstance
    have hbcycle : (L.d j ((ComplexShape.down ℕ).next j)).hom b = 0 := by
      apply hinj
      have hc1 := congrArg (fun q => q.hom b) (incl.comm j ((ComplexShape.down ℕ).next j))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc1
      rw [← hc1, map_zero, hb]
      have hdd := congrArg (fun q => q.hom z) (C.d_comp_d n j ((ComplexShape.down ℕ).next j))
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using hdd
    let G : ι → Set (TopCat.of ↥Kᶜ) := fun i => {y : ↥Kᶜ | y.1 ∈ F i}
    have hGopen : ∀ i, IsOpen (G i) := fun i => (hopen i).preimage continuous_subtype_val
    have hGcover : ⋃ i, G i = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have hy : y.1 ∈ ⋃ i, F i := by rw [hcover]; exact y.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    let e := coverSmallRationalChainHomotopyEquiv_of_openCover (TopCat.of ↥Kᶜ) G hGopen hGcover
    have he : e.hom = coverSmallRationalSingularChainInclusion (TopCat.of ↥Kᶜ) G :=
      coverSmallRationalChainHomotopyEquiv_of_openCover_hom _ _ _ _
    let H := e.homotopyInvHomId
    have hcomm := congrArg (fun g => g.hom b) (H.comm j)
    rw [prevD_eq _ hn] at hcomm
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.id_f, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at hcomm
    have hnext : (dNext j H.hom).hom b = 0 := by
      change (H.hom _ j).hom ((L.d j _).hom b) = 0
      rw [hbcycle, map_zero]
    rw [hnext, zero_add] at hcomm
    let a := (H.hom j n).hom b
    have hx0 : (πP.f n).hom (z + (incl.f n).hom a) = (Q.iCycles n).hom c := by
      rw [map_add, hπincl, add_zero, hz]
    have hx1 : (Q.d n j).hom ((πP.f n).hom (z + (incl.f n).hom a)) = 0 := by
      rw [hx0]
      exact hdc
    refine ⟨z + (incl.f n).hom a, hx1, hclass _ hx1 hx0, ?_⟩
    change (C.d n j).hom (z + (incl.f n).hom a) ∈ _
    rw [map_add, ← hb]
    have hc2 := congrArg (fun q => q.hom a) (incl.comm n j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc2
    rw [hc2, ← map_add, add_comm]
    change (incl.f j).hom ((L.d n j).hom a + b) ∈ _
    rw [← hcomm, he]
    exact hc9kc_smallInclusion_mem Y K F j _
  · have hx0 : (πP.f n).hom z = (Q.iCycles n).hom c := hz
    refine ⟨z, hrel, hclass _ hrel hx0, ?_⟩
    change (C.d n j).hom z ∈ _
    rw [C.shape n j hn, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-! ## Cochain-level facts used for associativity -/

open scoped Simplicial in
private theorem hc9kc_frontFace_mem (Y : TopCat.{0}) {p q : ℕ}
    (σ : (TopCat.toSSet.obj Y) _⦋p + q⦌) (A : Set Y)
    (hσ : ∀ t, Y.toSSetObjEquiv _ σ t ∈ A) :
    ∀ t, Y.toSSetObjEquiv _ (frontFace (TopCat.toSSet.obj Y) (p := p) (q := q) σ) t ∈ A :=
  fun _ => hσ _

open scoped Simplicial in
private theorem hc9kc_backFace_mem (Y : TopCat.{0}) {p q : ℕ}
    (σ : (TopCat.toSSet.obj Y) _⦋p + q⦌) (A : Set Y)
    (hσ : ∀ t, Y.toSSetObjEquiv _ σ t ∈ A) :
    ∀ t, Y.toSSetObjEquiv _ (backFace (TopCat.toSSet.obj Y) (p := p) (q := q) σ) t ∈ A :=
  fun _ => hσ _

open scoped Simplicial in
/-- A relative cochain vanishes on a simplex lying in the subspace. -/
private theorem hc9kc_relativeCochain_simplex_zero (Y : TopCat.{0}) (B : Set Y) (k : ℕ)
    (v : RelativeCochain ℚ (TopPair.ofSubset (X := Y) B) k)
    (σ : (TopCat.toSSet.obj Y) _⦋k⦌) (hσ : ∀ t, Y.toSSetObjEquiv _ σ t ∈ B) :
    relativeCochainToAbsolute ℚ (TopPair.ofSubset (X := Y) B) k v (chainOfSimplex ℚ σ) = 0 := by
  let τ := ((TopCat.of ↥B).toSSetObjEquiv _).symm
    ⟨fun t => ⟨Y.toSSetObjEquiv _ σ t, hσ t⟩, by fun_prop⟩
  have hτ : (TopCat.toSSet.map (TopPair.ofSubset (X := Y) B).map).app _ τ = σ := by
    apply (Y.toSSetObjEquiv _).injective
    rfl
  have h := LinearMap.congr_fun
    (cochainMap_relativeCochainToAbsolute_eq_zero ℚ (TopPair.ofSubset (X := Y) B) k v)
    (chainOfSimplex ℚ τ)
  simpa only [cochainMap_apply, chainOfSimplex_map, hτ, LinearMap.zero_apply] using h

open scoped Simplicial in
/-- A simplex lying in either complement maps to zero in the small quotient. -/
private theorem hc9kc_smallProjection_simplex_zero (Y : TopCat.{0})
    (S T : Set Y) {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (b : Bool)
    (hσ : ∀ t, Y.toSSetObjEquiv _ σ t ∈ ccm13_complementFamily Y S T b) :
    ((ccm14_smallProjection Y S T).f n).hom (chainOfSimplex ℚ σ) = 0 := by
  have hmem : σ ∈ (coverSmallSingularSubcomplex Y
      (ccm13_complementFamily Y S T)).obj (.op (.mk n)) := by
    apply (mem_coverSmallSingularSubcomplex_iff_exists_preimage Y _ σ).mpr
    let τ := ((TopCat.of (ccm13_complementFamily Y S T b)).toSSetObjEquiv _).symm
      ⟨fun t => ⟨Y.toSSetObjEquiv _ σ t, hσ t⟩, by fun_prop⟩
    refine ⟨b, τ, ?_⟩
    apply (Y.toSSetObjEquiv _).injective
    rfl
  let τ : (coverSmallSingularSubcomplex Y (ccm13_complementFamily Y S T) : SSet) _⦋n⦌ :=
    ⟨σ, hmem⟩
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (cokernel.condition (ccm14_smallInclusion Y S T)))
    (chainOfSimplex ℚ τ)
  change ((ccm14_smallProjection Y S T).f n).hom
    (((ccm14_smallInclusion Y S T).f n).hom (chainOfSimplex ℚ τ)) = 0 at h
  have hi : (coverSmallSingularSubcomplex Y
      (ccm13_complementFamily Y S T)).ι.app _ τ = σ := rfl
  simpa only [ccm14_smallInclusion, coverSmallRationalSingularChainInclusion,
    chainOfSimplex_map, hi] using h

/-- A relative cocycle precomposed with any incoming differential vanishes. -/
private theorem hc9kc_cocycle_comp_d (Y : TopCat.{0}) (B : Set Y) (k i : ℕ)
    (w : LinearMap.ker (ccm15_relativeDual Y B k).g.hom) :
    (w.1 : Module.Dual ℚ (((relativeChainFunctor ℚ).obj (TopPair.ofSubset Bᶜ)).X k)).comp
      (((relativeChainFunctor ℚ).obj (TopPair.ofSubset Bᶜ)).d i k).hom = 0 := by
  by_cases hrel : (ComplexShape.down ℕ).Rel i k
  · obtain rfl := (ComplexShape.down ℕ).prev_eq' hrel
    exact w.2
  · rw [HomologicalComplex.shape _ _ _ hrel, ModuleCat.hom_zero, LinearMap.comp_zero]

/-- The absolute lift of a relative cocycle is a cocycle. -/
private theorem hc9kc_coboundary_cocycle (Y : TopCat.{0}) (B : Set Y) (k : ℕ)
    (w : LinearMap.ker (ccm15_relativeDual Y B k).g.hom) :
    coboundary ℚ k (relativeCochainToAbsolute ℚ (TopPair.ofSubset Bᶜ) k w.1) = 0 := by
  ext c
  rw [coboundary_apply, relativeCochainToAbsolute_apply, ← relativeBoundary_projection]
  exact LinearMap.congr_fun (hc9kc_cocycle_comp_d Y B k (k + 1) w) _

/-- A representative of a relative cup differs from the Alexander--Whitney lift of the
factors by the coboundary of a cochain vanishing on both complements. -/
private theorem hc9kc_relativeCup_cochain (Y : TopCat.{0}) (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (r : LinearMap.ker (ccm15_relativeDual Y ((S ⊓ T : Closeds Y) : Set Y) (p + q)).g.hom)
    (hr : KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj
        (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)) (p + q) r =
      ccm15_relativeCup Y S T p q
        (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v)) :
    ∃ e : Module.Dual ℚ (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X
        ((ComplexShape.down ℕ).next (p + q))),
      (∀ σ (b : Bool), (∀ t, Y.toSSetObjEquiv _ σ t ∈ ccm13_complementFamily Y S T b) →
        e (chainOfSimplex ℚ σ) = 0) ∧
      relativeCochainToAbsolute ℚ _ (p + q) r.1 =
        ccm13_relativeCupLift Y S T p q u.1 v.1 +
          e.comp (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d (p + q)
            ((ComplexShape.down ℕ).next (p + q))).hom := by
  let n := p + q
  let Qs := ccm14_smallRelativeComplex Y S T
  let proj := ccm14_smallProjection Y S T
  have h1 := hr.trans (hc9kc_relativeCup_class Y S T p q u v)
  have hA := KleimanProductCoordinatePart1.hc9kc_dualClass_naturality (ccm14_relativeComparison Y S T) n r
  have hB := hc9kc_comparison_transport Y S T n
    ((ccm15_smallDual Y S T n).moduleCatHomologyClass (ccm15_cycleCup Y S T p q u v))
  have h2 := hA.symm.trans ((congrArg (HomologicalComplex.homologyMap
    (HomologicalComplex.linearDualMap (ccm14_relativeComparison Y S T)) n) h1).trans hB)
  have h3 := (KleimanProductCoordinatePart1.hc9kc_dualEquiv Qs n).injective h2
  have hinj : Function.Injective ((Qs.sc n).linearDual.moduleCatHomologyIso.inv.hom) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h4 := (Submodule.Quotient.eq _).mp (hinj h3)
  obtain ⟨e', he0⟩ := h4
  let e0 : Module.Dual ℚ (Qs.X ((ComplexShape.down ℕ).next n)) := e'
  refine ⟨e0.comp (proj.f ((ComplexShape.down ℕ).next n)).hom, ?_, ?_⟩
  · intro σ b hσ
    change e0 ((proj.f _).hom (chainOfSimplex ℚ σ)) = 0
    rw [hc9kc_smallProjection_simplex_zero Y S T σ b hσ, map_zero]
  · ext y
    have hv := congrArg (fun z => (z.1 : Module.Dual ℚ (Qs.X n)) ((proj.f n).hom y)) he0
    simp only [Submodule.coe_sub] at hv
    have hcomp := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
      (cokernel.π_desc _ (relativeChainProjection ℚ
        (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ))
        _ : ccm14_smallProjection Y S T ≫ ccm14_relativeComparison Y S T = _)) y
    have hcup := LinearMap.congr_fun (ccm15_smallCup_projection Y S T p q u.1 v.1) y
    have hd := ConcreteCategory.congr_hom (proj.comm n ((ComplexShape.down ℕ).next n)) y
    change (relativeCochainToAbsolute ℚ _ n r.1) y =
      ccm13_relativeCupLift Y S T p q u.1 v.1 y +
        e0 ((proj.f _).hom ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d n
          ((ComplexShape.down ℕ).next n)).hom y))
    change (Qs.d n _).hom ((proj.f n).hom y) = (proj.f _).hom
      ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d n _).hom y) at hd
    rw [← hd, ← hcup]
    let r1 : Module.Dual ℚ (((relativeChainFunctor ℚ).obj
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).X n) := r.1
    change r1 (((relativeChainProjection ℚ _).f n).hom y) = _
    have hc' : r1 (((ccm14_relativeComparison Y S T).f n).hom ((proj.f n).hom y)) =
        r1 (((relativeChainProjection ℚ _).f n).hom y) := congrArg r1 hcomp
    change e0 ((Qs.d n _).hom ((proj.f n).hom y)) =
      r1 (((ccm14_relativeComparison Y S T).f n).hom ((proj.f n).hom y)) -
        ccm14_smallRelativeCup Y S T p q u.1 v.1 ((proj.f n).hom y) at hv
    rw [hv, hc']
    change _ = ccm14_smallRelativeCup Y S T p q u.1 v.1 ((proj.f n).hom y) + _
    ring

open scoped Simplicial in
/-- A cup with the coboundary of a cochain in the first slot vanishes on a chain whose
boundary is small, when each cover member kills one of the two factors. -/
private theorem hc9kc_cup_coboundary_left_zero (Y : TopCat.{0}) {ι : Type}
    (F : ι → Set Y) (n j k : ℕ)
    (e : Module.Dual ℚ (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X j))
    (w : Cochain ℚ (TopCat.toSSet.obj Y) k) (hw : coboundary ℚ k w = 0)
    (hF : ∀ i, (∀ σ : (TopCat.toSSet.obj Y) _⦋j⦌, (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) →
        e (chainOfSimplex ℚ σ) = 0) ∨
      (∀ σ : (TopCat.toSSet.obj Y) _⦋k⦌, (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) →
        w (chainOfSimplex ℚ σ) = 0))
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X (n + k))
    (hx : ∀ m, (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d (n + k) m).hom x ∈
      KleimanProductCoordinatePart1.hc9kc_smallSpan Y F m) :
    cupCochain Y n k
      (e.comp (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d n j).hom) w x = 0 := by
  let C := (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)
  by_cases hrel : (ComplexShape.down ℕ).Rel n j
  · have hn : n = j + 1 := hrel.symm
    subst hn
    change cupCochain Y (j + 1) k (coboundary ℚ j e) w x = 0
    have hL := coboundary_cupCochain Y j k e w
    rw [hw, map_zero, smul_zero, add_zero] at hL
    let y := (C.XIsoOfEq (by omega : j + k + 1 = j + 1 + k)).inv.hom x
    have hxy : x = reassocChain ℚ j k y := by
      change x = (C.XIsoOfEq _).hom.hom ((C.XIsoOfEq _).inv.hom x)
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]
      rfl
    rw [hxy, ← LinearMap.comp_apply, ← hL, coboundary_apply]
    have hmem : boundary ℚ (j + k) y ∈ KleimanProductCoordinatePart1.hc9kc_smallSpan Y F (j + k) := by
      have h1 := hx (j + k)
      rw [hxy] at h1
      change (C.d (j + 1 + k) (j + k)).hom ((C.XIsoOfEq _).hom.hom y) ∈ _ at h1
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.XIsoOfEq_hom_comp_d] at h1
      exact h1
    apply KleimanProductCoordinatePart1.hc9kc_smallSpan_le_ker Y F (j + k) (cupCochain Y j k e w) _ hmem
    intro σ i hσ
    rw [cupCochain_apply_simplex]
    rcases hF i with h | h
    · rw [h _ (hc9kc_frontFace_mem Y σ (F i) hσ), zero_mul]
    · rw [h _ (hc9kc_backFace_mem Y σ (F i) hσ), mul_zero]
  · rw [C.shape n j hrel, ModuleCat.hom_zero, LinearMap.comp_zero, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]

open scoped Simplicial in
/-- A cup with the coboundary of a cochain in the second slot vanishes on a chain whose
boundary is small, when each cover member kills one of the two factors. -/
private theorem hc9kc_cup_coboundary_right_zero (Y : TopCat.{0}) {ι : Type}
    (F : ι → Set Y) (a n j : ℕ)
    (u : Cochain ℚ (TopCat.toSSet.obj Y) a) (hu : coboundary ℚ a u = 0)
    (f : Module.Dual ℚ (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X j))
    (hF : ∀ i, (∀ σ : (TopCat.toSSet.obj Y) _⦋a⦌, (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) →
        u (chainOfSimplex ℚ σ) = 0) ∨
      (∀ σ : (TopCat.toSSet.obj Y) _⦋j⦌, (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) →
        f (chainOfSimplex ℚ σ) = 0))
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X (a + n))
    (hx : ∀ m, (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d (a + n) m).hom x ∈
      KleimanProductCoordinatePart1.hc9kc_smallSpan Y F m) :
    cupCochain Y a n u
      (f.comp (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d n j).hom) x = 0 := by
  let C := (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)
  by_cases hrel : (ComplexShape.down ℕ).Rel n j
  · have hn : n = j + 1 := hrel.symm
    subst hn
    change cupCochain Y a (j + 1) u (coboundary ℚ j f) x = 0
    have hL := coboundary_cupCochain Y a j u f
    rw [hu, map_zero, LinearMap.zero_apply, LinearMap.zero_comp, zero_add] at hL
    have hv := LinearMap.congr_fun hL x
    rw [coboundary_apply, LinearMap.smul_apply, smul_eq_mul] at hv
    have hmem : boundary ℚ (a + j) x ∈ KleimanProductCoordinatePart1.hc9kc_smallSpan Y F (a + j) := hx (a + j)
    have h0 : cupCochain Y a j u f (boundary ℚ (a + j) x) = 0 := by
      apply KleimanProductCoordinatePart1.hc9kc_smallSpan_le_ker Y F (a + j) (cupCochain Y a j u f) _ hmem
      intro σ i hσ
      rw [cupCochain_apply_simplex]
      rcases hF i with h | h
      · rw [h _ (hc9kc_frontFace_mem Y σ (F i) hσ), zero_mul]
      · rw [h _ (hc9kc_backFace_mem Y σ (F i) hσ), mul_zero]
    rw [h0] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · rw [C.shape n j hrel, ModuleCat.hom_zero, LinearMap.comp_zero, map_zero,
      LinearMap.zero_apply]

/-! ## Associativity of the relative cup -/

/-- Transport of a relative class along an equality of degrees.
Source: equality of degrees in `RelativeCohomology`. -/
def hc9kc_cast {P : TopPair.{0}} {m n : ℕ} (h : m = n) (u : RelativeCohomology ℚ P m) :
    RelativeCohomology ℚ P n :=
  h ▸ u

/-- Transport along `rfl` is the identity. -/
example (u : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of PUnit) Set.univ) 0) :
    hc9kc_cast rfl u = u := rfl

/-- The identity map of pairs enlarging the support from `A` to `B`.
Source: Hatcher, Algebraic Topology, §3.2, naturality of relative cohomology in the pair. -/
def hc9kc_supportMap (Y : TopCat.{0}) (A B : Set Y) (h : A ⊆ B) :
    TopPair.ofSubset (X := Y) Bᶜ ⟶ TopPair.ofSubset (X := Y) Aᶜ :=
  TopPair.ofSubsetHom (𝟙 Y) (fun _ hy hA => hy (h hA))

/-- Enlarging the empty support on a point. -/
example : TopPair.ofSubset (X := TopCat.of PUnit) (Set.univ : Set PUnit)ᶜ ⟶
    TopPair.ofSubset (X := TopCat.of PUnit) (∅ : Set PUnit)ᶜ :=
  hc9kc_supportMap (TopCat.of PUnit) ∅ Set.univ (Set.empty_subset _)

private theorem hc9kc_chainClass_congr (P : TopPair.{0}) (n : ℕ)
    (c c' : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0)
    (hc' : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c') = 0)
    (h : c = c') :
    KleimanProductCoordinatePart1.hc9kc_chainClass P n c hc = KleimanProductCoordinatePart1.hc9kc_chainClass P n c' hc' := by
  subst h
  rfl

private theorem hc9kc_chainClass_supportMap (Y : TopCat.{0}) (A B : Set Y) (h : A ⊆ B)
    (n : ℕ) (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hx : (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := Y) Bᶜ)).d n
        ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) Bᶜ)).f n).hom x) = 0)
    (hx' : (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := Y) Aᶜ)).d n
        ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) Aᶜ)).f n).hom x) = 0) :
    relativeHomologyMap ℚ n (hc9kc_supportMap Y A B h) (KleimanProductCoordinatePart1.hc9kc_chainClass _ n x hx) =
      KleimanProductCoordinatePart1.hc9kc_chainClass _ n x hx' := by
  unfold KleimanProductCoordinatePart1.hc9kc_chainClass
  refine (ShortComplex.moduleCatHomologyClass_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map
      ((relativeChainFunctor ℚ).map (hc9kc_supportMap Y A B h))) _).trans ?_
  congr 1
  apply Subtype.ext
  have hn := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ)
      (hc9kc_supportMap Y A B h))) x
  have hid : TopPair.Hom.fst (hc9kc_supportMap Y A B h) = 𝟙 Y := rfl
  rw [hid] at hn
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at hn
  exact hn

private theorem hc9kc_chainClass_cast (P : TopPair.{0}) {m n : ℕ} (h : m = n)
    (x : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X m)
    (hx : (((relativeChainFunctor ℚ).obj P).d m ((ComplexShape.down ℕ).next m)).hom
      (((relativeChainProjection ℚ P).f m).hom x) = 0)
    (hx' : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom
        ((((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq h).hom.hom x))
          = 0) :
    h ▸ KleimanProductCoordinatePart1.hc9kc_chainClass P m x hx = KleimanProductCoordinatePart1.hc9kc_chainClass P n
      ((((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq h).hom.hom x)
        hx' := by
  subst h
  apply hc9kc_chainClass_congr
  rw [HomologicalComplex.XIsoOfEq_rfl]
  rfl

private theorem hc9kc_pairing_degree_cast {P : TopPair.{0}} {m n : ℕ}
    (h : m = n) (u : RelativeCohomology ℚ P n) (z : RelativeHomology ℚ P m) :
    relativeCohomologyEquivDualHomology ℚ P m (h.symm ▸ u) z =
      relativeCohomologyEquivDualHomology ℚ P n u (h ▸ z) := by
  subst n
  rfl

private theorem hc9kc_pairing_cast_chainClass {P : TopPair.{0}} {m n : ℕ}
    (h : m = n) (u : RelativeCohomology ℚ P n)
    (x : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X m)
    (hx : (((relativeChainFunctor ℚ).obj P).d m ((ComplexShape.down ℕ).next m)).hom
      (((relativeChainProjection ℚ P).f m).hom x) = 0)
    (hx' : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom
        ((((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq h).hom.hom x))
          = 0) :
    relativeCohomologyEquivDualHomology ℚ P m (hc9kc_cast h.symm u) (KleimanProductCoordinatePart1.hc9kc_chainClass P m x hx) =
      relativeCohomologyEquivDualHomology ℚ P n u (KleimanProductCoordinatePart1.hc9kc_chainClass P n
        ((((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq h).hom.hom x)
          hx') := by
  subst h
  congr 1

theorem KleimanProductCoordinatePart1.hc9kc_small_all (Y : TopCat.{0}) {ι : Type} (F : ι → Set Y) (N : ℕ)
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X N)
    (hx : (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N
      ((ComplexShape.down ℕ).next N)).hom x ∈ KleimanProductCoordinatePart1.hc9kc_smallSpan Y F ((ComplexShape.down ℕ).next N)) :
    ∀ m, (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N m).hom x ∈
      KleimanProductCoordinatePart1.hc9kc_smallSpan Y F m := by
  intro m
  by_cases hrel : (ComplexShape.down ℕ).Rel N m
  · obtain rfl := (ComplexShape.down ℕ).next_eq' hrel
    exact hx
  · rw [HomologicalComplex.shape _ _ _ hrel, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem KleimanProductCoordinatePart1.hc9kc_small_cast (Y : TopCat.{0}) {ι : Type} (F : ι → Set Y) {N N' : ℕ}
    (h : N = N') (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X N)
    (hx : ∀ m, (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N m).hom x ∈
      KleimanProductCoordinatePart1.hc9kc_smallSpan Y F m) :
    ∀ m, (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N' m).hom
      ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq h).hom.hom x) ∈
        KleimanProductCoordinatePart1.hc9kc_smallSpan Y F m := by
  subst h
  intro m
  rw [HomologicalComplex.XIsoOfEq_rfl]
  exact hx m

theorem KleimanProductCoordinatePart1.hc9kc_small_cycle (Y : TopCat.{0}) (S T : Set Y) {ι : Type}
    (F : ι → Set Y) (hF : ∀ i, ∃ b, F i ⊆ ccm13_complementFamily Y S T b) (N : ℕ)
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X N)
    (hx : ∀ m, (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N m).hom x ∈
      KleimanProductCoordinatePart1.hc9kc_smallSpan Y F m) :
    ((ccm14_smallRelativeComplex Y S T).d N ((ComplexShape.down ℕ).next N)).hom
      (((ccm14_smallProjection Y S T).f N).hom x) = 0 := by
  have hd := ConcreteCategory.congr_hom
    ((ccm14_smallProjection Y S T).comm N ((ComplexShape.down ℕ).next N)) x
  change ((ccm14_smallRelativeComplex Y S T).d N _).hom
      (((ccm14_smallProjection Y S T).f N).hom x) =
    ((ccm14_smallProjection Y S T).f _).hom
      ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N _).hom x) at hd
  rw [hd]
  refine KleimanProductCoordinatePart1.hc9kc_smallSpan_le_ker Y F _ ((ccm14_smallProjection Y S T).f _).hom
    (fun σ i hσ => ?_) (hx _)
  obtain ⟨b, hb⟩ := hF i
  exact hc9kc_smallProjection_simplex_zero Y S T σ b (fun t => hb (hσ t))

open scoped Simplicial in
/-- Associativity of the relative cup, with the supports and degrees reassociated.
Source: Hatcher, *Algebraic Topology*, §3.2, associativity of relative cup products. -/
theorem hc9kc_relativeCup_assoc (Y : TopCat.{0}) (S T W : Closeds Y) (a b c : ℕ)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) a)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) b)
    (X : RelativeCohomology ℚ (TopPair.ofSubset (W : Set Y)ᶜ) c) :
    relativeCohomologyMap ℚ (a + b + c)
      (hc9kc_supportMap Y ((S ⊓ T ⊓ W : Closeds Y) : Set Y) ((S ⊓ (T ⊓ W) : Closeds Y) : Set Y)
        (fun y hy => by
          simp only [Closeds.coe_inf, Set.mem_inter_iff] at hy ⊢
          tauto))
      (ccm15_relativeCup Y (S ⊓ T) W (a + b) c (ccm15_relativeCup Y S T a b U V) X) =
    hc9kc_cast (Nat.add_assoc a b c).symm
      (ccm15_relativeCup Y S (T ⊓ W) a (b + c) U (ccm15_relativeCup Y T W b c V X)) := by
  obtain ⟨u, rfl⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective _ a U
  obtain ⟨v, rfl⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective _ b V
  obtain ⟨w, rfl⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective _ c X
  obtain ⟨r, hr⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective _ (a + b)
    (ccm15_relativeCup Y S T a b (KleimanProductCoordinatePart1.hc9kc_dualClass _ a u) (KleimanProductCoordinatePart1.hc9kc_dualClass _ b v))
  obtain ⟨s, hs⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective _ (b + c)
    (ccm15_relativeCup Y T W b c (KleimanProductCoordinatePart1.hc9kc_dualClass _ b v) (KleimanProductCoordinatePart1.hc9kc_dualClass _ c w))
  obtain ⟨e, he, hre⟩ := hc9kc_relativeCup_cochain Y S T a b u v r hr
  obtain ⟨f, hf, hsf⟩ := hc9kc_relativeCup_cochain Y T W b c v w s hs
  rw [← hr, ← hs]
  apply (relativeCohomologyEquivDualHomology ℚ _ (a + b + c)).injective
  apply LinearMap.ext
  intro h
  let F : Fin 3 → Set Y := ![(S : Set Y)ᶜ, (T : Set Y)ᶜ, (W : Set Y)ᶜ]
  have hopen : ∀ i, IsOpen (F i) := by
    intro i
    fin_cases i
    · exact S.isClosed.isOpen_compl
    · exact T.isClosed.isOpen_compl
    · exact W.isClosed.isOpen_compl
  have hcover : ⋃ i, F i = ((S ⊓ (T ⊓ W) : Closeds Y) : Set Y)ᶜ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Closeds.coe_inf, Set.mem_inter_iff,
      not_and_or, Fin.exists_fin_succ, Fin.exists_fin_zero, F, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    tauto
  obtain ⟨x, hx, rfl, hsmall⟩ := KleimanProductCoordinatePart1.hc9kc_exists_small_representative Y _ F hopen hcover
    (a + b + c) h
  have hsm := KleimanProductCoordinatePart1.hc9kc_small_all Y F _ x hsmall
  -- the left side
  have hFL : ∀ i, ∃ bb, F i ⊆ ccm13_complementFamily Y
      ((S ⊓ T : Closeds Y) : Set Y) (W : Set Y) bb := by
    intro i
    fin_cases i
    · exact ⟨false, fun y hy hST => hy hST.1⟩
    · exact ⟨false, fun y hy hST => hy hST.2⟩
    · exact ⟨true, fun y hy => hy⟩
  have hxL := KleimanProductCoordinatePart1.hc9kc_small_cycle Y _ _ F hFL _ x hsm
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap,
    hc9kc_chainClass_supportMap Y _ _ _ _ x hx
      (KleimanProductCoordinatePart1.hc9kc_relativeCycle_of_small Y (S ⊓ T) W _ x hxL),
    KleimanProductCoordinatePart1.hc9kc_relativeCup_eval Y (S ⊓ T) W (a + b) c r w x hxL]
  -- the right side
  have hFR : ∀ i, ∃ bb, F i ⊆ ccm13_complementFamily Y (S : Set Y)
      ((T ⊓ W : Closeds Y) : Set Y) bb := by
    intro i
    fin_cases i
    · exact ⟨false, fun y hy => hy⟩
    · exact ⟨true, fun y hy hTW => hy hTW.1⟩
    · exact ⟨true, fun y hy hTW => hy hTW.2⟩
  let x' := (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq
    (Nat.add_assoc a b c)).hom.hom x
  have hsm' := KleimanProductCoordinatePart1.hc9kc_small_cast Y F (Nat.add_assoc a b c) x hsm
  have hxR := KleimanProductCoordinatePart1.hc9kc_small_cycle Y _ _ F hFR _ x' hsm'
  refine Eq.trans ?_ (hc9kc_pairing_cast_chainClass
    (P := TopPair.ofSubset (X := Y) ((S ⊓ (T ⊓ W) : Closeds Y) : Set Y)ᶜ)
    (Nat.add_assoc a b c) _ x hx (KleimanProductCoordinatePart1.hc9kc_relativeCycle_of_small Y S (T ⊓ W) _ x' hxR)).symm
  refine Eq.trans ?_ (KleimanProductCoordinatePart1.hc9kc_relativeCup_eval Y S (T ⊓ W) a (b + c) u s x' hxR).symm
  unfold ccm13_relativeCupLift
  rw [hre, hsf, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
  have hFe : ∀ i, (∀ σ : (TopCat.toSSet.obj Y) _⦋(ComplexShape.down ℕ).next (a + b)⦌,
      (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) → e (chainOfSimplex ℚ σ) = 0) ∨
      (∀ σ : (TopCat.toSSet.obj Y) _⦋c⦌, (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) →
        relativeCochainToAbsolute ℚ (TopPair.ofSubset (W : Set Y)ᶜ) c w.1
          (chainOfSimplex ℚ σ) = 0) := by
    intro i
    fin_cases i
    · exact Or.inl fun σ hσ => he σ false hσ
    · exact Or.inl fun σ hσ => he σ true hσ
    · exact Or.inr fun σ hσ => hc9kc_relativeCochain_simplex_zero Y _ c w.1 σ hσ
  have hFf : ∀ i, (∀ σ : (TopCat.toSSet.obj Y) _⦋a⦌, (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) →
        relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set Y)ᶜ) a u.1
          (chainOfSimplex ℚ σ) = 0) ∨
      (∀ σ : (TopCat.toSSet.obj Y) _⦋(ComplexShape.down ℕ).next (b + c)⦌,
      (∀ t, Y.toSSetObjEquiv _ σ t ∈ F i) → f (chainOfSimplex ℚ σ) = 0) := by
    intro i
    fin_cases i
    · exact Or.inl fun σ hσ => hc9kc_relativeCochain_simplex_zero Y _ a u.1 σ hσ
    · exact Or.inr fun σ hσ => hf σ false hσ
    · exact Or.inr fun σ hσ => hf σ true hσ
  change _ = cupCochain Y a (b + c) (relativeCochainToAbsolute ℚ _ a u.1)
      (ccm13_relativeCupLift Y T W b c v.1 w.1) x' +
    cupCochain Y a (b + c) (relativeCochainToAbsolute ℚ _ a u.1)
      (f.comp (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d (b + c)
        ((ComplexShape.down ℕ).next (b + c))).hom) x'
  rw [hc9kc_cup_coboundary_left_zero Y F (a + b) _ c e _ (hc9kc_coboundary_cocycle Y W c w)
      hFe x hsm, add_zero,
    hc9kc_cup_coboundary_right_zero Y F a (b + c) _ _ (hc9kc_coboundary_cocycle Y S a u) f
      hFf x' hsm', add_zero]
  unfold ccm13_relativeCupLift
  rw [cupCochain_assoc]
  rfl

end HodgeLean.Adapters
