module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5DenseCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5PrimeNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCup
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SchemeProductCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5EnlargedNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ExteriorSupportEq
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SmoothPairs
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCycle
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartOffSupport
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartZero
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartDimension
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Inverse
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Image
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartComparison

@[expose] public section

/-! # Exterior product normalization comparison
-/
noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

theorem a3b5_exterior_isCycleClass_aux
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p] (u v : Y) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (SV SW : Closeds (a3b4_an p))
    (hSV : (SV : Set (a3b4_an p)) ⊆
      a3b4_cycleSupport p (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance))
    (hSW : (SW : Set (a3b4_an p)) ⊆
      a3b4_cycleSupport p (a3b3_imageCycle (ccm3_primeIdeal Y v).subschemeι inferInstance))
    (βV : RelativeCohomology ℚ (TopPair.ofSubset (SV : Set (a3b4_an p))ᶜ) (2 * cV))
    (βW : RelativeCohomology ℚ (TopPair.ofSubset (SW : Set (a3b4_an p))ᶜ) (2 * cW))
    (hβV : a3b4_IsCycleClass p (a3b3_imageCycle (ccm3_primeIdeal Y u).subschemeι inferInstance)
      cV (a3b5_enlarge hSV (2 * cV) βV))
    (hβW : a3b4_IsCycleClass p (a3b3_imageCycle (ccm3_primeIdeal Y v).subschemeι inferInstance)
      cW (a3b5_enlarge hSW (2 * cW) βW))
    (h : 2 * cV + 2 * cW = 2 * (cV + cW)) :
    ∃ hS : (((SV.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p)
            rfl).hom.continuous) ⊓
          (SW.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
            pullback.condition.symm).hom.continuous) :
          Closeds (a3b4_an (pullback.fst p p ≫ p))) : Set (a3b4_an (pullback.fst p p ≫ p))) ⊆
        a3b4_cycleSupport (pullback.fst p p ≫ p)
          (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance),
      a3b4_IsCycleClass (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) (cV + cW)
        (a3b5_enlarge hS (2 * (cV + cW))
          (h ▸ ccm15_relativeCup (a3b4_an (pullback.fst p p ≫ p))
            (SV.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p)
              rfl).hom.continuous)
            (SW.preimage (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
              pullback.condition.symm).hom.continuous) (2 * cV) (2 * cW)
            (relativeCohomologyMap ℚ (2 * cV) (ccm17_preimagePair _ _
              (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom SV) βV)
            (relativeCohomologyMap ℚ (2 * cW) (ccm17_preimagePair _ _
              (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p)
                pullback.condition.symm).hom SW) βW))) := by
  haveI : IsIntegral (Over.mk p).left := inferInstanceAs (IsIntegral Y)
  haveI : IsNoetherian (Over.mk p).left := inferInstanceAs (IsNoetherian Y)
  haveI : Smooth (Over.mk p).hom := inferInstanceAs (Smooth p)
  haveI : IsSeparated (Over.mk p).hom := inferInstanceAs (IsSeparated p)
  have hSVeq := a3b5_prime_normalized_support_eq (Over.mk p) u cV hcV SV hSV βV hβV
  have hSWeq := a3b5_prime_normalized_support_eq (Over.mk p) v cW hcW SW hSW βW hβW
  have hReq := a3b5_exterior_support_eq u v SV SW hSVeq hSWeq
  let a := (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl).hom
  let b := (a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p) pullback.condition.symm).hom
  let R := SV.preimage a.continuous ⊓ SW.preimage b.continuous
  let γ := a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance
  let f := cycleComponentι Y u ≫ p
  let g := cycleComponentι Y v ≫ p
  let i : Over.mk f ⟶ Over.mk p := Over.homMk (cycleComponentι Y u) rfl
  let j : Over.mk g ⟶ Over.mk p := Over.homMk (cycleComponentι Y v) rfl
  let D : Set (a3b4_an (pullback.fst p p ≫ p)) := {x |
    ∃ (z : ComplexPoint (openScheme (Over.mk f) f.smoothLocus))
      (w : ComplexPoint (openScheme (Over.mk g) g.smoothLocus)),
      a x = Point.map i (Point.map (openInclusion (Over.mk f) f.smoothLocus) z) ∧
      b x = Point.map j (Point.map (openInclusion (Over.mk g) g.smoothLocus) w)}
  have hDS : D ⊆ a3b4_cycleSupport (pullback.fst p p ≫ p) γ := by
    rintro x ⟨z, w, hz, hw⟩
    apply (a3b5_product_imageCycle_support u v x).mpr
    have hz' := congrArg Point.underlying hz
    have hw' := congrArg Point.underlying hw
    constructor
    · change Point.underlying (a x) ∈ closure {u}
      rw [hz', Point.underlying_map, ← range_cycleComponentι Y u]
      exact ⟨_, rfl⟩
    · change Point.underlying (b x) ∈ closure {v}
      rw [hw', Point.underlying_map, ← range_cycleComponentι Y v]
      exact ⟨_, rfl⟩
  have hSD : a3b4_cycleSupport (pullback.fst p p ≫ p) γ ⊆ closure D :=
    a3b5_product_support_dense_factorSmooth p u v
  let hS := a3b5_exterior_support u v SV SW hSV hSW
  refine ⟨hS, ?_⟩
  apply a3b5_isCycleClass_of_dense_charts (pullback.fst p p ≫ p) γ (cV + cW) D hDS hSD
    (a3b5_product_imageCycle_multiplicity p u v) _
    (fun _ _ e e' he he' hhol hhol' x hx hx' =>
      a3b5_holChart_coclass_eq_aux _ e e' _ he he' hhol hhol' x hx hx')
  rintro x ⟨z, w, hz, hw⟩
  obtain ⟨e, he, hehol, U, hU, hUo, hzU, hnU⟩ :=
    a3b5_prime_smooth_normalization (Over.mk p) u cV hcV SV hSV βV hβV z
  obtain ⟨e', he', hehol', V, hV, hVo, hwV, hnV⟩ :=
    a3b5_prime_smooth_normalization (Over.mk p) v cW hcW SW hSW βW hβW w
  have hxU : a x ∈ U := by rw [hz]; exact hzU
  have hxV : b x ∈ V := by rw [hw]; exact hwV
  let E := (a3b5_analyticProductHomeomorph p p).toOpenPartialHomeomorph.trans
    (a3b5_productChart e e')
  obtain ⟨hR, W, hW, hWo, hxW, hn⟩ := a3b5_productCup_chart (a3b4_an p) (a3b4_an p)
    (a3b4_an (pullback.fst p p ≫ p)) SV SW a b (a3b5_analyticProductHomeomorph p p)
    (fun _ => rfl) (dim Y - cV) (dim Y - cW) cV cW e e' he he' βV βW x
    U hU hUo hxU V hV hVo hxV hnU hnV h
  have hE : ∀ y ∈ E.source, y ∈ a3b4_cycleSupport (pullback.fst p p ≫ p) γ ↔ (E y).2 = 0 := by
    intro y hy
    rw [← hReq]
    exact hR y hy
  refine ⟨(dim Y - cV) + (dim Y - cW), E, hE,
    a3b5_schemeProductChart_isHolChart p p e e' hehol hehol', W, hW, hWo, hxW, ?_⟩
  exact a3b5_normalized_enlarge (a3b4_an (pullback.fst p p ≫ p)) R _ hS _ (cV + cW)
    E hR hE W hW _ hn

end HodgeLean.Adapters
