module

public import HodgeLean.Foundations.Library.QuotientDuality.ModificationSmoothLocalDegree
public import HodgeLean.Foundations.Library.QuotientDuality.RetainedModificationOpen
import all HodgeLean.Foundations.Library.QuotientDuality.RetainedModificationOpen
public import HodgeLean.Foundations.Program.G32SupplierDefs

@[expose] public section
/-! Local degree one for the actual modification with complex-normalized generators. -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Adapters HodgeLean.RealDefs
open AlgebraicTopology.Singular HodgeLean.Foundations.Analytic
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.QuotientDuality

namespace RetainedFinalComplexWeightedChart

theorem evenIndexBound {r : ℕ} (i : Fin r) : 2 * i.val < 2 * r := by
  have hi := i.isLt
  omega

theorem oddIndexBound {r : ℕ} (i : Fin r) : 2 * i.val + 1 < 2 * r := by
  have hi := i.isLt
  omega

end RetainedFinalComplexWeightedChart

variable
    (S : g32p_Supplier) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W₀.left] [IsProjective W₀.hom]
    [IsIntegral B₀.left] [Smooth B₀.hom] [IsProjective B₀.hom]
    (hdimY : TopologicalSpace.dim Y.left = 1)
    (hdimZ : TopologicalSpace.dim Z.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p₀ : Y ⟶ Z) [IsFinite p₀.left]
    (hp₀ : ∀ u, a u ≫ p₀ = p₀)
    (hpsurj : Function.Surjective (Point.map p₀))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p₀ x = Point.map p₀ y ↔
      ∃ u, Point.map (a u) x = y)
    (C : Type) [TopologicalSpace C] [MulAction g32p_G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (g32p_exponents S).length)
    (y : Fin (g32p_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (g32p_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((g32p_exponents S)[t.val]'(t.isLt) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (g32p_exponents S).length, 0 < (g32p_exponents S)[t.val]'(t.isLt) ∧
      (g32p_exponents S)[t.val]'(t.isLt) < S.m)
    (hpair : ∀ i : Fin r,
      (g32p_exponents S)[(σ ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩).val]'(Fin.isLt _) +
      (g32p_exponents S)[(σ ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩).val]'(Fin.isLt _) = S.m)
    (h : ℕ) (hh : 0 < h + 1)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W₀ ⟶ T, q₀ ≫ u = f)
    (γ : g3_power Z (h + 1) ⟶ B₀) [IsFinite γ.left]
    (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ T),
      (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) →
      ∃! u : B₀ ⟶ T, γ ≫ u = f)
    (β₀ : W₀ ⟶ B₀) [IsFinite β₀.left]
    (hβ₀ : q₀ ≫ β₀ = s2_powerMap p₀ (h + 1) ≫ γ)
    (d₀ : W₀ ⟶ W₀) (hd₀ : d₀ ≫ β₀ = β₀)
    (hgenerator : q₀ ≫ d₀ =
      s2_action S Y a e (h + 1) (s2_delta S (h + 1) hh 1) 1 ≫ q₀)
    (B : Fin (r + 1) → Over (Spec ↧ℂ))
    [∀ i, IsIntegral (B i).left] [∀ i, Smooth (B i).hom]
    [∀ i, IsProjective (B i).hom]
    (e₀ : B 0 ≅ B₀) (b : ∀ i : Fin r, B i.succ ⟶ B i.castSucc)
    (D : ∀ i, Fin (2 * r) → (B i).left.IdealSheafData)
    (hD₀ : ∀ t, D 0 t =
      (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ t))))).comap e₀.hom.left)
    (htransform : ∀ (i : Fin r) t, D i.succ t = s2c_strictTransform (b i).left
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩))
    (hcartier : ∀ (i : Fin r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U)))
    (hblowup : ∀ (i : Fin r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, RetainedFinalComplexWeightedChart.evenIndexBound i⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, RetainedFinalComplexWeightedChart.oddIndexBound i⟩
      (∀ x : T.left, ∃ U : T.left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap f.left).ideal U) ≃ₗ[Γ(T.left, U)] Γ(T.left, U))) →
      ∃! u : T ⟶ B i.succ, u ≫ b i = f)
    (η : ∀ i, Spec W₀.left.functionField ⟶ (B i).left)
    [∀ i, QuasiCompact (η i)] [∀ i, QuasiSeparated (η i)]
    (hη₀ : η 0 ≫ e₀.hom.left = W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left)
    (hη : ∀ i : Fin r, η i.succ ≫ (b i).left = η i.castSucc)
    (eW : s2b_normalizationOver (B 0) (η 0) ≅ W₀)
    (heW : eW.hom ≫ β₀ = s2b_normalizationMap (B 0) (η 0) ≫ e₀.hom)
    (hgeneric : (η 0).toNormalization ≫ eW.hom.left =
      W₀.left.fromSpecStalk (genericPoint W₀.left))
    (w : ∀ i : Fin r, s2b_normalizationOver (B i.succ) (η i.succ) ⟶
      s2b_normalizationOver (B i.castSucc) (η i.castSucc))
    (hw : ∀ i : Fin r, (η i.succ).toNormalization ≫ (w i).left =
      (η i.castSucc).toNormalization)
    (d : ∀ i, s2b_normalizationOver (B i) (η i) ⟶ s2b_normalizationOver (B i) (η i))
    (hd : ∀ i, d i ≫ s2b_normalizationMap (B i) (η i) = s2b_normalizationMap (B i) (η i))
    (hdinit : d 0 ≫ eW.hom = eW.hom ≫ d₀)
    (hdw : ∀ i : Fin r, d i.succ ≫ w i = w i ≫ d i.castSucc)
    (horder : ∀ i, (End.of (d i)) ^ S.m = 1)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (B (Fin.last r)) (η (Fin.last r)) ≅ W)

include S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder W eFinal


theorem retained_total_complex_local_degree
    (o : LocalRationalOrientation (TopCat.of (ComplexPoint W)) (2 * (h + 1)))
    (o₀ : LocalRationalOrientation (TopCat.of (ComplexPoint W₀)) (2 * (h + 1)))
    (hn : ∀ (x : ComplexPoint W)
      (E : OpenPartialHomeomorph (ComplexPoint W) (Fin (h + 1) → ℂ)) (hx : x ∈ E.source),
      (∀ i, (f4_analytification W).IsHolFun (fun y : E.source => E y i)) →
      o.generator x = localClassOfChart (h + 1) E x hx)
    (hn₀ : ∀ (x : ComplexPoint W₀)
      (E : OpenPartialHomeomorph (ComplexPoint W₀) (Fin (h + 1) → ℂ)) (hx : x ∈ E.source),
      (∀ i, (f4_analytification W₀).IsHolFun (fun y : E.source => E y i)) →
      o₀.generator x = localClassOfChart (h + 1) E x hx) :
    ∃ (x : ComplexPoint W)
      (hf : ∀ z, Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) z = Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) x → z = x),
      relativeHomologyMap ℚ (2 * (h + 1))
        (singletonFibrePairMap (TopCat.ofHom (Point.continuousMap (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r))))
          x (Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) x) hf)
        (o.generator x) = o₀.generator (Point.map (eFinal.inv ≫ s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)) x) := by
  obtain ⟨A, hA, hopen, hsing⟩ := retained_total_open_singleton_domain S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder W eFinal
  let T := s2b_normalizationOver (B (Fin.last r)) (η (Fin.last r))
  let t := s2e_towerTotalMap (fun i => s2b_normalizationOver (B i) (η i)) eW.hom w (Fin.last r)
  let f := eFinal.inv ≫ t
  letI : IsIntegral T.left := IsIntegral.of_isIso eFinal.inv.left
  letI : Nonempty A := hA.to_subtype
  let U := openScheme T A
  letI : Nonempty U.left := inferInstanceAs (Nonempty A)
  letI : IsIntegral U.left := isIntegral_of_isOpenImmersion A.ι
  let j := openInclusion T A ≫ eFinal.hom
  letI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (A.ι ≫ eFinal.hom.left))
  letI : IsOpenImmersion (j ≫ f).left := by
    have heq : (j ≫ f).left = A.ι ≫ t.left := by
      change (A.ι ≫ eFinal.hom.left) ≫ (eFinal.inv.left ≫ t.left) = _
      simp only [Category.assoc, ← Over.comp_left, Iso.hom_inv_id_assoc]
    rw [heq]
    exact hopen
  have hsingle : ∀ z : ComplexPoint U, ∀ x,
      Point.map f x = Point.map f (Point.map j z) → x = Point.map j z := by
    intro z
    have hh := hsing (Point.map (openInclusion T A) z) ((openEquiv T A z).property)
    simpa only [j, f, t, Point.map_comp_apply] using hh
  exact exists_singletonFibre_complex_local_degree U W W₀ (h + 1) o o₀ hn hn₀ j f hsingle

#print axioms retained_total_complex_local_degree
end HodgeLean.Foundations.QuotientDuality
