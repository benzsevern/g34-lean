module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSchemeLiftDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
import HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs
import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClasses
import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesTwist
import HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCocycle
import all HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCocycleProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSteps
import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps
import Mathlib.LinearAlgebra.Eigenspace.Basic
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral

/-! # Proof targets for marked Weil twist coordinates -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open NeronModelInfra
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift

open HodgeLean.Foundations.Library.Families
open WeilModuli
open CerednikDrinfeld.QM (geomPoint IsTangentVector pushPt)
open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint TranslationCocycle)
open HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel (WeilTwistCommonKernel)

universe u

variable {a b : ℤ} {sig d n : ℕ}

set_option maxHeartbeats 400000 in
theorem exists_translationCocycle_aux
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hOpens : ∀ (v : Lie X G) (U : X.left.Opens),
      let t := SquareZero.toBase k k
      let p := tangentPoint X G v
      (pullback.fst X.hom t) ⁻¹ᵁ U = G.mulRight t ⟨p.val, p.property.1⟩ ⁻¹ᵁ U) :
    Nonempty (TranslationCocycle X G g) := by
  exact AbelianDeformPolarisation.nonempty_translationCocycle X G g

set_option maxHeartbeats 400000 in
private theorem tangentPoint_add
    (A : PolarisedAbelianScheme (2 * sig) d n ℂ)
    (v w : Lie (Over.mk A.f) A.L) :
    let t := SquareZero.toBase ℂ ℂ
    let point (z : Lie (Over.mk A.f) A.L) : SchemeHomOver t A.f :=
      ⟨(tangentPoint (Over.mk A.f) A.L z).val, (tangentPoint (Over.mk A.f) A.L z).property.1⟩
    point (v + w) = A.L.mul t (point v) (point w) := by
  let G := A.L
  let pt := (G.one (𝟙 _)).val
  letI : Algebra ℂ (A.A.presheaf.stalk (pt.base (IsLocalRing.closedPoint ℂ))) :=
    AbelianDeformPolarisation.identityStalkAlgebra (Over.mk A.f) G
  let γ := Classical.choose (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace A.f pt (G.one (𝟙 _)).2)
  have hγ := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace A.f pt (G.one (𝟙 _)).2)
  let t (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] := SquareZero.toBase ℂ V
  let point {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
      (p : TangentPoints A.f pt V) : SchemeHomOver (t V) A.f := ⟨p.val, p.property.1⟩
  let p := (γ ℂ).symm v
  let q := (γ ℂ).symm w
  let B := ℂ × ℂ
  let i₁ := LinearMap.inl ℂ ℂ ℂ
  let i₂ := LinearMap.inr ℂ ℂ ℂ
  let π₁ := LinearMap.fst ℂ ℂ ℂ
  let π₂ := LinearMap.snd ℂ ℂ ℂ
  let p' := point (p.map i₁)
  let q' := point (q.map i₂)
  let r : TangentPoints A.f pt B :=
    ⟨(G.mul (t B) p' q').val, (G.mul (t B) p' q').property, by
      have he (x : TangentPoints A.f pt B) :
          schemeHomOverComp (SquareZero.basePoint ℂ B) (SquareZero.basePoint_toBase ℂ B) (point x) =
            G.one (𝟙 _) := Subtype.ext x.property.2
      have h := G.mul_natural (t B) (𝟙 _) (SquareZero.basePoint ℂ B) (SquareZero.basePoint_toBase ℂ B) p' q'
      rw [he (p.map i₁), he (q.map i₂), G.one_mul] at h
      exact congrArg Subtype.val h⟩
  have hzero : SquareZero.specMap ℂ (0 : ℂ →ₗ[ℂ] ℂ) = t ℂ ≫ SquareZero.basePoint ℂ ℂ := by
    unfold t SquareZero.specMap SquareZero.toBase SquareZero.basePoint
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change TrivSqZeroExt.map (0 : ℂ →ₗ[ℂ] ℂ) z = algebraMap ℂ (TrivSqZeroExt ℂ ℂ) z.fst
    rw [TrivSqZeroExt.algebraMap_eq_inl]
    exact TrivSqZeroExt.ext (TrivSqZeroExt.fst_map _ _)
      (by rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_inl, LinearMap.zero_apply])
  have hrestrict (l : B →ₗ[ℂ] ℂ) (i : ℂ →ₗ[ℂ] B) (x : TangentPoints A.f pt ℂ) :
      schemeHomOverComp (SquareZero.specMap ℂ l) (SquareZero.specMap_toBase ℂ l) (point (x.map i)) =
        point (x.map (l.comp i)) := by
    apply Subtype.ext
    change SquareZero.specMap ℂ l ≫ SquareZero.specMap ℂ i ≫ x.val = SquareZero.specMap ℂ (l.comp i) ≫ x.val
    rw [SquareZero.specMap_comp, Category.assoc]
  have hunit (x : TangentPoints A.f pt ℂ) : point (x.map (0 : ℂ →ₗ[ℂ] ℂ)) = G.one (t ℂ) := by
    apply Subtype.ext
    change SquareZero.specMap ℂ (0 : ℂ →ₗ[ℂ] ℂ) ≫ x.val = _
    rw [hzero, Category.assoc, x.property.2]
    exact congrArg Subtype.val (G.one_natural (𝟙 _) (t ℂ) (t ℂ) (Category.comp_id _))
  have hid (x : TangentPoints A.f pt ℂ) : point (x.map LinearMap.id) = point x := by
    apply Subtype.ext
    change SquareZero.specMap ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ≫ x.val = x.val
    rw [SquareZero.specMap_id, Category.id_comp]
  have hmul (l : B →ₗ[ℂ] ℂ) :
      point (r.map l) = G.mul (t ℂ) (point (p.map (l.comp i₁))) (point (q.map (l.comp i₂))) := by
    change schemeHomOverComp (SquareZero.specMap ℂ l) (SquareZero.specMap_toBase ℂ l)
      (G.mul (t B) p' q') = _
    rw [G.mul_natural, hrestrict, hrestrict]
  have hfirst : r.map π₁ = p := by
    have h := hmul π₁
    rw [show π₁.comp i₁ = LinearMap.id from LinearMap.fst_comp_inl ℂ ℂ ℂ,
      show π₁.comp i₂ = 0 from LinearMap.fst_comp_inr ℂ ℂ ℂ, hid, hunit, G.mul_one] at h
    exact TangentPoints.ext (congrArg (fun z : SchemeHomOver (t ℂ) A.f ↦ z.val) h)
  have hsecond : r.map π₂ = q := by
    have h := hmul π₂
    rw [show π₂.comp i₁ = 0 from LinearMap.snd_comp_inl ℂ ℂ ℂ,
      show π₂.comp i₂ = LinearMap.id from LinearMap.snd_comp_inr ℂ ℂ ℂ, hunit, hid, G.one_mul] at h
    exact TangentPoints.ext (congrArg (fun z : SchemeHomOver (t ℂ) A.f ↦ z.val) h)
  have hsum : (γ ℂ).symm (v + w) = r.map (π₁ + π₂) := by
    apply (γ ℂ).injective
    have hleft : (γ ℂ) (r.map π₁) = π₁.comp ((γ B) r) := hγ B ℂ π₁ r
    have hright : (γ ℂ) (r.map π₂) = π₂.comp ((γ B) r) := hγ B ℂ π₂ r
    have hpair : (γ ℂ) (r.map (π₁ + π₂)) = (π₁ + π₂).comp ((γ B) r) := hγ B ℂ (π₁ + π₂) r
    calc
      (γ ℂ) ((γ ℂ).symm (v + w)) = v + w := (γ ℂ).apply_symm_apply (v + w)
      _ = (γ ℂ) (r.map π₁) + (γ ℂ) (r.map π₂) := by
        rw [hfirst, hsecond]
        exact (congrArg₂ (· + ·) ((γ ℂ).apply_symm_apply v) ((γ ℂ).apply_symm_apply w)).symm
      _ = π₁.comp ((γ B) r) + π₂.comp ((γ B) r) := congrArg₂ (· + ·) hleft hright
      _ = (π₁ + π₂).comp ((γ B) r) := (LinearMap.add_comp ((γ B) r) π₂ π₁).symm
      _ = (γ ℂ) (r.map (π₁ + π₂)) := hpair.symm
  change point ((γ ℂ).symm (v + w)) = G.mul (t ℂ) (point p) (point q)
  rw [hsum, hmul, show (π₁ + π₂).comp i₁ = LinearMap.id from LinearMap.ext (fun x ↦ add_zero x),
    show (π₁ + π₂).comp i₂ = LinearMap.id from LinearMap.ext (fun x ↦ zero_add x), hid, hid]

set_option maxHeartbeats 400000 in
theorem weilGenerator_conjugate_on_tangent_aux
    (A : PolarisedAbelianScheme (2 * sig) d n ℂ)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig A)
    (D : Lie (Over.mk A.f) A.L →ₗ[ℂ] Lie (Over.mk A.f) A.L)
    (hD : ∀ v, (tangentPoint (Over.mk A.f) A.L (D v)).val =
      (tangentPoint (Over.mk A.f) A.L v).val ≫ w.act ⟨0, 1⟩) :
    ∀ v, (tangentPoint (Over.mk A.f) A.L ((b : ℂ) • v - D v)).val =
      (tangentPoint (Over.mk A.f) A.L v).val ≫ w.act (star ⟨0, 1⟩) := by
  intro v
  let X := Over.mk A.f
  let G := A.L
  let t := SquareZero.toBase ℂ ℂ
  let τ := tangentPoint X G
  let p (z : Lie X G) : SchemeHomOver t A.f := ⟨(τ z).val, (τ z).property.1⟩
  have hp : Function.Injective p := fun _ _ h ↦
    τ.injective (TangentPoints.ext (congrArg (fun q : SchemeHomOver t A.f ↦ q.val) h))
  let value (x : QuadraticAlgebra ℤ a b) : TangentPoints A.f (G.one (𝟙 _)).val ℂ :=
    ⟨(τ v).val ≫ w.act x, by
      rw [Category.assoc, w.act_over]
      exact (τ v).property.1, by
      rw [← Category.assoc, (τ v).property.2]
      exact WeilModuliU5Proofs.one_comp_eq_of_hom G (w.act x) (w.act_over x) (w.act_hom x)⟩
  have hval (x : QuadraticAlgebra ℤ a b) : p (τ.symm (value x)) =
      CerednikDrinfeld.QM.pushPt (w.act x) (w.act_over x) (p v) := by
    apply Subtype.ext
    change (τ (τ.symm (value x))).val = (value x).val
    rw [Equiv.apply_symm_apply]
  let ρ : QuadraticAlgebra ℤ a b →+ Lie X G := AddMonoidHom.mk' (fun x ↦ τ.symm (value x)) (by
    intro x y
    apply hp
    change p (τ.symm (value (x + y))) = p (τ.symm (value x) + τ.symm (value y))
    rw [show ∀ z z', p (z + z') = G.mul t (p z) (p z') from tangentPoint_add A,
      hval, hval, hval]
    exact w.act_add x y t (p v))
  have hone : ρ 1 = v := by
    apply τ.injective
    apply TangentPoints.ext
    change (τ (τ.symm (value 1))).val = (τ v).val
    rw [Equiv.apply_symm_apply]
    change (τ v).val ≫ w.act 1 = (τ v).val
    rw [w.act_one]
    exact Category.comp_id _
  have hgen : ρ (⟨0, 1⟩ : QuadraticAlgebra ℤ a b) = D v := by
    apply τ.injective
    apply TangentPoints.ext
    change (τ (τ.symm (value ⟨0, 1⟩))).val = (τ (D v)).val
    rw [Equiv.apply_symm_apply]
    exact (hD v).symm
  have hstar : star (⟨0, 1⟩ : QuadraticAlgebra ℤ a b) = b • 1 - ⟨0, 1⟩ := by
    rw [QuadraticAlgebra.star_mk, zsmul_one]
    ext <;> simp
  have hρ : ρ (star (⟨0, 1⟩ : QuadraticAlgebra ℤ a b)) = (b : ℂ) • v - D v := by
    rw [hstar, map_sub, map_zsmul, hone, hgen, Int.cast_smul_eq_zsmul]
  change (τ ((b : ℂ) • v - D v)).val = (value (star ⟨0, 1⟩)).val
  rw [← hρ]
  exact congrArg Subtype.val (Equiv.apply_symm_apply τ _)

set_option maxHeartbeats 400000 in
private theorem finrank_eigenspace_of_quadratic_trace
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (U : V →ₗ[ℂ] V) (r s : ℂ) (hrs : r ≠ s) (m : ℕ)
    (hquad : ∀ x, U (U x) = (r + s) • U x - (r * s) • x)
    (hdim : Module.finrank ℂ V = 2 * m)
    (htrace : LinearMap.trace ℂ V U = (m : ℂ) * (r + s)) :
    Module.finrank ℂ (Module.End.eigenspace U r) = m := by
  let P : V →ₗ[ℂ] V := (r - s)⁻¹ • (U - s • LinearMap.id)
  have hc : (r - s) * (r - s)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hrs)
  have hP (x : V) : P x = (r - s)⁻¹ • (U x - s • x) := rfl
  have hp : LinearMap.IsProj (Module.End.eigenspace U r) P := by
    constructor
    · intro x
      rw [Module.End.mem_eigenspace_iff, hP, map_smul, map_sub, map_smul, hquad]
      module
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      rw [hP, hx, ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hrs), one_smul]
  have hdec : U = (r - s) • P + s • LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.add_apply, LinearMap.smul_apply, hP, smul_smul, hc, one_smul,
      LinearMap.smul_apply, LinearMap.id_apply, sub_add_cancel]
  have ht : LinearMap.trace ℂ V U =
      (r - s) * (Module.finrank ℂ (Module.End.eigenspace U r) : ℂ) +
        s * (Module.finrank ℂ V : ℂ) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_smul (LinearMap.trace ℂ V) (r - s) P,
      map_smul (LinearMap.trace ℂ V) s (LinearMap.id : V →ₗ[ℂ] V),
      hp.trace, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]
  rw [htrace, hdim, Nat.cast_mul, Nat.cast_ofNat] at ht
  have hz : (r - s) * ((Module.finrank ℂ (Module.End.eigenspace U r) : ℂ) - m) = 0 := by
    linear_combination -ht
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hrs))

set_option maxHeartbeats 400000 in
theorem weilGenerator_cech_eigenspaces_aux
    (hdisc : b ^ 2 + 4 * a < 0)
    (A : PolarisedAbelianScheme (2 * sig) d n ℂ)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig A)
    (K : A.A.OrderedAffineCover)
    (D : Lie (Over.mk A.f) A.L →ₗ[ℂ] Lie (Over.mk A.f) A.L)
    (hD : ∀ v, (tangentPoint (Over.mk A.f) A.L (D v)).val =
      (tangentPoint (Over.mk A.f) A.L v).val ≫ w.act ⟨0, 1⟩)
    (U : (structureCech (Over.mk A.f) K).homology 1 →ₗ[ℂ]
      (structureCech (Over.mk A.f) K).homology 1)
    (κ : Lie (Over.mk A.f) A.L ≃ₗ[ℂ] (structureCech (Over.mk A.f) K).homology 1)
    (hκ : ∀ v, U (κ v) = (b : ℂ) • κ v - κ (D v)) :
    let W := (structureCech (Over.mk A.f) K).homology 1
    ∃ (_ : Module.Finite ℂ W) (leftRoot rightRoot : ℂ),
      leftRoot ≠ rightRoot ∧ leftRoot + rightRoot = (b : ℂ) ∧ leftRoot * rightRoot = -(a : ℂ) ∧
      (∀ x, U (U x) = (leftRoot + rightRoot) • U x - (leftRoot * rightRoot) • x) ∧
      Module.finrank ℂ (Module.End.eigenspace U leftRoot) = sig ∧
      Module.finrank ℂ (Module.End.eigenspace U rightRoot) = sig := by
  let X : Over (Spec (CommRingCat.of ℂ)) := Over.mk A.f
  let V := Lie X A.L
  let W := (structureCech X K).homology 1
  have : Smooth X.hom := A.bundle.smooth
  letI := AbelianDeformPolarisation.identityStalkAlgebra X A.L
  have : FiniteDimensional ℂ (IsLocalRing.CotangentSpace
      (X.left.presheaf.stalk ((A.L.one (𝟙 _)).val.base (IsLocalRing.closedPoint ℂ)))) :=
    AbelianDeformInvariantDifferentials.finiteDimensional_cotangentSpace_of_section X
      (A.L.one (𝟙 _)).val (A.L.one (𝟙 _)).property
  have : Module.Finite ℂ V := inferInstanceAs (Module.Finite ℂ (Lie X A.L))
  have : Module.Finite ℂ W := Module.Finite.of_surjective κ.toLinearMap κ.surjective
  let t := SquareZero.toBase ℂ ℂ
  let τ (v : V) : SchemeHomOver t A.f :=
    ⟨(tangentPoint X A.L v).val, (tangentPoint X A.L v).property.1⟩
  have hinj : Function.Injective τ := by
    intro v w h
    apply (tangentPoint X A.L).injective
    apply TangentPoints.ext
    exact congrArg (fun p : SchemeHomOver t A.f ↦ p.val) h
  obtain ⟨hadd, hsmul⟩ := AbelianDeformPolarisation.tangentPoint_add_and_scale X A.L
  have hgeom : geomPoint ℂ (RingHom.id ℂ) = 𝟙 _ := by rw [geomPoint, CommRingCat.ofHom_id, Spec.map_id]
  have hrange (P : SchemeHomOver t A.f) :
      P ∈ Set.range τ ↔ SquareZero.basePoint ℂ ℂ ≫ P.val = (A.L.one (𝟙 _)).val := by
    constructor
    · rintro ⟨v, rfl⟩
      exact (tangentPoint X A.L v).property.2
    · intro h
      let p : TangentPoints X.hom (A.L.one (𝟙 _)).val ℂ := ⟨P.val, P.property, h⟩
      refine ⟨(tangentPoint X A.L).symm p, Subtype.ext ?_⟩
      exact congrArg (fun q : TangentPoints X.hom (A.L.one (𝟙 _)).val ℂ ↦ q.val)
        ((tangentPoint X A.L).apply_symm_apply p)
  have hpt : (A.L.one (geomPoint ℂ (RingHom.id ℂ))).val = (A.L.one (𝟙 _)).val :=
    congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) ↦ (A.L.one f).val) hgeom
  let ω : QuadraticAlgebra ℤ a b := QuadraticAlgebra.omega
  have hgen (v : V) : τ (D v) = pushPt (w.act ω) (w.act_over ω) (τ v) :=
    Subtype.ext (hD v)
  have hunit (v : V) : τ v = pushPt (w.act 1) (w.act_over 1) (τ v) := by
    apply Subtype.ext
    change (τ v).val = (τ v).val ≫ w.act 1
    rw [w.act_one, Category.comp_id]
  have htrace (x : QuadraticAlgebra ℤ a b) (F : V →ₗ[ℂ] V)
      (hF : ∀ v, τ (F v) = pushPt (w.act x) (w.act_over x) (τ v))
      (m : ℤ) (hm : x + star x = (m : QuadraticAlgebra ℤ a b)) :
      LinearMap.trace ℂ V F = ((sig * m : ℤ) : ℂ) := by
    exact w.act_trace ℂ (RingHom.id ℂ) V τ hinj
      (fun P ↦ by
        unfold IsTangentVector
        rw [hpt]
        exact hrange P) hadd hsmul x F hF m hm
  have hdim : Module.finrank ℂ V = 2 * sig := by
    have h := htrace 1 LinearMap.id hunit 2 (by simp only [star_one, one_add_one_eq_two, Int.cast_ofNat])
    rw [LinearMap.trace_id] at h
    norm_cast at h
    omega
  have htrD : LinearMap.trace ℂ V D = (sig : ℂ) * (b : ℂ) := by
    have h := htrace ω D hgen b (by
      ext <;> simp [ω, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star])
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  have hsq (v : V) : D (D v) = (a : ℂ) • v + (b : ℂ) • D v := by
    let := A.L.pointGroup t
    let T : V →+ Additive (SchemeHomOver t A.f) :=
      AddMonoidHom.mk' (fun x ↦ Additive.ofMul (τ x)) hadd
    let E : QuadraticAlgebra ℤ a b →+ Additive (SchemeHomOver t A.f) :=
      AddMonoidHom.mk' (fun x ↦ Additive.ofMul (pushPt (w.act x) (w.act_over x) (τ v)))
        (fun x y ↦ w.act_add x y t (τ v))
    apply hinj
    change T (D (D v)) = T ((a : ℂ) • v + (b : ℂ) • D v)
    have hm : T (D (D v)) = E (ω * ω) := by
      change τ (D (D v)) = pushPt (w.act (ω * ω)) (w.act_over (ω * ω)) (τ v)
      rw [hgen, hgen, WeilModuliU2LSteps.pushPt_pushPt]
      exact WeilModuliU2LSteps.pushPt_congr _ _ _ _ (w.act_mul _ _).symm _
    rw [hm, QuadraticAlgebra.omega_mul_omega_eq_add, map_add, map_zsmul, map_zsmul,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_add, map_zsmul, map_zsmul]
    exact congrArg₂ (· + ·) (congrArg (a • ·) (hunit v).symm) (congrArg (b • ·) (hgen v).symm)
  let E : V →ₗ[ℂ] V := (b : ℂ) • LinearMap.id - D
  have hUE : U = κ.conj E := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := κ.surjective x
    rw [hκ, LinearEquiv.conj_apply]
    change (b : ℂ) • κ v - κ (D v) = κ (E (κ.symm (κ v)))
    rw [κ.symm_apply_apply]
    change (b : ℂ) • κ v - κ (D v) = κ ((b : ℂ) • v - D v)
    rw [map_sub, map_smul]
  have htrU : LinearMap.trace ℂ W U = (sig : ℂ) * (b : ℂ) := by
    rw [hUE, LinearMap.trace_conj']
    change LinearMap.trace ℂ V ((b : ℂ) • LinearMap.id - D) = _
    rw [map_sub, map_smul, LinearMap.trace_id, hdim, htrD, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hsqU (x : W) : U (U x) = (b : ℂ) • U x + (a : ℂ) • x := by
    obtain ⟨v, rfl⟩ := κ.surjective x
    rw [hκ, map_sub, map_smul, hκ, hκ, hsq, map_add, map_smul, map_smul]
    module
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (-(b : ℂ)) * Polynomial.X +
      Polynomial.C (-(a : ℂ))) (by rw [Polynomial.degree_quadratic one_ne_zero]; exact two_ne_zero)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_mul] at hr
  let s := (b : ℂ) - r
  have hsum : r + s = (b : ℂ) := by dsimp [s]; ring
  have hprod : r * s = -(a : ℂ) := by dsimp [s]; linear_combination -hr
  have hne : r ≠ s := by
    intro hrs
    have hz : (b : ℂ) ^ 2 + 4 * (a : ℂ) = 0 := by
      rw [← hsum, ← neg_neg (a : ℂ), ← hprod, hrs]
      ring
    exact (ne_of_lt hdisc) (by exact_mod_cast hz)
  have hquad (x : W) : U (U x) = (r + s) • U x - (r * s) • x := by
    rw [hsum, hprod, neg_smul, sub_neg_eq_add, hsqU]
  have hdimW : Module.finrank ℂ W = 2 * sig := κ.finrank_eq.symm.trans hdim
  have htW : LinearMap.trace ℂ W U = (sig : ℂ) * (r + s) := by rw [hsum, htrU]
  refine ⟨inferInstance, r, s, hne, hsum, hprod, hquad,
    finrank_eigenspace_of_quadratic_trace U r s hne sig hquad hdimW htW, ?_⟩
  rw [add_comm r s, mul_comm r s] at hquad
  rw [add_comm r s] at htW
  exact finrank_eigenspace_of_quadratic_trace U s r hne.symm sig hquad hdimW htW

set_option maxHeartbeats 400000 in
private noncomputable def quotientEquivOfClassMap {α : Type*} {β : Type*} {s : Setoid α}
    (coordinates : α → β) (hclass : ∀ x y, coordinates x = coordinates y ↔ s.r x y)
    (hsurj : Function.Surjective coordinates) : Quotient s ≃ β := by
  let hdescend (x y : α) (h : s.r x y) := (hclass x y).mpr h
  refine Equiv.ofBijective (Quotient.lift coordinates hdescend) ⟨?_, ?_⟩
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y h
    exact Quotient.sound ((hclass x y).mp h)
  · exact Quotient.lift_surjective coordinates hdescend hsurj

set_option maxHeartbeats 400000 in
private theorem quotientEquivOfClassMap_mk {α : Type*} {β : Type*} {s : Setoid α}
    (coordinates : α → β) (hclass : ∀ x y, coordinates x = coordinates y ↔ s.r x y)
    (hsurj : Function.Surjective coordinates) (x : α) :
    quotientEquivOfClassMap coordinates hclass hsurj (Quotient.mk'' x) = coordinates x :=
  rfl

set_option maxHeartbeats 400000 in
/-- The marked smooth lift underlying a marked Weil scheme lift. -/
private def markedSmoothLiftOfWeil {u : WeilPairWithoutTheta a b sig d n ℂ} {I : Type}
    [AddCommGroup I] [Module ℂ I] [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I]
    (x : MarkedWeilSchemeLift u I) :
    AbelianDeformGluing.MarkedSmoothLift (Over.mk u.1.val.f).hom
      (TrivSqZeroExt.fstHom ℂ ℂ I).toRingHom :=
  ⟨x.Y, x.f, x.mark, x.fibre, x.smooth⟩

set_option maxHeartbeats 400000 in
/-- A proper marked smooth lift carrying the generator and the line is a marked Weil lift. -/
private def markedWeilSchemeLiftOfSmooth {u : WeilPairWithoutTheta a b sig d n ℂ} {I : Type}
    [AddCommGroup I] [Module ℂ I] [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I]
    (x : AbelianDeformGluing.MarkedSmoothLift (Over.mk u.1.val.f).hom
      (TrivSqZeroExt.fstHom ℂ ℂ I).toRingHom)
    (hproper : IsProper x.g)
    (hline : ∃ M : x.Y.Modules, Scheme.Modules.IsInvertible M ∧
      Polarisation.LocIsoOnBase u.1.val.f ((Scheme.Modules.pullback x.reduction).obj M)
        u.1.val.pol)
    (hgen : ∃ j : x.Y ⟶ x.Y, j ≫ x.g = x.g ∧ u.2.act ⟨0, 1⟩ ≫ x.reduction = x.reduction ≫ j) :
    MarkedWeilSchemeLift u I :=
  ⟨x.Y, x.g, x.reduction, x.pullback, x.smooth, hproper, hline, hgen⟩

set_option maxHeartbeats 400000 in
/-- Quotient descent and coefficient naturality: classifying coordinates of marked
smooth lifts, together with the generator and line criteria in the same coordinates,
give the classes of marked Weil lifts as the common kernel. -/
private theorem commonTwistKernel_of_smoothClasses
    (u : WeilPairWithoutTheta a b sig d n ℂ) {W T H : Type}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T] [AddCommGroup H] [Module ℂ H]
    (U : W →ₗ[ℂ] W) (D : T →ₗ[ℂ] T) (κ : T ≃ₗ[ℂ] W) (e : H ≃ₗ[ℂ] W ⊗[ℂ] T)
    (c : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I],
      AbelianDeformGluing.MarkedSmoothLift (Over.mk u.1.val.f).hom
        (TrivSqZeroExt.fstHom ℂ ℂ I).toRingHom → H ⊗[ℂ] I)
    (hsurj : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I], Function.Surjective (c I))
    (hiso : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I]
      (x y : AbelianDeformGluing.MarkedSmoothLift (Over.mk u.1.val.f).hom
        (TrivSqZeroExt.fstHom ℂ ℂ I).toRingHom),
      c I x = c I y ↔
        ∃ e : x.Y ≅ y.Y, e.hom ≫ y.g = x.g ∧ x.reduction ≫ e.hom = y.reduction)
    (hbase : ∀ (I J : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] [AddCommGroup J] [Module ℂ J]
      [Module.Finite ℂ J] [Module ℂᵐᵒᵖ J] [IsCentralScalar ℂ J] (φ : I →ₗ[ℂ] J)
      (x : AbelianDeformGluing.MarkedSmoothLift (Over.mk u.1.val.f).hom
        (TrivSqZeroExt.fstHom ℂ ℂ I).toRingHom)
      (y : AbelianDeformGluing.MarkedSmoothLift (Over.mk u.1.val.f).hom
        (TrivSqZeroExt.fstHom ℂ ℂ J).toRingHom),
      (∃ c : y.Y ⟶ x.Y,
        IsPullback c y.g x.g (SquareZero.specMap ℂ φ) ∧ y.reduction ≫ c = x.reduction) →
      c J y = TensorProduct.map LinearMap.id φ (c I x))
    (hcriteria : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I]
      (x : AbelianDeformGluing.MarkedSmoothLift (Over.mk u.1.val.f).hom
        (TrivSqZeroExt.fstHom ℂ ℂ I).toRingHom),
      IsProper x.g ∧
      ((TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id
          (TensorProduct.map e.toLinearMap LinearMap.id (c I x)) =
        TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id
          (TensorProduct.map e.toLinearMap LinearMap.id (c I x))) ↔
        ∃ j : x.Y ⟶ x.Y, j ≫ x.g = x.g ∧ u.2.act ⟨0, 1⟩ ≫ x.reduction = x.reduction ≫ j) ∧
      (AbelianDeformJointLift.wedgeTwist κ.toLinearMap
          (TensorProduct.map e.toLinearMap LinearMap.id (c I x)) = 0 ↔
        ∃ M : x.Y.Modules, Scheme.Modules.IsInvertible M ∧
          Polarisation.LocIsoOnBase u.1.val.f ((Scheme.Modules.pullback x.reduction).obj M)
            u.1.val.pol)) :
    ∃ δ : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
        [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I],
        Quotient (MarkedWeilSchemeLift.instSetoid (u := u) (V := I)) ≃ WeilTwistCommonKernel U D κ I,
      ∀ (I J : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
        [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] [AddCommGroup J] [Module ℂ J]
        [Module.Finite ℂ J] [Module ℂᵐᵒᵖ J] [IsCentralScalar ℂ J] (φ : I →ₗ[ℂ] J)
        (x : MarkedWeilSchemeLift u I) (y : MarkedWeilSchemeLift u J),
        x.IsBaseChange φ y →
          (δ J (Quotient.mk'' y)).val =
            TensorProduct.map LinearMap.id φ (δ I (Quotient.mk'' x)).val := by
  let coordinates (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] (x : MarkedWeilSchemeLift u I) :
      WeilTwistCommonKernel U D κ I :=
    ⟨TensorProduct.map e.toLinearMap LinearMap.id (c I (markedSmoothLiftOfWeil x)),
      (hcriteria I (markedSmoothLiftOfWeil x)).2.1.mpr x.generator,
      (hcriteria I (markedSmoothLiftOfWeil x)).2.2.mpr x.line⟩
  have hclass (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] (x y : MarkedWeilSchemeLift u I) :
      coordinates I x = coordinates I y ↔ x.Isomorphic y := by
    let E : H ⊗[ℂ] I ≃ₗ[ℂ] (W ⊗[ℂ] T) ⊗[ℂ] I := TensorProduct.congr e (LinearEquiv.refl ℂ I)
    have hE (z : H ⊗[ℂ] I) : E z = TensorProduct.map e.toLinearMap LinearMap.id z := rfl
    have hxy := hiso I (markedSmoothLiftOfWeil x) (markedSmoothLiftOfWeil y)
    constructor
    · intro h
      have hval : E (c I (markedSmoothLiftOfWeil x)) = E (c I (markedSmoothLiftOfWeil y)) :=
        (hE _).trans ((congrArg Subtype.val h).trans (hE _).symm)
      exact hxy.mp (E.injective hval)
    · intro h
      exact Subtype.ext (congrArg (TensorProduct.map e.toLinearMap LinearMap.id) (hxy.mpr h))
  have hrealize (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] : Function.Surjective (coordinates I) := by
    rintro ⟨z, hz⟩
    let E : H ⊗[ℂ] I ≃ₗ[ℂ] (W ⊗[ℂ] T) ⊗[ℂ] I := TensorProduct.congr e (LinearEquiv.refl ℂ I)
    obtain ⟨x, hx⟩ := hsurj I (E.symm z)
    have hcoord : TensorProduct.map e.toLinearMap LinearMap.id (c I x) = z := by
      rw [hx]
      exact E.apply_symm_apply z
    have hc := hcriteria I x
    have hgen := hc.2.1.mp (by rw [hcoord]; exact hz.1)
    have hline := hc.2.2.mp (by rw [hcoord]; exact hz.2)
    exact ⟨markedWeilSchemeLiftOfSmooth x hc.1 hline hgen, Subtype.ext hcoord⟩
  let δ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] :
      Quotient (MarkedWeilSchemeLift.instSetoid (u := u) (V := I)) ≃
        WeilTwistCommonKernel U D κ I :=
    @quotientEquivOfClassMap _ _ (MarkedWeilSchemeLift.instSetoid (u := u) (V := I))
      (coordinates I) (hclass I) (hrealize I)
  refine ⟨@δ, ?_⟩
  intro I J _ _ _ _ _ _ _ _ _ _ φ x y h
  have hx : δ I (Quotient.mk'' x) = coordinates I x := quotientEquivOfClassMap_mk _ _ _ x
  have hy : δ J (Quotient.mk'' y) = coordinates J y := quotientEquivOfClassMap_mk _ _ _ y
  rw [hx, hy]
  change TensorProduct.map e.toLinearMap LinearMap.id (c J (markedSmoothLiftOfWeil y)) =
    TensorProduct.map LinearMap.id φ
      (TensorProduct.map e.toLinearMap LinearMap.id (c I (markedSmoothLiftOfWeil x)))
  rw [hbase I J φ (markedSmoothLiftOfWeil x) (markedSmoothLiftOfWeil y) h]
  simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]

set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
theorem markedWeilSchemeLiftClasses_equiv_commonTwistKernel_aux
    (hdisc : b ^ 2 + 4 * a < 0)
    (u : WeilPairWithoutTheta a b sig d n ℂ)
    {K L : u.1.val.A.OrderedAffineCover}
    (F : CechPullback
      (Over.homMk (u.2.act ⟨0, 1⟩) (u.2.act_over ⟨0, 1⟩) : Over.mk u.1.val.f ⟶ Over.mk u.1.val.f) K L)
    (R : CechPullback (𝟙 (Over.mk u.1.val.f)) K L)
    (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ u.1.val.pol))
    (C : TranslationCocycle (Over.mk u.1.val.f) u.1.val.L g)
    (U : (structureCech (Over.mk u.1.val.f) K).homology 1 →ₗ[ℂ]
      (structureCech (Over.mk u.1.val.f) K).homology 1)
    (hU : ∀ x, R.onH 1 (U x) = F.onH 1 x)
    (D : Lie (Over.mk u.1.val.f) u.1.val.L →ₗ[ℂ] Lie (Over.mk u.1.val.f) u.1.val.L)
    (hD : ∀ v, (tangentPoint (Over.mk u.1.val.f) u.1.val.L (D v)).val =
      (tangentPoint (Over.mk u.1.val.f) u.1.val.L v).val ≫ u.2.act ⟨0, 1⟩)
    (κ : Lie (Over.mk u.1.val.f) u.1.val.L ≃ₗ[ℂ] (structureCech (Over.mk u.1.val.f) K).homology 1)
    (hκ : κ.toLinearMap = C.onH) :
    ∃ δ : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
        [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I],
        Quotient (MarkedWeilSchemeLift.instSetoid (u := u) (V := I)) ≃ WeilTwistCommonKernel U D κ I,
      ∀ (I J : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
        [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] [AddCommGroup J] [Module ℂ J]
        [Module.Finite ℂ J] [Module ℂᵐᵒᵖ J] [IsCentralScalar ℂ J] (φ : I →ₗ[ℂ] J)
        (x : MarkedWeilSchemeLift u I) (y : MarkedWeilSchemeLift u J),
        x.IsBaseChange φ y →
          (δ J (Quotient.mk'' y)).val = TensorProduct.map LinearMap.id φ (δ I (Quotient.mk'' x)).val := by
  have hsmooth : Smooth (Over.mk u.1.val.f).hom := u.1.val.bundle.smooth
  have hproper : IsProper (Over.mk u.1.val.f).hom := u.1.val.bundle.proper
  have hintegral : GeometricallyIntegral (Over.mk u.1.val.f).hom :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.geometricallyIntegral u.1.val.bundle
  have h0 := AbelianDeformGluing.split_markedSmoothLift_classes (Over.mk u.1.val.f).hom K
  obtain ⟨c, hsurj, hiso, hbase, hcocycle⟩ := h0
  -- Supplying the arguments in stages keeps each unification small; the one-step
  have h1 := AbelianDeformGluing.split_markedAbelianLift_twist_coordinates
    (Over.mk u.1.val.f) u.1.val.L u.1.val.comm
    (Over.homMk (u.2.act ⟨0, 1⟩) (u.2.act_over ⟨0, 1⟩)) (u.2.act_hom ⟨0, 1⟩) F R
  have h2 := h1 u.1.val.pol g hg C U hU
  have h3 := h2 D hD κ hκ
  have h4 := h3 c
  have h5 := h4 hbase
  have h6 := h5 hcocycle
  obtain ⟨e, -, -, -, hcriteria⟩ := h6
  exact commonTwistKernel_of_smoothClasses u U D κ e c hsurj hiso hbase hcriteria

#print axioms exists_translationCocycle_aux
#print axioms tangentPoint_add
#print axioms weilGenerator_conjugate_on_tangent_aux
#print axioms weilGenerator_cech_eigenspaces_aux
#print axioms markedWeilSchemeLiftClasses_equiv_commonTwistKernel_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift
