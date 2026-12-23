module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsStepsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Ported.Hironaka.Algebra.RegularSmooth.SmoothAt
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportPoints
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine
import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsTranslateProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportThickPoints

/-! # Proof targets: existence of factorizations through the translation derivation (unit U3: steps T5a, T5) -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie identityStalkAlgebra)
open AbelianDeformInvariantDifferentialsSupportSquareZero (baseIncl)
open AbelianDeformInvariantDifferentialsSupportSquareZero AbelianDeformInvariantDifferentialsSupportTranslation
  AbelianDeformInvariantDifferentialsSupportAffine AbelianDeformInvariantDifferentialsSupportThickPoints

universe u

/-- A point `Spec B → Y` that lands in an affine open `U` is `Spec` of its ring map on the
sections over `U`, followed by the inclusion of `U`. -/
private theorem eq_specMap_appLE_fromSpec {Y : Scheme.{u}} {B : CommRingCat.{u}} (f : Spec B ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    f = Spec.map (f.appLE U ⊤ hf ≫ (Scheme.ΓSpecIso B).hom) ≫ hU.fromSpec := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top (Spec B)) hf
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  rw [Spec.map_comp, Category.assoc, h, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

/-- On the sections over an open `U`, precomposing a point `Spec B → Y` with `Spec ρ` composes
its ring map with `ρ`. -/
private theorem appLE_specMap_comp {Y : Scheme.{u}} {B C : CommRingCat.{u}} (f : Spec B ⟶ Y)
    (ρ : B ⟶ C) (U : Y.Opens) (hf : ⊤ ≤ f ⁻¹ᵁ U) (hρf : ⊤ ≤ (Spec.map ρ ≫ f) ⁻¹ᵁ U) :
    (Spec.map ρ ≫ f).appLE U ⊤ hρf ≫ (Scheme.ΓSpecIso C).hom =
      f.appLE U ⊤ hf ≫ (Scheme.ΓSpecIso B).hom ≫ ρ := by
  have e : ⊤ ≤ Spec.map ρ ⁻¹ᵁ ⊤ := le_of_eq (Scheme.Hom.preimage_top _).symm
  have happ : (Spec.map ρ).appLE ⊤ ⊤ e = (Spec.map ρ).appTop := by
    change (Spec.map ρ).appLE ⊤ (Spec.map ρ ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app]
  rw [← Scheme.ΓSpecIso_naturality, ← happ, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]

/-- On the sections over `U`, a point `f : Spec B → X` over `Spec ρ : Spec B → Spec k` sends the
structure map of `Γ(U)` to `ρ`. -/
private theorem structure_appLE_eq {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) (U : Y.Opens) {B : CommRingCat.{u}} (f : Spec B ⟶ Y)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (ρ : CommRingCat.of k ⟶ B) (hfρ : f ≫ p = Spec.map ρ) :
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U le_top ≫ f.appLE U ⊤ hf ≫
      (Scheme.ΓSpecIso B).hom = ρ := by
  have e₂ : ⊤ ≤ Spec.map ρ ⁻¹ᵁ ⊤ := le_of_eq (Scheme.Hom.preimage_top _).symm
  have happ : (Spec.map ρ).appLE ⊤ ⊤ e₂ = (Spec.map ρ).appTop := by
    change (Spec.map ρ).appLE ⊤ (Spec.map ρ ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app]
  have hc : p.appLE ⊤ U le_top ≫ f.appLE U ⊤ hf = (Spec.map ρ).appTop :=
    (Scheme.Hom.appLE_comp_appLE f p ⊤ U ⊤ le_top hf).trans
      ((appLE_eq_of_eq hfρ ⊤ ⊤ _ e₂).trans happ)
  rw [reassoc_of% hc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 400000 in
theorem exists_mulRight_thickPoint_eq_derivationPoint_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W.1) N] [Module Γ(X.left, W.1)ᵐᵒᵖ N]
        [IsCentralScalar Γ(X.left, W.1) N] [SMulCommClass Γ(X.left, W.1) Γ(X.left, W.1)ᵐᵒᵖ N]
        [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] [IsScalarTower k Γ(X.left, W.1) N]
        [IsScalarTower k Γ(X.left, W.1)ᵐᵒᵖ N] (D : Derivation k Γ(X.left, W.1) N)
        (g : Spec (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N)) ⟶
          pullback X.hom (SquareZero.toBase k N)),
        g ≫ pullback.fst X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N))) ≫
              W.2.fromSpec →
        g ≫ pullback.snd X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k N →ₐ[k]
              TrivSqZeroExt Γ(X.left, W.1) N).toRingHom) →
        ∃ ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] N,
          g ≫ G.mulRight (SquareZero.toBase k N) ⟨(tangentPointOf X G N ψ).val,
            (tangentPointOf X G N ψ).property.1⟩ =
            Spec.map (CommRingCat.ofHom (derivationAlgHom D).toRingHom) ≫ W.2.fromSpec := by
  let _ := identityStalkAlgebra X G
  let _ := X.hom.sectionsAlgebra W.1
  intro N _ _ _ _ _ _ _ _ _ _ D g hg₁ hg₂
  rcases subsingleton_or_nontrivial Γ(X.left, W.1) with hA | hA
  · -- `A = 0`: `Spec (A ⊕ N)` is empty
    have := Module.subsingleton Γ(X.left, W.1) N
    have : Subsingleton (TrivSqZeroExt Γ(X.left, W.1) N) :=
      ⟨fun a b => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    have : IsEmpty (Spec (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N))) :=
      inferInstanceAs (IsEmpty (PrimeSpectrum (TrivSqZeroExt Γ(X.left, W.1) N)))
    exact ⟨0, isInitialOfIsEmpty.hom_ext _ _⟩
  have hφ := (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq X.hom W.1
    W.2).symm
  -- the base `t'` of the point group, and the points `x₀`, `x_D` over it
  let t' := g ≫ (pullback.snd X.hom (SquareZero.toBase k N) ≫ SquareZero.toBase k N)
  have ht' : t' = Spec.map (CommRingCat.ofHom
      (algebraMap k (TrivSqZeroExt Γ(X.left, W.1) N))) := by
    change g ≫ pullback.snd X.hom (SquareZero.toBase k N) ≫ SquareZero.toBase k N = _
    rw [← Category.assoc, hg₂, SquareZero.toBase, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c =>
      (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt Γ(X.left, W.1) N).commutes c)
  let x₀ : NeronModelInfra.SchemeHomOver t' X.hom :=
    schemeHomOverComp g rfl (G.fstPoint (SquareZero.toBase k N))
  let xD : NeronModelInfra.SchemeHomOver t' X.hom :=
    ⟨Spec.map (CommRingCat.ofHom (derivationAlgHom D).toRingHom) ≫ W.2.fromSpec, by
      rw [Category.assoc, hφ, ← Spec.map_comp, ht']
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun c => (derivationAlgHom D).commutes c)⟩
  let y := G.mul t' (G.inv t' x₀) xD
  -- the reduction `Spec A → Spec (A ⊕ N)`
  let ι : CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N) ⟶ CommRingCat.of Γ(X.left, W.1) :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k Γ(X.left, W.1) N).toRingHom
  let t'' := Spec.map ι ≫ t'
  have ht'' : t'' = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, W.1))) := by
    change Spec.map ι ≫ t' = _
    rw [ht', ← Spec.map_comp]
    congr 1
  have hred : Spec.map ι ≫ x₀.1 = Spec.map ι ≫ xD.1 := by
    change Spec.map ι ≫ g ≫ pullback.fst X.hom (SquareZero.toBase k N) = _
    rw [hg₁]
    change _ = Spec.map ι ≫ Spec.map (CommRingCat.ofHom (derivationAlgHom D).toRingHom) ≫
      W.2.fromSpec
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun a =>
      (fst_derivationAlgHom D a).symm)
  -- `y` restricts to the unit on `Spec A`
  have key : schemeHomOverComp (Spec.map ι) rfl y = G.one t'' := by
    have hx : schemeHomOverComp (Spec.map ι) (rfl : Spec.map ι ≫ t' = t'') x₀ =
        schemeHomOverComp (Spec.map ι) rfl xD := Subtype.ext hred
    change schemeHomOverComp (Spec.map ι) rfl (G.mul t' (G.inv t' x₀) xD) = _
    rw [G.mul_natural t' t'' (Spec.map ι) rfl, ← hx, ← G.mul_natural t' t'' (Spec.map ι) rfl,
      G.inv_mul_cancel, G.one_natural t' t'' (Spec.map ι) rfl]
  have hyred : Spec.map ι ≫ y.1 = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, W.1))) ≫
      (G.one (𝟙 (Spec (CommRingCat.of k)))).val := by
    have h0 := G.one_natural (𝟙 (Spec (CommRingCat.of k))) t'' t'' (Category.comp_id t'')
    rw [← ht'']
    exact (congrArg (fun z : NeronModelInfra.SchemeHomOver t'' X.hom => z.1) (key.trans h0.symm) :)
  -- an affine open `U` around the identity contains the image of `y`
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X.left)
    (x := (G.one (𝟙 (Spec (CommRingCat.of k)))).val.base (IsLocalRing.closedPoint k)) (U := ⊤)
    trivial
  have hk : ∀ z : Spec (CommRingCat.of k), (G.one (𝟙 (Spec (CommRingCat.of k)))).val.base z ∈ U :=
    fun z => by rwa [Subsingleton.elim z (IsLocalRing.closedPoint k)]
  have he : ⊤ ≤ (G.one (𝟙 (Spec (CommRingCat.of k)))).val ⁻¹ᵁ U := fun z _ => hk z
  have hsurj : ∀ z : Spec (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N)),
      ∃ z', (Spec.map ι).base z' = z := by
    intro z
    have hz : z ∈ Set.range (PrimeSpectrum.comap ι.hom) := by
      rw [range_comap_of_surjective (f := ι.hom) (hf := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩)]
      refine (PrimeSpectrum.mem_zeroLocus _ _).2 fun x hx => ?_
      have hx0 : x.fst = 0 := RingHom.mem_ker.1 (SetLike.mem_coe.1 hx)
      have hxx : x * x = 0 := TrivSqZeroExt.ext (by simp [hx0]) (by simp [hx0])
      exact (z.isPrime.mem_or_mem (show x * x ∈ z.asIdeal by
        rw [hxx]; exact z.asIdeal.zero_mem)).elim id id
    exact hz
  have hy : ⊤ ≤ y.1 ⁻¹ᵁ U := by
    intro z _
    obtain ⟨z', rfl⟩ := hsurj z
    change (Spec.map ι ≫ y.1).base z' ∈ U
    rw [hyred]
    exact hk _
  -- the ring maps of `y` and of the identity on the sections over `U`
  let _ := X.hom.sectionsAlgebra U
  have hyX : y.1 ≫ X.hom = Spec.map (CommRingCat.ofHom
      (algebraMap k (TrivSqZeroExt Γ(X.left, W.1) N))) := y.2.trans ht'
  let φy : Γ(X.left, U) →ₐ[k] TrivSqZeroExt Γ(X.left, W.1) N :=
    { toRingHom := (y.1.appLE U ⊤ hy ≫ (Scheme.ΓSpecIso _).hom).hom
      commutes' := fun c => congrArg (fun φ => φ.hom c)
        (structure_appLE_eq X.hom U y.1 hy _ hyX) }
  let ev : Γ(X.left, U) →ₐ[k] k :=
    { toRingHom := ((G.one (𝟙 (Spec (CommRingCat.of k)))).val.appLE U ⊤ he ≫
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom
      commutes' := fun c => congrArg (fun φ => φ.hom c)
        (structure_appLE_eq X.hom U _ he (𝟙 _)
          (by rw [(G.one (𝟙 (Spec (CommRingCat.of k)))).2, Spec.map_id])) }
  have hfst : ∀ r, (φy r).fst = algebraMap k Γ(X.left, W.1) (ev r) := by
    intro r
    have hι : ⊤ ≤ (Spec.map ι ≫ y.1) ⁻¹ᵁ U := le_of_eq (by
      rw [Scheme.Hom.comp_preimage, top_le_iff.1 hy, Scheme.Hom.preimage_top])
    have hι' : ⊤ ≤ (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, W.1))) ≫
        (G.one (𝟙 (Spec (CommRingCat.of k)))).val) ⁻¹ᵁ U := fun z _ => hk _
    have h1 := appLE_specMap_comp y.1 ι U hy hι
    have h2 := appLE_specMap_comp (G.one (𝟙 (Spec (CommRingCat.of k)))).val
      (CommRingCat.ofHom (algebraMap k Γ(X.left, W.1))) U he hι'
    have h3 := appLE_eq_of_eq hyred U ⊤ hι hι'
    exact congrArg (fun φ => φ.hom r)
      (h1.symm.trans ((congrArg (· ≫ (Scheme.ΓSpecIso _).hom) h3).trans h2))
  -- factor `y` through `k ⊕ N → A ⊕ N`
  obtain ⟨φ', hφ'⟩ := exists_baseIncl_comp φy ev hfst
  have hφ'fst : ∀ r, (φ' r).fst = ev r := fun r => by
    apply (algebraMap k Γ(X.left, W.1)).injective
    rw [← hfst r, ← fst_baseIncl (A := Γ(X.left, W.1)), ← AlgHom.comp_apply, hφ']
  let qv : SquareZero.spec k N ⟶ X.left :=
    Spec.map (CommRingCat.ofHom φ'.toRingHom) ≫ hU.fromSpec
  have hq1 : qv ≫ X.hom = SquareZero.toBase k N := by
    have hUφ := (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq X.hom U
      hU).symm
    rw [Category.assoc, hUφ, ← Spec.map_comp, SquareZero.toBase]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => φ'.commutes c)
  have hq2 : SquareZero.basePoint k N ≫ qv = (G.one (𝟙 (Spec (CommRingCat.of k)))).val := by
    refine Eq.trans ?_ (eq_specMap_appLE_fromSpec _ hU he).symm
    change SquareZero.basePoint k N ≫ Spec.map _ ≫ hU.fromSpec = _
    rw [SquareZero.basePoint, ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r => hφ'fst r)
  have hq3 : thickSnd k Γ(X.left, W.1) N ≫ qv = y.1 := by
    refine Eq.trans ?_ (eq_specMap_appLE_fromSpec y.1 hU hy).symm
    change thickSnd k Γ(X.left, W.1) N ≫ Spec.map _ ≫ hU.fromSpec = _
    rw [thickSnd, ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r => DFunLike.congr_fun hφ' r)
  let q : TangentPoints X.hom (G.one (𝟙 (Spec (CommRingCat.of k)))).val N := ⟨qv, hq1, hq2⟩
  refine ⟨(tangentPointOf X G N).symm q, ?_⟩
  rw [Equiv.apply_symm_apply]
  -- `x₀ · (s ≫ q) = x₀ · y = x_D`
  have hmul := G.mul_natural (pullback.snd X.hom (SquareZero.toBase k N) ≫
    SquareZero.toBase k N) t' g rfl (G.fstPoint (SquareZero.toBase k N))
    (G.sndPoint (SquareZero.toBase k N) ⟨q.val, q.property.1⟩)
  have hsnd : schemeHomOverComp g rfl (G.sndPoint (SquareZero.toBase k N) ⟨q.val, q.property.1⟩) =
      y := Subtype.ext ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ qv) hg₂).trans hq3))
  rw [hsnd] at hmul
  have hfin : G.mul t' x₀ y = xD := by
    change G.mul t' x₀ (G.mul t' (G.inv t' x₀) xD) = xD
    rw [← G.mul_assoc, RelativeGroupLaw.mul_inv_cancel, G.one_mul]
  exact (congrArg (fun z : NeronModelInfra.SchemeHomOver t' X.hom => z.1) (hmul.trans hfin) :)

set_option maxHeartbeats 400000 in
theorem exists_translationDerivation_factor_D_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E f)))) →
      ∃ ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] Ω[Γ(X.left, W.1)⁄k],
        (ψ.liftBaseChange Γ(X.left, W.1)).compDer E = KaehlerDifferential.D k Γ(X.left, W.1) := by
  let _ := identityStalkAlgebra X G
  let _ := X.hom.sectionsAlgebra W.1
  intro E hE
  -- The universal derivation, with the opposite actions through the rings themselves.
  let _ : Module Γ(X.left, W.1)ᵐᵒᵖ Ω[Γ(X.left, W.1)⁄k] :=
    Module.compHom _ (RingEquiv.toOpposite Γ(X.left, W.1)).symm.toRingHom
  let _ : Module kᵐᵒᵖ Ω[Γ(X.left, W.1)⁄k] :=
    Module.compHom _ (RingEquiv.toOpposite k).symm.toRingHom
  have : IsCentralScalar Γ(X.left, W.1) Ω[Γ(X.left, W.1)⁄k] := ⟨fun _ _ => rfl⟩
  have : IsCentralScalar k Ω[Γ(X.left, W.1)⁄k] := ⟨fun _ _ => rfl⟩
  have : SMulCommClass Γ(X.left, W.1) Γ(X.left, W.1)ᵐᵒᵖ Ω[Γ(X.left, W.1)⁄k] :=
    ⟨fun a b n => smul_comm a (MulOpposite.unop b) n⟩
  have : IsScalarTower k Γ(X.left, W.1)ᵐᵒᵖ Ω[Γ(X.left, W.1)⁄k] :=
    ⟨fun c b n => smul_assoc c (MulOpposite.unop b) n⟩
  -- The thick point `(x₀, s)` of `X ×_k Spec (k ⊕ Ω)`.
  have hfac := AbelianDeformInvariantDifferentialsSupportThickPoints.thickBase_fac
    (N := Ω[Γ(X.left, W.1)⁄k]) W.2.fromSpec X.hom
    (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq X.hom W.1 W.2).symm
  have hg₁ : pullback.lift _ _ hfac ≫ pullback.fst X.hom (SquareZero.toBase k Ω[Γ(X.left, W.1)⁄k]) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1)
        (TrivSqZeroExt Γ(X.left, W.1) Ω[Γ(X.left, W.1)⁄k]))) ≫ W.2.fromSpec :=
    pullback.lift_fst _ _ hfac
  have hg₂ : pullback.lift _ _ hfac ≫ pullback.snd X.hom (SquareZero.toBase k Ω[Γ(X.left, W.1)⁄k]) =
      Spec.map (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k Ω[Γ(X.left, W.1)⁄k] →ₐ[k]
        TrivSqZeroExt Γ(X.left, W.1) Ω[Γ(X.left, W.1)⁄k]).toRingHom) :=
    pullback.lift_snd _ _ hfac
  -- T5a for the universal derivation gives `ψ`; T1 identifies the same translate.
  obtain ⟨ψ, hψ⟩ := exists_mulRight_thickPoint_eq_derivationPoint_aux X G W
    Ω[Γ(X.left, W.1)⁄k] (KaehlerDifferential.D k Γ(X.left, W.1)) _ hg₁ hg₂
  refine ⟨ψ, ?_⟩
  have h₁ := mulRight_thickPoint_eq_derivationPoint_aux X G W E hE
    Ω[Γ(X.left, W.1)⁄k] ψ _ hg₁ hg₂
  -- Derivation points determine derivations.
  have : IsOpenImmersion W.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec W.2
  have : Mono W.2.fromSpec := IsOpenImmersion.mono _
  have h₂ := Spec.map_injective ((cancel_mono W.2.fromSpec).1 (h₁.symm.trans hψ))
  ext a
  have h₃ := congrArg (fun φ => (φ.hom a).snd) h₂
  simpa only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    snd_derivationAlgHom] using h₃

#print axioms exists_mulRight_thickPoint_eq_derivationPoint_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials
