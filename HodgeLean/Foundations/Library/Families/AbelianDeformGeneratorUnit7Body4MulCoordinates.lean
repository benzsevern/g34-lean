module

import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Homology
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7PureProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesIsoChecks
import all HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesGlue
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorChartChange

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct
attribute [local instance 1100] Preorder.smallCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism
open AbelianDeformCohomology (structureCech structureSections)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformUnpolarized (AugmentationDerivationCoordinates)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs
open AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesIsoChecks
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)

universe u

attribute [local instance] chartChangeModuleProducts

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

private theorem coefficient_cech_ext {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (T : ModuleCat.{u} k) {X : Over (Spec (CommRingCat.of k))} (J : X.left.OrderedAffineCover)
    (n : ℕ) :
    let M := coefficientFunctor ρ T
    let C := structureCech X J
    ∀ a b : M.obj (C.X n),
      (∀ s, (M.map (cechπ J.U (structureSections X) n s)).hom a =
        (M.map (cechπ J.U (structureSections X) n s)).hom b) → a = b := by
  intro M C a b hab
  let e := (cechMapIso M J.U (structureSections X)).hom.f n
  apply (ModuleCat.mono_iff_injective e).mp inferInstance
  apply (cochain_projections_bijective J.U (structureSections X ⋙ M) n).1
  funext s
  exact (ConcreteCategory.congr_hom (cechMapIso_hom_f_comp_π M J.U (structureSections X) n s) a).trans
    ((hab s).trans (ConcreteCategory.congr_hom
      (cechMapIso_hom_f_comp_π M J.U (structureSections X) n s) b).symm)

private theorem coefficient_projection_eq_of_restriction
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (T : ModuleCat.{u} k)
    {C D V : ModuleCat.{u} k} (p : C ⟶ D) (r : D ⟶ V) [IsIso r] :
    let E := coefficientFunctor ρ T
    ∀ (y : E.obj C) (a : C) (t : T),
      (E.map (p ≫ r)).hom y = (show (E.obj V : Type u) from r.hom (p.hom a) ⊗ₜ[k] t) →
      (E.map p).hom y = (E.map p).hom (show (E.obj C : Type u) from a ⊗ₜ[k] t) := by
  intro E y a t hy
  have hTmul : (E.map (p ≫ r)).hom (show (E.obj C : Type u) from a ⊗ₜ[k] t) =
      (show (E.obj V : Type u) from r.hom (p.hom a) ⊗ₜ[k] t) := by
    change TensorProduct.map (p ≫ r).hom (LinearMap.id : T →ₗ[k] T) (a ⊗ₜ[k] t) = _
    rw [TensorProduct.map_tmul, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.id_apply]
  have hMap := E.map_comp p r
  apply (ModuleCat.mono_iff_injective (E.map r)).mp inferInstance
  exact (ConcreteCategory.congr_hom hMap y).symm.trans
    (hy.trans (hTmul.symm.trans (ConcreteCategory.congr_hom hMap
      (show (E.obj C : Type u) from a ⊗ₜ[k] t))))

private def multiplicationTuplePair {X : Scheme.{u}} [X.IsSeparated]
    {K : X.OrderedAffineCover} {m : X ⟶ X} (F : MorphismCover m K K)
    (s : Fin 2 → F.cover.ι) : AffinePair m (inter F.opens s) := by
  have hs : (inter F.opens s).1 = inter F.cover.U s := by
    rw [inter_eq_iInf, Prod.fst_iInf, inter_eq_iInf]
  have ht : (inter F.opens s).2 = inter (fun i => K.U (F.target i)) s := by
    rw [inter_eq_iInf, Prod.snd_iInf, inter_eq_iInf]
  exact ⟨_, _, hs.ge, ht.ge,
    by rw [inter_eq_iInf]; exact IsAffineOpen.iInf fun i => F.cover.isAffineOpen (s i),
    by rw [inter_eq_iInf]; exact IsAffineOpen.iInf fun i => K.isAffineOpen (F.target (s i)),
    by rw [← hs, ← ht]; exact inter_opens_le_preimage F s⟩

private theorem multiplicationTuplePair_source {X : Scheme.{u}} [X.IsSeparated]
    {K : X.OrderedAffineCover} {m : X ⟶ X} (F : MorphismCover m K K)
    (s : Fin 2 → F.cover.ι) :
    (multiplicationTuplePair F s).source = (inter F.opens s).1 := by
  change inter F.cover.U s = (inter F.opens s).1
  symm
  rw [inter_eq_iInf, Prod.fst_iInf, inter_eq_iInf]

set_option maxHeartbeats 400000 in
private theorem multiplication_cochain_chart
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (residue : S →ₐ[k] k) (I₀ : Ideal S)
    (G₀ : CommGrp (Over (Spec (CommRingCat.of k)))) [G₀.X.left.IsSeparated]
    {X : Scheme.{u}} [X.IsSeparated] (pBase : X ⟶ Spec (CommRingCat.of S))
    (φ : G₀.X.left ⟶ X) (hAffine : ∀ V : X.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
    {U : G₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg G₀.X.hom U; Γ(G₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg G₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver G₀.X hU = 1)
    (coordinates : letI := sectionAlg G₀.X.hom U; AugmentationDerivationCoordinates (I := I₀) ε)
    {K : X.OrderedAffineCover} (j : X ⟶ X) (j₀ : G₀.X ⟶ G₀.X) (F : MorphismCover j K K)
    (e : letI := sectionAlg G₀.X.hom U
      AlongCoordinateFamily (residue : S →+* k) coordinates.coefficients G₀.X pBase I₀ φ j)
    (he : IsAlongTensorCoordinates residue I₀ G₀ pBase φ j j₀ hU ε hunit coordinates e)
    (s : Fin 2 → F.cover.ι)
    (P : AffinePair j (inter F.opens s))
    (hS : φ ⁻¹ᵁ P.source ≤ inter (preimageOrderedAffineCover φ hAffine F.cover).U s)
    (hV₀ : IsAffineOpen (φ ⁻¹ᵁ P.target))
    (h₀ : φ ⁻¹ᵁ P.source ≤ j₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target)) :
    letI := sectionAlg G₀.X.hom U
    letI := sectionAlg pBase P.source
    letI := sectionAlg G₀.X.hom (φ ⁻¹ᵁ P.source)
    letI := sectionAlg G₀.X.hom (φ ⁻¹ᵁ P.target)
    let q := pullSections j₀.left j₀.w h₀
    letI : Algebra Γ(G₀.X.left, φ ⁻¹ᵁ P.target) Γ(G₀.X.left, φ ⁻¹ᵁ P.source) :=
      q.toRingHom.toAlgebra
    letI : IsScalarTower k Γ(G₀.X.left, φ ⁻¹ᵁ P.target) Γ(G₀.X.left, φ ⁻¹ᵁ P.source) :=
      IsScalarTower.of_algHom q
    let A := Γ(G₀.X.left, φ ⁻¹ᵁ P.source)
    let opens := fun i : F.cover.ι => φ ⁻¹ᵁ F.cover.U i
    let B := derivationsAlongPresheaf (p := pBase) (q := pBase) j I₀
    let M := morphismCech (p := pBase) (q := pBase) j I₀ F
    let E := coefficientFunctor (residue : S →+* k) coordinates.coefficients
    let Q := morphismCechIso (residue : S →+* k) coordinates.coefficients G₀.X pBase I₀ φ hAffine j F e he.natural
    let res := (structureSections G₀.X).map (homOfLE hS).op
    ∀ (c : Γ(X, P.source) ⊗[S] I₀ →+ A ⊗[k] I₀),
      (∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE P.source (φ ⁻¹ᵁ P.source) le_rfl).hom a ⊗ₜ[k] i) →
      ∀ (z : M.X 1) (d : Derivation k Γ(G₀.X.left, φ ⁻¹ᵁ P.target) (A ⊗[k] I₀)),
        (∀ a, d ((φ.appLE P.target (φ ⁻¹ᵁ P.target) le_rfl).hom a) =
          c ((((cechπ F.opens B 1 s).hom z).val P).val a)) →
        coordinates.equiv A ((E.map (cechπ opens (structureSections G₀.X) 1 s ≫ res)).hom
          ((Q.hom.f 1).hom z)) =
          translatedAffineChartCoordinates G₀ (affineOpenOver G₀.X hU) ε (hunit A)
            (affineOpenOver G₀.X hV₀) d := by
  letI := sectionAlg G₀.X.hom U
  letI := sectionAlg pBase P.source
  letI := sectionAlg G₀.X.hom (φ ⁻¹ᵁ P.source)
  letI := sectionAlg G₀.X.hom (φ ⁻¹ᵁ P.target)
  intro q
  letI : Algebra Γ(G₀.X.left, φ ⁻¹ᵁ P.target) Γ(G₀.X.left, φ ⁻¹ᵁ P.source) := q.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(G₀.X.left, φ ⁻¹ᵁ P.target) Γ(G₀.X.left, φ ⁻¹ᵁ P.source) :=
    IsScalarTower.of_algHom q
  intro A opens B M E Q res c hc z d hd
  have hAff := hAffine (inter F.opens s).1 (by
    rw [inter_eq_iInf, Prod.fst_iInf]
    exact IsAffineOpen.iInf fun i => F.cover.isAffineOpen (s i))
  have hπ := morphismCechIso_hom_f_comp_π (residue : S →+* k) coordinates.coefficients G₀.X pBase I₀ φ hAffine
    j F e he.natural 1 s hAff
  have hRes : (structureSections G₀.X).map (eqToHom (preimage_inter_opens_fst φ F s).symm).op ≫ res =
      (structureSections G₀.X).map (homOfLE (φ.preimage_mono P.le_source)).op := by
    refine ((structureSections G₀.X).map_comp
      (eqToHom (preimage_inter_opens_fst φ F s).symm).op (homOfLE hS).op).symm.trans ?_
    apply congrArg (structureSections G₀.X).map
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  have hπ' : Q.hom.f 1 ≫ E.map (cechπ opens (structureSections G₀.X) 1 s) =
      cechπ F.opens B 1 s ≫ (e _ (inter_opens_le_preimage F s) hAff).hom ≫
        E.map ((structureSections G₀.X).map (eqToHom (preimage_inter_opens_fst φ F s).symm).op) := hπ
  have hcπ : Q.hom.f 1 ≫ E.map (cechπ opens (structureSections G₀.X) 1 s ≫ res) =
      cechπ F.opens B 1 s ≫ (e _ (inter_opens_le_preimage F s) hAff).hom ≫
        E.map ((structureSections G₀.X).map (homOfLE (φ.preimage_mono P.le_source)).op) := by
    let p := cechπ opens (structureSections G₀.X) 1 s
    have hMap : Q.hom.f 1 ≫ E.map (p ≫ res) = (Q.hom.f 1 ≫ E.map p) ≫ E.map res :=
      (congrArg (Q.hom.f 1 ≫ ·) (E.map_comp p res)).trans (Category.assoc _ _ _).symm
    have hLast : E.map ((structureSections G₀.X).map
        (eqToHom (preimage_inter_opens_fst φ F s).symm).op) ≫ E.map res =
        E.map ((structureSections G₀.X).map (homOfLE (φ.preimage_mono P.le_source)).op) :=
      (E.map_comp _ _).symm.trans (congrArg E.map hRes)
    exact hMap.trans ((congrArg (· ≫ E.map res) hπ').trans
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (fun f => cechπ F.opens B 1 s ≫ (e _ (inter_opens_le_preimage F s) hAff).hom ≫ f) hLast))))
  have hev := ConcreteCategory.congr_hom hcπ z
  have hchart := he.chart _ (inter_opens_le_preimage F s) hAff P hV₀ h₀ c hc
    ((cechπ F.opens B 1 s).hom z) d hd
  exact (congrArg (coordinates.equiv A) hev).trans hchart

private theorem threefold_tensor_addHom_ext {k A B C D : Type u} [Field k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module k A] [Module k B] [Module k C]
    (f g : (A ⊗[k] B) ⊗[k] C →+ D)
    (h : ∀ a b c, f ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = g ((a ⊗ₜ[k] b) ⊗ₜ[k] c)) : f = g := by
  apply AddMonoidHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul t c =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add t t' ht ht' => simp only [TensorProduct.add_tmul, map_add, ht, ht']
    | tmul a b => exact h a b c

private theorem multiplication_homology_of_cycles
    {k S : Type u} [Field k] [CommRing S]
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (M N : CochainComplex (ModuleCat.{u} S) ℕ)
    (q : M ⟶ N)
    {V I T : Type u} [AddCommGroup V] [AddCommGroup I] [AddCommGroup T]
    [Module k V] [Module k I] [Module k T]
    (A : M.homology 1 ≃+ ((C.homology 1 ⊗[k] V) ⊗[k] I))
    (eL : (V ⊗[k] I) ≃ₗ[k] T) (eH : N.homology 1 ≃+ (C.homology 1 ⊗[k] T))
    (pureCochain : C.cycles 1 → T → N.X 1)
    (heH : ∀ (w : N.cycles 1) (z : C.cycles 1) (t : T),
      (N.iCycles 1).hom w = pureCochain z t →
        eH ((N.homologyπ 1).hom w) = (C.homologyπ 1).hom z ⊗ₜ[k] t)
    (hPure : ∀ (w : C.cycles 1) (v : V) (i : I), ∃ z : M.cycles 1,
      A ((M.homologyπ 1).hom z) = (((C.homologyπ 1).hom w) ⊗ₜ[k] v) ⊗ₜ[k] i ∧
      (q.f 1).hom ((M.iCycles 1).hom z) = pureCochain w (eL (v ⊗ₜ[k] i)))
    (x : M.homology 1) :
    eH ((HomologicalComplex.homologyMap q 1).hom x) =
      (TensorProduct.congr (LinearEquiv.refl k _) eL)
        ((TensorProduct.assoc k _ _ _) (A x)) := by
  let f := eH.toAddMonoidHom.comp
    ((HomologicalComplex.homologyMap q 1).hom.toAddMonoidHom.comp A.symm.toAddMonoidHom)
  let g := ((TensorProduct.assoc k (C.homology 1) V I).trans
    (TensorProduct.congr (LinearEquiv.refl k (C.homology 1)) eL)).toLinearMap.toAddMonoidHom
  suffices h : f = g by
    have hx := DFunLike.congr_fun h (A x)
    change eH ((HomologicalComplex.homologyMap q 1).hom (A.symm (A x))) = _ at hx
    rw [A.symm_apply_apply] at hx
    exact hx
  apply threefold_tensor_addHom_ext
  intro w v i
  change eH ((HomologicalComplex.homologyMap q 1).hom (A.symm ((w ⊗ₜ[k] v) ⊗ₜ[k] i))) =
    (TensorProduct.congr (LinearEquiv.refl k _) eL) ((TensorProduct.assoc k _ _ _) ((w ⊗ₜ[k] v) ⊗ₜ[k] i))
  rw [TensorProduct.assoc_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance w
  obtain ⟨z, hz, hq⟩ := hPure w v i
  have hz' : A.symm ((((C.homologyπ 1).hom w) ⊗ₜ[k] v) ⊗ₜ[k] i) = (M.homologyπ 1).hom z :=
    (congrArg A.symm hz).symm.trans (A.symm_apply_apply _)
  let zN := (HomologicalComplex.cyclesMap q 1).hom z
  have hzN : (HomologicalComplex.homologyMap q 1).hom ((M.homologyπ 1).hom z) =
      (N.homologyπ 1).hom zN :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality q 1) z
  refine (congrArg (fun y => eH ((HomologicalComplex.homologyMap q 1).hom y)) hz').trans ?_
  refine (congrArg eH hzN).trans (heH zN w (eL (v ⊗ₜ[k] i)) ?_)
  exact (show (N.iCycles 1).hom zN = (q.f 1).hom ((M.iCycles 1).hom z) from
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i q 1) z).trans hq

section PureDerivationCoordinates

attribute [local irreducible] translatedAffineChartCoordinates

open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesGlue in
set_option maxHeartbeats 400000 in
private theorem multiplication_pure_derivation_coordinates
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    (j : X ⟶ X) {O : X.left.Opens × X.left.Opens} (P : AffinePair j.left O) :
    let X₀ := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let W := φ ⁻¹ᵁ P.source
    let V := φ ⁻¹ᵁ P.target
    let j₀ := (BC[ρ]).map j
    ∀ (hW : IsAffineOpen W) (hV : IsAffineOpen V) (h₀ : W ≤ j₀.left ⁻¹ᵁ V)
      (hφ : IsPullback φ X₀.hom pBase σ[(ρ.comp π : R' →+* k)])
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    letI := sectionAlg X₀.hom W
    letI := sectionAlg X₀.hom V
    letI := sectionAlg pBase P.source
    let f := pullSections j₀.left j₀.w h₀
    letI : Algebra Γ(X₀.left, V) Γ(X₀.left, W) := f.toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.left, V) Γ(X₀.left, W) := IsScalarTower.of_algHom f
    let A := Γ(X₀.left, W)
    let C := Γ(X₀.left, V)
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (D : Type u) [CommRing D] [Algebra k D],
        letI := commGroupOfPoints (affineOver k D) G₀
        affineOverMap ((Algebra.ofId k D).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (a : A) (v : Lie X₀ G) (i : I₀) (t : coordinates.coefficients)
      (ht : ∀ x : Γ(X₀.left, U), ∃ hx : ⊤ ≤ (tangentPoint X₀ G v).val ⁻¹ᵁ U,
        coordinates.evaluate x t =
          ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
            (((tangentPoint X₀ G v).val.appLE U ⊤ hx).hom x)).snd • i)
      (d : derivationsAlongAt (p := pBase) (q := pBase) j.left I₀ P.le_preimage)
      (hp : IsPureInvariantDerivation π ρ X j P a v i d)
      (c' : (Γ(X.left, P.source) ⊗[R'] I₀) ≃+ (A ⊗[k] I₀))
      (hc' : ∀ b u, c' (b ⊗ₜ[R'] u) = (φ.appLE P.source W le_rfl).hom b ⊗ₜ[k] u)
      (d₀ : Derivation k C (A ⊗[k] I₀))
      (hd₀ : ∀ y, d₀ ((φ.appLE P.target V le_rfl).hom y) = c' (d.val y)),
    translatedAffineChartCoordinates (A := A) (M := A ⊗[k] I₀)
      G₀ (affineOpenOver X₀ hU) ε (hunit A) (affineOpenOver X₀ hV) d₀ =
      coordinates.equiv A (a ⊗ₜ[k] t) := by
  intro X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ G pBase I₀ W V j₀ hW hV h₀ hφ U hU
  letI := sectionAlg X₀.hom U
  letI := sectionAlg X₀.hom W
  letI := sectionAlg X₀.hom V
  letI := sectionAlg pBase P.source
  intro f
  letI : Algebra Γ(X₀.left, V) Γ(X₀.left, W) := f.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.left, V) Γ(X₀.left, W) := IsScalarTower.of_algHom f
  intro A C ε hunit coordinates a v i t ht d hp c' hc' d₀ hd₀
  obtain ⟨hB, c, hc, hpt, hd⟩ := hp
  let r : DualNumber k →ₐ[k] DualNumber A := DualNumber.lift
    ⟨(Algebra.ofId k (DualNumber A), DualNumber.eps),
      DualNumber.eps_mul_eps, fun _ => mul_comm _ _⟩
  let b : Spec (CommRingCat.of (DualNumber A)) ⟶ X₀.left :=
    σ[TrivSqZeroExt.inlHom A A] ≫ hW.fromSpec ≫ j₀.left
  let τ : Spec (CommRingCat.of (DualNumber A)) ⟶ X₀.left :=
    σ[r.toRingHom] ≫ (tangentPoint X₀ G v).val
  have hB' : τ ≫ X₀.hom = b ≫ X₀.hom := hB
  let b' : Over.mk (b ≫ X₀.hom) ⟶ X₀ := Over.homMk b rfl
  let τ' : Over.mk (b ≫ X₀.hom) ⟶ X₀ := Over.homMk τ hB'
  have hpt' : ⊤ ≤ (b' * τ').left ⁻¹ᵁ V := hpt
  let s : Γ(X.left, P.target) ⟶ Γ(X₀.left, V) := φ.appLE P.target V le_rfl
  let coeff (y : C) : A :=
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom.hom
      (((b' * τ').left.appLE V ⊤ hpt').hom y)).snd
  have hdPure : ∀ y : C, d₀ y = (a * coeff y) ⊗ₜ[k] i := by
    have hs : Function.Surjective s.hom :=
      closedFibre_appLE_surjective pBase X₀.hom φ (ρ.comp π) (by exact hφ) P.target P.affine_target
    intro y
    obtain ⟨b₀, rfl⟩ := hs y
    refine (hd₀ b₀).trans ?_
    refine (coefficient_unique I₀ X₀.hom pBase (φ.appLE P.source W le_rfl)
      c'.toAddMonoidHom c (by exact hc') (by exact hc) (d.val b₀)).trans ?_
    exact hd b₀
  letI : Module Γ(X₀.left, U) (A ⊗[k] I₀) :=
    Module.compHom (A ⊗[k] I₀) ((Algebra.ofId k A).comp ε).toRingHom
  let dUnit : Derivation k Γ(X₀.left, U) (A ⊗[k] I₀) :=
    translatedAffineChartCoordinates (A := A) (M := A ⊗[k] I₀)
      G₀ (affineOpenOver X₀ hU) ε (hunit A) (affineOpenOver X₀ hV) d₀
  refine Derivation.ext fun x => ?_
  obtain ⟨hx, heval⟩ := ht x
  let tangentCoeff : Γ(X₀.left, U) → k := fun y =>
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
      (((tangentPoint X₀ G v).val.appLE U ⊤ hx).hom y)).snd
  have hUnit : ∀ y : Γ(X₀.left, U), dUnit y = a ⊗ₜ[k] (tangentCoeff y • i) :=
    (AbelianDeformGeneratorUnit7PureProofs.translatedAffineChartCoordinates_eq_iff_pure
      (I := I₀) G₀ (U := U) hU ε hunit j₀ (W₀ := W) (V₀ := V)
      hW hV h₀ a v i hx (by exact hB') (by exact hpt') d₀).2 (by exact hdPure)
  change dUnit x = coordinates.equiv A (a ⊗ₜ[k] t) x
  rw [coordinates.equiv_tmul, heval]
  exact hUnit x

end PureDerivationCoordinates

set_option maxHeartbeats 400000 in
private theorem multiplication_pure_cochain_chart
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [X.left.IsSeparated] {K : X.left.OrderedAffineCover} :
    let X₀ := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let residue := ρ.comp π
    ∀ [X₀.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (j : X ⟶ X) (F : MorphismCover j.left K K),
    let j₀ := (BC[ρ]).map j
    ∀ (e : AlongCoordinateFamily (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ j.left)
      (he : IsAlongTensorCoordinates residue I₀ G₀ pBase φ j.left j₀ hU ε hunit coordinates e)
      (hφ : IsPullback φ X₀.hom pBase σ[(residue : R' →+* k)])
      (hsmall : I₀ * RingHom.ker (residue : R' →+* k) = ⊥)
      (s : Fin 2 → F.cover.ι) (P : AffinePair j.left (inter F.opens s)),
    let J := preimageOrderedAffineCover φ hAffine F.cover
    let B := derivationsAlongPresheaf (p := pBase) (q := pBase) j.left I₀
    let M := morphismCech (p := pBase) (q := pBase) j.left I₀ F
    let E := coefficientFunctor (residue : R' →+* k) coordinates.coefficients
    let Q := morphismCechIso (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ hAffine
      j.left F e he.natural
    ∀ (hS : φ ⁻¹ᵁ P.source ≤ inter J.U s)
      (a : Γ(X₀.left, inter J.U s)) (z : M.X 1)
      (v : Lie X₀ G) (i : I₀) (t : coordinates.coefficients)
      (ht : ∀ x : Γ(X₀.left, U), ∃ hx : ⊤ ≤ (tangentPoint X₀ G v).val ⁻¹ᵁ U,
        coordinates.evaluate x t =
          ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
            (((tangentPoint X₀ G v).val.appLE U ⊤ hx).hom x)).snd • i)
      (hp : IsPureInvariantDerivation π ρ X j P (sectionRes X₀.hom hS a) v i
        (((cechπ F.opens B 1 s).hom z).val P)),
    letI := sectionAlg X₀.hom (φ ⁻¹ᵁ P.source)
    let res := (structureSections X₀).map (homOfLE hS).op
    (E.map (cechπ J.U (structureSections X₀) 1 s ≫ res)).hom ((Q.hom.f 1).hom z) =
      sectionRes X₀.hom hS a ⊗ₜ[k] t := by
  intro X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ G pBase I₀ residue hSeparated hAffine U hU
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates j F j₀ e he hφ hsmall s P J B M E Q hS a z v i t ht hp
  have hbase : j.left ≫ pBase = pBase := by
    dsimp only [pBase]
    rw [← Category.assoc, Over.w]
  have hj₀ : j₀.left ≫ φ = φ ≫ j.left := by
    let r := σ[(ρ : R →+* k)]
    have hs : (φ ≫ j.left) ≫ X.hom = pullback.snd X.hom r ≫ r :=
      (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) j.w).trans pullback.condition)
    exact pullback.lift_fst (φ ≫ j.left) (pullback.snd X.hom r) hs
  let h₀ : φ ⁻¹ᵁ P.source ≤ j₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target) := by
    rw [← Scheme.Hom.comp_preimage, hj₀, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono P.le_preimage
  let V₀ := hAffine _ P.affine_target
  letI := sectionAlg X₀.hom (φ ⁻¹ᵁ P.source)
  letI := sectionAlg X₀.hom (φ ⁻¹ᵁ P.target)
  intro res
  let q := pullSections j₀.left j₀.w h₀
  letI : Algebra Γ(X₀.left, φ ⁻¹ᵁ P.target) Γ(X₀.left, φ ⁻¹ᵁ P.source) :=
    q.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.left, φ ⁻¹ᵁ P.target) Γ(X₀.left, φ ⁻¹ᵁ P.source) :=
    IsScalarTower.of_algHom q
  let a' := sectionRes X₀.hom hS a
  let d := ((cechπ F.opens B 1 s).hom z).val P
  obtain ⟨c', hc', hder⟩ := exists_closedFibre_derivations_on_sections
    (p := pBase) (q := pBase) (p₀ := X₀.hom) (q₀ := X₀.hom) j.left j₀.left φ φ
      (by exact hbase) j₀.w (by exact hj₀) P.affine_source P.affine_target P.le_preimage h₀
      residue I₀ (by exact hsmall) (by exact hφ) (by exact hφ)
  obtain ⟨d₀, hd₀⟩ := hder d
  apply (coordinates.equiv Γ(X₀.left, φ ⁻¹ᵁ P.source)).injective
  refine (multiplication_cochain_chart residue I₀ G₀ pBase φ hAffine hU ε hunit
    coordinates j.left j₀ F e (by exact he) s P hS V₀ h₀ c'.toAddMonoidHom
      (by exact hc') z d₀ (by exact hd₀)).trans ?_
  exact multiplication_pure_derivation_coordinates π ρ X j P
    (hAffine _ P.affine_source) V₀ h₀ (by exact hφ) hU ε hunit coordinates a' v i t
      (by intro x; exact ht x) d (by exact hp) c' (by exact hc') d₀ (by exact hd₀)

set_option maxHeartbeats 400000 in
private theorem multiplication_homology_coordinates
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [X.left.IsSeparated] {K : X.left.OrderedAffineCover} :
    let X₀ : Over (Spec (CommRingCat.of k)) := (BC[ρ]).obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let pBase := X.hom ≫ σ[(π : R' →+* R)]
    let I₀ := RingHom.ker (π : R' →+* R)
    let residue := ρ.comp π
    ∀ [X₀.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I₀) ε)
      (j : X ⟶ X) (F : MorphismCover j.left K K),
    let j₀ := (BC[ρ]).map j
    ∀ (e : AlongCoordinateFamily (residue : R' →+* k) coordinates.coefficients X₀ pBase I₀ φ j.left)
      (he : IsAlongTensorCoordinates residue I₀ G₀ pBase φ j.left j₀ hU ε hunit coordinates e)
      (hφ : IsPullback φ X₀.hom pBase σ[(residue : R' →+* k)])
      (hsmall : I₀ * RingHom.ker (residue : R' →+* k) = ⊥)
      (coord : InvariantDefectCoordinates π ρ X K),
    letI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
      (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
    let J := F.cover.affinePullback φ
    let C := structureCech X₀ J
    let M := morphismCech (p := pBase) (q := pBase) j.left I₀ F
    let T := coordinates.coefficients
    let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let E := coefficientFunctor (residue : R' →+* k) T
    let N := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj C
    let Q := morphismCechIso (residue : R' →+* k) T X₀ pBase I₀ φ hAffine j.left F e he.natural
    ∀ (eL : (Lie X₀ G ⊗[k] I₀) ≃ₗ[k] T)
      (heL : ∀ (v : Lie X₀ G) (i : I₀) (x : Γ(X₀.left, U)),
        ∃ hx : ⊤ ≤ (tangentPoint X₀ G v).val ⁻¹ᵁ U,
          coordinates.evaluate x (eL (v ⊗ₜ[k] i)) =
            ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
              (((tangentPoint X₀ G v).val.appLE U ⊤ hx).hom x)).snd • i)
      (eH : N.homology 1 ≃+ (C.homology 1 ⊗[k] T))
      (heH : ∀ (w : N.cycles 1) (z : C.cycles 1) (t : T),
        (N.iCycles 1).hom w = (show (N.X 1 : Type u) from (C.iCycles 1).hom z ⊗ₜ[k] t) →
        eH ((N.homologyπ 1).hom w) = (C.homologyπ 1).hom z ⊗ₜ[k] t)
      (x : M.homology 1),
      eH ((HomologicalComplex.homologyMap Q.hom 1).hom x) =
        (TensorProduct.congr (LinearEquiv.refl k _) eL)
          ((TensorProduct.assoc k _ _ _) (coord.equiv j F J x)) := by
  intro X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ pBase I₀ residue hSeparated hAffine U hU
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates j F j₀ e he hφ hsmall coord
  letI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  intro J C M T G E N Q eL heL eH heH x
  let A := coord.equiv j F J
  let q : M ⟶ N := Q.hom
  refine multiplication_homology_of_cycles C M N q (V := Lie X₀ G) (I := I₀) (T := T) A eL eH
    (fun w t => (C.iCycles 1).hom w ⊗ₜ[k] t) (by
      intro w z t hw
      exact heH w z t hw) ?_ x
  intro w v i
  obtain ⟨z, hz, hpure⟩ := coord.pure_cycle j F w v i
  refine ⟨z, hz, ?_⟩
  apply coefficient_cech_ext (residue : R' →+* k) T J
  intro s
  let P := multiplicationTuplePair F s
  obtain ⟨hS, hp⟩ := hpure s P
  let proj := cechπ J.U (structureSections X₀) 1 s
  let res := (structureSections X₀).map (homOfLE hS).op
  have hS' : φ ⁻¹ᵁ P.source = inter J.U s :=
    (congrArg (fun V : X.left.Opens => φ ⁻¹ᵁ V) (multiplicationTuplePair_source F s)).trans
      (preimage_inter_opens_fst φ F s)
  haveI : IsIso (homOfLE hS : (φ ⁻¹ᵁ P.source) ⟶ inter J.U s) := by
    rw [show homOfLE hS = eqToHom hS' from Subsingleton.elim _ _]
    infer_instance
  haveI : IsIso res := inferInstanceAs
    (IsIso ((structureSections X₀).map (homOfLE hS).op))
  let z₁ : M.X 1 := (M.iCycles 1).hom z
  let w₁ : C.X 1 := (C.iCycles 1).hom w
  let t : T := eL (v ⊗ₜ[k] i)
  refine coefficient_projection_eq_of_restriction (residue : R' →+* k) T proj res
    ((q.f 1).hom z₁) w₁ t ?_
  let a : Γ(X₀.left, inter J.U s) := proj.hom w₁
  have hres : res.hom a = sectionRes X₀.hom hS a := rfl
  change (E.map (proj ≫ res)).hom ((q.f 1).hom z₁) =
    (show (E.obj ((structureSections X₀).obj (op (φ ⁻¹ᵁ P.source))) : Type u) from
      res.hom a ⊗ₜ[k] t)
  rw [hres]
  exact multiplication_pure_cochain_chart π ρ X hAffine hU ε hunit coordinates j F e
    (by exact he) (by exact hφ) (by exact hsmall) s P hS a z₁ v i t
      (by intro b; exact heL v i b) (by exact hp)


open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs in
private theorem normalized_overlap_product_coordinates
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
    [Module k M] [Module B M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k B M] [IsScalarTower B A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1)
    (p₀ q₀ : affineOver k A ⟶ G.X)
    (p q : affineOver k (TrivSqZeroExt A M) ⟶ G.X)
    (dp dq : Derivation k B M) :
    letI := commGroupOfPoints (affineOver k A) G
    letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
    let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
    let unit := unitDerivationLiftsEquiv (M := M) G j hj
    (r ≫ p₀)⁻¹ * p = (unit dp).val →
    (r ≫ q₀)⁻¹ * q = (unit dq).val →
    (r ≫ (p₀ * q₀))⁻¹ * (p * q) = (unit (dp + dq)).val := by
  dsimp only
  letI := commGroupOfPoints (affineOver k A) G
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
  let unit := unitDerivationLiftsEquiv (M := M) G j hj
  intro hp hq
  calc
    (r ≫ (p₀ * q₀))⁻¹ * (p * q) = ((r ≫ p₀) * (r ≫ q₀))⁻¹ * (p * q) :=
      congrArg (fun x => x⁻¹ * (p * q)) ((precomposePoints G r).map_mul p₀ q₀)
    _ = ((r ≫ q₀)⁻¹ * (r ≫ p₀)⁻¹) * (p * q) :=
      congrArg (· * (p * q)) (mul_inv_rev (r ≫ p₀) (r ≫ q₀))
    _ = ((r ≫ p₀)⁻¹ * p) * ((r ≫ q₀)⁻¹ * q) := by ac_rfl
    _ = (unit (dp + dq)).val := by
      rw [hp, hq]
      exact (unitDerivationLiftsEquiv_add G j hj dp dq).symm

private theorem openApp_isoSpec_inv {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (β : (U : Scheme.{u}) ⟶ (V : Scheme.{u})) :
    Spec.map (openApp β) ≫ hV.isoSpec.inv = hU.isoSpec.inv ≫ β := by
  have h : β ≫ hV.isoSpec.hom = hU.isoSpec.hom ≫ Spec.map (openApp β) := by
    change β ≫ V.toSpecΓ = U.toSpecΓ ≫ Spec.map (openApp β)
    simp only [Scheme.Opens.toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality_assoc,
      openApp, Spec.map_comp]
    rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  apply (cancel_mono hV.isoSpec.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h,
    Iso.inv_hom_id_assoc]

private theorem overlap_chart_ring_lift {X Y Xred Z : Scheme.{u}}
    {U : X.Opens} {V : Y.Opens} {W : Xred.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (red : (W : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (q : Γ(X, U) ⟶ Γ(Xred, W)) (hRed : openApp red = q)
    (β₀ β₁ : (U : Scheme.{u}) ⟶ (V : Scheme.{u}))
    (hβ : red ≫ β₀ = red ≫ β₁)
    (eV : (V : Scheme.{u}) ⟶ Z) :
    let D := CommRingCat.pullbackCone q q
    let ι₀ := hU.isoSpec.hom ≫ Spec.map D.fst
    let ι₁ := hU.isoSpec.hom ≫ Spec.map D.snd
    ∀ (hD : IsPushout red red ι₀ ι₁) (f : Spec D.pt ⟶ Z),
      ι₀ ≫ f = β₀ ≫ eV → ι₁ ≫ f = β₁ ≫ eV →
      ∃ a : Γ(Y, V) ⟶ D.pt,
        a ≫ D.fst = openApp β₀ ∧ a ≫ D.snd = openApp β₁ ∧
          Spec.map a ≫ hV.isoSpec.inv ≫ eV = f := by
  intro D ι₀ ι₁ hD f hf₀ hf₁
  have hb : openApp β₀ ≫ q = openApp β₁ ≫ q := by
    rw [← hRed, openApp_comp, openApp_comp, hβ]
  let hd := CommRingCat.pullbackConeIsLimit q q
  let a : Γ(Y, V) ⟶ D.pt := PullbackCone.IsLimit.lift hd _ _ hb
  have ha₀ : a ≫ D.fst = openApp β₀ := PullbackCone.IsLimit.lift_fst hd _ _ hb
  have ha₁ : a ≫ D.snd = openApp β₁ := PullbackCone.IsLimit.lift_snd hd _ _ hb
  have leg (β : (U : Scheme.{u}) ⟶ (V : Scheme.{u})) :
      hU.isoSpec.hom ≫ Spec.map (openApp β) ≫ hV.isoSpec.inv ≫ eV = β ≫ eV := by
    rw [← Category.assoc (Spec.map (openApp β)), openApp_isoSpec_inv hU hV,
      Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨a, ha₀, ha₁, hD.hom_ext ?_ ?_⟩
  · rw [show ι₀ = hU.isoSpec.hom ≫ Spec.map D.fst from rfl,
      Category.assoc, ← Spec.map_comp_assoc, ha₀, leg, hf₀]
  · rw [show ι₁ = hU.isoSpec.hom ≫ Spec.map D.snd from rfl,
      Category.assoc, ← Spec.map_comp_assoc, ha₁, leg, hf₁]

open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesGlue

section OverlapPoint

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R']
variable {π : R' →+* R} {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)}
variable {X₀ : Over (Spec (.of k))} {φ : X₀.left ⟶ X}
variable (ρ' : R' →ₐ[k] k) (hφ : IsPullback φ X₀.hom (f ≫ σ[π]) σ[ρ'.toRingHom])
variable (hsmall : RingHom.ker π * RingHom.ker ρ'.toRingHom = ⊥)

set_option maxHeartbeats 400000 in
private theorem overlap_chart_point
    {U V W Z : X.Opens} (A : ChartLift f π U) (B : ChartLift f π V)
    (hW : W ≤ U) (hZ : Z ≤ V)
    (hAW : IsAffineOpen (A.liftOpen ⟨W, hW⟩)) (hBZ : IsAffineOpen (B.liftOpen ⟨Z, hZ⟩))
    (hWa : IsAffineOpen W) (hZa : IsAffineOpen Z) (hZ₀ : IsAffineOpen (φ ⁻¹ᵁ Z))
    (I : IdealSections A hW) (g : X ⟶ X) (hg : g ≫ (f ≫ σ[π]) = f ≫ σ[π])
    (g₀ : X₀ ⟶ X₀) (hg₀ : g₀.left ≫ φ = φ ≫ g)
    (h : W ≤ g ⁻¹ᵁ Z) (h₀ : φ ⁻¹ᵁ W ≤ g₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Z))
    (d : derivationsAlongAt (p := f ≫ σ[π]) (q := f ≫ σ[π]) g (RingHom.ker π) h)
    (β₀ β₁ : (A.liftOpen ⟨W, hW⟩ : Scheme.{u}) ⟶ (B.liftOpen ⟨Z, hZ⟩ : Scheme.{u}))
    (hβ : reduceOpen A hW ≫ β₀ = reduceOpen A hW ≫ β₁)
    (hβred : reduceOpen A hW ≫ β₀ = mapBetweenOpens g h ≫ reduceOpen B hZ)
    (hDiff : ∀ x, (openApp β₀).hom x - (openApp β₁).hom x = I.coeff (d.val ((B.reduce hZ).hom x)))
    (iZ : (B.liftOpen ⟨Z, hZ⟩ : Scheme.{u}) ⟶ Y) (iX : X ⟶ Y)
    (hZred : reduceOpen B hZ ≫ iZ = Z.ι ≫ iX) :
    letI := sectionAlg X₀.hom (φ ⁻¹ᵁ W)
    letI := sectionAlg X₀.hom (φ ⁻¹ᵁ Z)
    letI := sectionAlg (f ≫ σ[π]) W
    let D : Type u := Γ(X₀.left, φ ⁻¹ᵁ W)
    let M := D ⊗[k] RingHom.ker π
    letI : Module D M := inferInstanceAs
      (Module Γ(X₀.left, φ ⁻¹ᵁ W) (Γ(X₀.left, φ ⁻¹ᵁ W) ⊗[k] RingHom.ker π))
    letI opModule : Module Dᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite D).symm.toRingHom
    letI : SMul Dᵐᵒᵖ M := opModule.toDistribMulAction.toMulAction.toSMul
    letI : IsCentralScalar D M := ⟨fun _ _ => rfl⟩
    let q := A.reduce hW
    let C := CommRingCat.pullbackCone q q
    let red := reduceOpen A hW
    let ι₀ := hAW.isoSpec.hom ≫ Spec.map C.fst
    let ι₁ := hAW.isoSpec.hom ≫ Spec.map C.snd
    letI : Algebra Γ(X₀.left, φ ⁻¹ᵁ Z) D := (pullSections g₀.left g₀.w h₀).toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.left, φ ⁻¹ᵁ Z) D := IsScalarTower.of_algHom (pullSections g₀.left g₀.w h₀)
    ∀ (χ : C.pt →+* TrivSqZeroExt D M)
      (hfst : ∀ x, (χ x).fst = (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom (q.hom (C.fst.hom x)))
      (hsnd : ∀ x v, C.fst.hom x - C.snd.hom x = I.coeff v →
        (χ x).snd = fibreCoefficient ρ' (RingHom.ker π) X₀.hom (f ≫ σ[π]) φ hsmall hφ hWa v)
      (hD : IsPushout red red ι₀ ι₁) (F : Spec C.pt ⟶ Y),
      ι₀ ≫ F = β₀ ≫ iZ → ι₁ ≫ F = β₁ ≫ iZ →
      ∃ d₀ : Derivation k Γ(X₀.left, φ ⁻¹ᵁ Z) M,
        (∀ x, d₀ ((φ.appLE Z (φ ⁻¹ᵁ Z) le_rfl).hom x) =
          fibreCoefficient ρ' (RingHom.ker π) X₀.hom (f ≫ σ[π]) φ hsmall hφ hWa (d.val x)) ∧
        Spec.map (CommRingCat.ofHom χ) ≫ F =
          (affineChartDerivationLift (A := D) (M := M) (affineOpenOver X₀ hZ₀) d₀).val.left ≫ φ ≫ iX := by
  letI := sectionAlg X₀.hom (φ ⁻¹ᵁ W)
  letI := sectionAlg X₀.hom (φ ⁻¹ᵁ Z)
  letI := sectionAlg (f ≫ σ[π]) W
  intro D M
  letI : Module D M := inferInstanceAs
    (Module Γ(X₀.left, φ ⁻¹ᵁ W) (Γ(X₀.left, φ ⁻¹ᵁ W) ⊗[k] RingHom.ker π))
  letI opModule : Module Dᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite D).symm.toRingHom
  letI : SMul Dᵐᵒᵖ M := opModule.toDistribMulAction.toMulAction.toSMul
  letI : IsCentralScalar D M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Dᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  intro q C red ι₀ ι₁
  let gPull := pullSections g₀.left g₀.w h₀
  letI : Algebra Γ(X₀.left, φ ⁻¹ᵁ Z) D := gPull.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.left, φ ⁻¹ᵁ Z) D := IsScalarTower.of_algHom gPull
  intro χ hfst hsnd hD F hF₀ hF₁
  obtain ⟨a, ha₀, ha₁, ha⟩ := overlap_chart_ring_lift hAW hBZ red q
    (openApp_reduceOpen A hW) β₀ β₁ hβ iZ hD F hF₀ hF₁
  let c := fibreCoefficient ρ' (RingHom.ker π) X₀.hom (f ≫ σ[π]) φ hsmall hφ hWa
  let s := φ.appLE Z (φ ⁻¹ᵁ Z) le_rfl
  obtain ⟨c', hc', hex⟩ := exists_closedFibre_derivations_on_sections g g₀.left φ φ hg g₀.w hg₀
    hWa hZa h h₀ ρ' (RingHom.ker π) hsmall hφ hφ
  obtain ⟨d₀, hd₀⟩ := hex d
  have hc : ∀ v, c' v = c v :=
    coefficient_unique (RingHom.ker π) X₀.hom (f ≫ σ[π]) (φ.appLE W (φ ⁻¹ᵁ W) le_rfl)
      c'.toAddMonoidHom c hc' (fibreCoefficient_tmul ρ' (RingHom.ker π) X₀.hom (f ≫ σ[π]) φ hsmall hφ hWa)
  have hd (x : Γ(X, Z)) : d₀ (s.hom x) = c (d.val x) := (hd₀ x).trans (hc _)
  let b := CommRingCat.ofHom (derivationToSquareZero (A := D) d₀).toRingHom
  have hab : a ≫ CommRingCat.ofHom χ = B.reduce hZ ≫ s ≫ b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have h₁ := ConcreteCategory.congr_hom ha₀ x
    have h₂ := ConcreteCategory.congr_hom ha₁ x
    apply TrivSqZeroExt.ext
    · change (χ (a.hom x)).fst = gPull (s.hom ((B.reduce hZ).hom x))
      rw [hfst]
      change (φ.appLE W (φ ⁻¹ᵁ W) le_rfl).hom (q.hom (C.fst.hom (a.hom x))) = _
      change C.fst.hom (a.hom x) = (openApp β₀).hom x at h₁
      rw [h₁]
      have hr : openApp β₀ ≫ q = B.reduce hZ ≫ g.appLE Z W h := by
        change openApp β₀ ≫ A.reduce hW = _
        rw [← openApp_reduceOpen A hW, openApp_comp, hβred, ← openApp_comp,
          openApp_reduceOpen, openApp_mapBetweenOpens]
      rw [show q.hom ((openApp β₀).hom x) = (g.appLE Z W h).hom ((B.reduce hZ).hom x) from
        ConcreteCategory.congr_hom hr x]
      exact closedFibre_pullSections_appLE g g₀.left φ φ hg g₀.w hg₀ h h₀ _
    · change (χ (a.hom x)).snd = d₀ (s.hom ((B.reduce hZ).hom x))
      refine (hsnd _ _ ?_).trans (hd _).symm
      change C.fst.hom (a.hom x) - C.snd.hom (a.hom x) = _
      exact (congrArg₂ (· - ·) h₁ h₂).trans (hDiff x)
  refine ⟨d₀, hd, ?_⟩
  have hspec : Spec.map s ≫ hZa.fromSpec = hZ₀.fromSpec ≫ φ :=
    hZa.SpecMap_appLE_fromSpec φ hZ₀ le_rfl
  have hredSpec : Spec.map (B.reduce hZ) ≫ hBZ.isoSpec.inv ≫ iZ = hZa.fromSpec ≫ iX := by
    rw [← openApp_reduceOpen B hZ, ← Category.assoc, openApp_isoSpec_inv hZa hBZ,
      Category.assoc, hZred, ← Category.assoc]
    rfl
  rw [← ha, ← Spec.map_comp_assoc]
  refine (congrArg (fun c => Spec.map c ≫ hBZ.isoSpec.inv ≫ iZ) hab).trans ?_
  rw [Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, hredSpec, ← Category.assoc (Spec.map s), hspec]
  change Spec.map b ≫ (hZ₀.fromSpec ≫ φ) ≫ iX = (Spec.map b ≫ hZ₀.fromSpec) ≫ φ ≫ iX
  simp only [Category.assoc]

end OverlapPoint

private theorem pullback_point_mul_fst {S S' : Scheme.{u}} (f : S' ⟶ S)
    (X : Over S) [GrpObj X] {T : Over S'} (p q : T ⟶ (Over.pullback f).obj X) :
    letI : GrpObj ((Over.pullback f).obj X) := Functor.grpObjObj (F := Over.pullback f) (G := X)
    let φ := pullback.fst X.hom f
    let push (a : T ⟶ (Over.pullback f).obj X) : Over.mk (T.hom ≫ f) ⟶ X :=
      Over.homMk (a.left ≫ φ) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ f) a.w)
    (p * q).left ≫ φ = (push p * push q).left := by
  letI : GrpObj ((Over.pullback f).obj X) := Functor.grpObjObj (F := Over.pullback f) (G := X)
  intro φ push
  let F := Over.pullback f
  let T' := Over.mk (T.hom ≫ f)
  let δ : T ⟶ F.obj T' :=
    Over.homMk (pullback.lift (𝟙 T.left) T.hom (Category.id_comp _)) (pullback.lift_snd _ _ _)
  have hProj (a : T' ⟶ X) : (δ ≫ F.map a).left ≫ φ = a.left := by
    change (δ.left ≫ ((Over.pullback f).map a).left) ≫ pullback.fst X.hom f = a.left
    have ha : ((Over.pullback f).map a).left ≫ pullback.fst X.hom f =
        pullback.fst T'.hom f ≫ a.left :=
      pullback.lift_fst (pullback.fst T'.hom f ≫ a.left) (pullback.snd T'.hom f) _
    rw [Category.assoc, ha, ← Category.assoc,
      show δ.left ≫ pullback.fst T'.hom f = 𝟙 _ from pullback.lift_fst _ _ _, Category.id_comp]
  have hLift (a : T ⟶ F.obj X) : δ ≫ F.map (push a) = a := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact hProj (push a)
    · exact (Over.w _).trans a.w.symm
  have h := hProj (push p * push q)
  rw [Functor.map_mul, MonObj.comp_mul, hLift, hLift] at h
  exact h

private theorem normalize_affine_chart_derivation
    {k A B C M : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra C A] [IsScalarTower k C A]
    [Module k M] [Module A M] [Module C M] [IsScalarTower k A M]
    [IsScalarTower k C M] [IsScalarTower C A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k)
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X)
    (d : Derivation k C M) :
    let e := (Algebra.ofId k A).comp ε
    letI : Algebra B A := e.toRingHom.toAlgebra
    letI : IsScalarTower k B A := IsScalarTower.of_algHom e
    letI : Module B M := Module.compHom M e.toRingHom
    letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
    letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
    letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
    letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
      change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
      exact smul_assoc r (MulOpposite.unop a) x⟩
    letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
    let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
    let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
    (r ≫ b)⁻¹ * (affineChartDerivationLift (A := A) (M := M) src d).val =
      (unitDerivationLiftsEquiv (M := M) G j hj
        (translatedAffineChartCoordinates (A := A) (M := M) G j ε hj src d)).val := by
  let εA := (Algebra.ofId k A).comp ε
  letI : Algebra B A := εA.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom εA
  letI : Module B M := Module.compHom M εA.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  dsimp only
  let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
  let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
  let i := affineOverMap (TrivSqZeroExt.fstHom k A M)
  have hir : i ≫ r = 𝟙 _ := Over.OverMorphism.ext (specSquareZero_restriction_section A M)
  let tr := translatePointLift G i r hir b
  let f := affineChartDerivationLift (A := A) (M := M) src d
  have ht : unitDerivationLiftsEquiv G j hj (translatedAffineChartCoordinates (A := A) (M := M) G j ε hj src d) =
      tr f := (unitDerivationLiftsEquiv G j hj).apply_symm_apply (tr f)
  exact (congrArg Subtype.val ht).symm


#print axioms overlap_chart_point
#print axioms multiplication_homology_coordinates

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
