module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerDefs
public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs

import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerValues
import HodgeLean.Foundations.Library.Hilbert.GeometricFibrePointIndependence
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFiniteCoefficients
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModuleSheafCohomologyIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal

/-! # Fibre Euler values at a field point

Transport of the closed-immersion Euler polynomial statement to the fibre of an
embedded family at a field point: the fibre is a closed subscheme of standard
projective space over the field, Euler values and section dimensions are
invariant under isomorphisms of modules, and section dimensions over the
spectrum of a field agree with dimensions over the field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules MvPolynomial
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
  (HasOrderedCechEulerValue ClosedImmersionEulerPolynomial)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField

universe u

/-- Euler values on an ordered affine cover are invariant under isomorphisms of modules. Source:
Stacks Project (2026), §20.10 (Čech cohomology, functoriality in the sheaf), citation not checked
against the text. -/
theorem hasOrderedCechEulerValue_of_iso {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [IsSeparated f] {M N : X.Modules} (e : M ≅ N)
    {K : X.OrderedAffineCover} {χ : ℤ} (h : HasOrderedCechEulerValue f M K χ) :
    HasOrderedCechEulerValue f N K χ := by
  obtain ⟨h0, hs, Nt, ht, hχ⟩ := h
  let e0 : (toOModulePresheaf f M).H0 K ≃ₗ[k] (toOModulePresheaf f N).H0 K :=
    { (toOModulePresheafHom f e.hom).toAffHom.H0Map K with
      invFun := (toOModulePresheafHom f e.inv).toAffHom.H0Map K
      left_inv := fun z => Subtype.ext ((cochainEquivOfIso f K e 0).symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext ((cochainEquivOfIso f K e 0).apply_symm_apply z.val) }
  refine ⟨Module.Finite.equiv e0, fun q => Module.Finite.equiv (HSuccEquivOfIso f K e q), Nt,
    fun q hq => ?_, ?_⟩
  · haveI := ht q hq
    exact subsingleton_HSucc_of_iso f K e q
  · refine hχ.trans ?_
    exact congrArg₂ (· + ·) (congrArg (fun m : ℕ => (m : ℤ)) e0.finrank_eq)
      (Finset.sum_congr rfl fun q _ => congrArg (fun m : ℕ => (-1 : ℤ) ^ (q + 1) * (m : ℤ))
        (HSuccEquivOfIso f K e q).finrank_eq)

/-- Global sections over the base are invariant under isomorphisms of modules. Source: Hartshorne,
Algebraic Geometry (1977), Chapter II, §5 (global sections functor), citation not checked against the
text. -/
theorem sectionModuleOverBase_top_of_iso {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {M N : X.Modules} (e : M ≅ N) :
    (Module.Finite R (sectionModuleOverBase f M ⊤) ↔
        Module.Finite R (sectionModuleOverBase f N ⊤)) ∧
      Module.finrank R (sectionModuleOverBase f M ⊤) =
        Module.finrank R (sectionModuleOverBase f N ⊤) := by
  let eTop := (toOModulePresheafHom f e.hom).app (⊤ : X.Opens)
  let eTopInv := (toOModulePresheafHom f e.inv).app (⊤ : X.Opens)
  have hleft : Function.LeftInverse eTopInv eTop := by
    intro x
    change (e.hom.app ⊤ ≫ e.inv.app ⊤) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  have hright : Function.RightInverse eTopInv eTop := by
    intro x
    change (e.inv.app ⊤ ≫ e.hom.app ⊤) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl
  let E : sectionModuleOverBase f M ⊤ ≃ₗ[R] sectionModuleOverBase f N ⊤ :=
    LinearEquiv.ofBijective eTop ⟨hleft.injective, hright.surjective⟩
  exact ⟨⟨fun _ => Module.Finite.equiv E, fun _ => Module.Finite.equiv E.symm⟩, E.finrank_eq⟩

/-- Dimensions of global sections over `Γ(Spec R, ⊤)` agree with dimensions over `R`. Source: Hartshorne, Algebraic
Geometry (1977), Chapter II, Proposition 2.2(c) (`Γ(Spec R, 𝒪) = R`), citation not checked against the text. -/
theorem sectionsOverSpec_finrank_eq {R : Type} [Field R] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) (F : Y.Modules) :
    Module.finrank Γ(Spec (.of R), ⊤) Γ((pushforward f).obj F, ⊤) =
      Module.finrank R (sectionModuleOverBase f F ⊤) := by
  let ρ := Scheme.ΓSpecIso (.of R)
  let j : Γ((pushforward f).obj F, ⊤) ≃+ sectionModuleOverBase f F ⊤ := AddEquiv.refl _
  have hscalar : ∀ (r : Γ(Spec (.of R), ⊤)) (x : Γ((pushforward f).obj F, ⊤)),
      j (r • x) = ρ.hom r • j x := by
    intro r x
    have hρ : ρ.hom ≫ ρ.inv ≫ f.appLE ⊤ ⊤ le_top = f.app ⊤ := by
      rw [Iso.hom_inv_id_assoc]
      exact Scheme.Hom.appLE_eq_app _
    have happ : (ρ.inv ≫ f.appLE ⊤ ⊤ le_top).hom (ρ.hom r) = (f.app ⊤).hom r :=
      congrArg (fun φ => φ.hom r) hρ
    change _ = (ρ.inv ≫ f.appLE ⊤ ⊤ le_top).hom (ρ.hom r) • (show Γ(F, ⊤) from x)
    rw [happ]
    rfl
  exact congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv ρ.hom.hom j ρ.commRingCatIsoToRingEquiv.bijective hscalar)

/-- At a field point, the closed-immersion Euler polynomial statement transported to the
fibre of an embedded family: one polynomial of degree at most `n` gives the Euler value of
every degree twist on the fibre and its eventual section dimensions.
Source: Stacks Project (2026), Lemmas 33.35.14 and 33.35.16, with base change of Proj, Lemma 27.16.10. -/
theorem fieldPolynomial (hE : ClosedImmersionEulerPolynomial.{0})
    (n : ℕ) {S : Over (Spec ↧ℂ)} (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      (∀ d : ℕ, ∃ χ : ℤ, (χ : ℚ) = P.eval (d : ℚ) ∧ projectiveFibreEulerValue n I K t d χ) ∧
      projectiveFibreSectionsMatch n I K t P := by
  let X := degreeProjectiveSpace n
  let φ : ℂ →+* K := (Spec.preimage s).hom
  letI : Algebra ℂ K := φ.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = s := Spec.map_preimage s
  have H : IsPullback (ProjSpace.map ℂ K n) (ProjSpace.π K n) X.hom s :=
    hs ▸ ProjSpace.coefficientExtension_isPullback ℂ K n
  let e := H.isoPullback
  have he : e.hom ≫ pullback.snd X.hom s = ProjSpace.π K n := H.isoPullback_hom_snd
  have htw (d : ℕ) : Nonempty
      ((Scheme.Modules.pullback (e.hom ≫ pullback.fst X.hom s)).obj (projectiveDegreeTwist n d) ≅
        (ProjSpace.twistingSheaf K n).tensorPow d) := by
    rw [H.isoPullback_hom_fst]
    exact projectiveTwist_coefficientExtension ℂ K n d
  let J := I.comap (productMap X t)
  let p := J.subschemeι ≫ pullback.snd X.hom s
  let j := J.subschemeι ≫ pullback.fst X.hom s
  let j' : J.subscheme ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) K) := J.subschemeι ≫ e.inv
  haveI : IsClosedImmersion j' := inferInstance
  have hfp : j' ≫ ProjSpace.π K n = p := by
    show (J.subschemeι ≫ e.inv) ≫ ProjSpace.π K n = J.subschemeι ≫ pullback.snd X.hom s
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
  have hj : j' ≫ e.hom ≫ pullback.fst X.hom s = j := by
    show (J.subschemeι ≫ e.inv) ≫ e.hom ≫ pullback.fst X.hom s =
      J.subschemeι ≫ pullback.fst X.hom s
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  let F : ℕ → J.subscheme.Modules := fun d =>
    𝟙_ J.subscheme.Modules ⊗
      (Scheme.Modules.pullback j').obj ((ProjSpace.twistingSheaf K n).tensorPow d)
  have hmod (d : ℕ) : Nonempty (F d ≅ (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)) := by
    obtain ⟨τ⟩ := htw d
    exact ⟨λ_ _ ≪≫ (Scheme.Modules.pullback j').mapIso τ.symm ≪≫
      (Scheme.Modules.pullbackComp j' (e.hom ≫ pullback.fst X.hom s)).app _ ≪≫
      (Scheme.Modules.pullbackCongr hj).app _⟩
  haveI : IsProjective p := ProjectiveFibreEulerValues.projectiveFibre_isProjective n I K t
  haveI : IsProper p := IsProjective.isProper
  haveI : IsSeparated p := inferInstance
  haveI := isQuasicoherent_unit_module J.subscheme
  haveI := isFiniteType_unit_module J.subscheme
  obtain ⟨P, hdeg, hχ, N, hN⟩ := hE n j' (𝟙_ J.subscheme.Modules)
  refine ⟨P, hdeg, fun d => ?_, ?_⟩
  · obtain ⟨χ, hχP, hK⟩ := hχ d
    obtain ⟨τ⟩ := hmod d
    refine ⟨χ, hχP, ?_⟩
    dsimp only [projectiveFibreEulerValue]
    intro K'
    have h1 : HasOrderedCechEulerValue p (F d) K' χ :=
      (congrArg (fun g => HasOrderedCechEulerValue g (F d) K' χ) hfp).mp (hK K')
    exact hasOrderedCechEulerValue_of_iso τ h1
  · dsimp only [projectiveFibreSectionsMatch]
    refine ⟨N, fun d hd => ?_⟩
    obtain ⟨hfin, hrank⟩ := hN d hd
    obtain ⟨τ⟩ := hmod d
    have hfin' : Module.Finite K (sectionModuleOverBase p (F d) ⊤) :=
      (congrArg (fun g => Module.Finite K (sectionModuleOverBase g (F d) ⊤)) hfp).mp hfin
    have hrank' : (Module.finrank K (sectionModuleOverBase p (F d) ⊤) : ℚ) = P.eval (d : ℚ) :=
      (congrArg (fun g => (Module.finrank K (sectionModuleOverBase g (F d) ⊤) : ℚ) =
        P.eval (d : ℚ)) hfp).mp hrank
    obtain ⟨hfinIff, hrankEq⟩ := sectionModuleOverBase_top_of_iso p τ
    refine ⟨(GeometricFibrePointIndependence.sectionsOverSpec_finite_iff p _).mpr
      (hfinIff.mp hfin'), ?_⟩
    exact (congrArg (fun m : ℕ => (m : ℚ))
      ((sectionsOverSpec_finrank_eq p _).trans hrankEq.symm)).trans hrank'

#print axioms fieldPolynomial
#print axioms hasOrderedCechEulerValue_of_iso
#print axioms sectionModuleOverBase_top_of_iso
#print axioms sectionsOverSpec_finrank_eq

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
