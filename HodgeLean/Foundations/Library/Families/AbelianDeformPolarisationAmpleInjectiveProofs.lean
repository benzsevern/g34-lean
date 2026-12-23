module

public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_comp
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geomFibreH0Finrank_pos_of_closedImmersionBySections
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_id_eq_finrank_sections
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules

/-! Proofs for the tensor-power stabilizer and the Euler characteristic of a very
ample line on an abelian variety over an algebraically closed field. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

theorem isInStabilizer_tensorPow_of_isInStabilizer_aux
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (L : A.Modules) (hInv : Scheme.Modules.IsInvertible L) (n : ℕ)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f)
    (hx : G.IsInStabilizer L t x) :
    G.IsInStabilizer (L.tensorPow n) t x := by
  unfold RelativeGroupLaw.IsInStabilizer at hx ⊢
  refine (Scheme.Modules.LocallyIsoOver.of_iso _
    (Scheme.Modules.pullbackTensorPowIso (G.mulRight t x) L n)).trans
    (Scheme.Modules.LocallyIsoOver.trans ?_ (Scheme.Modules.LocallyIsoOver.of_iso _
      (Scheme.Modules.pullbackTensorPowIso (Limits.pullback.fst f t) L n).symm))
  intro τ
  obtain ⟨U, hτ, ⟨e⟩⟩ := hx τ
  exact ⟨U, hτ, ⟨Scheme.Modules.pullbackTensorPowIso _ _ n ≪≫
    Scheme.Modules.tensorPowMapIso e n ≪≫ (Scheme.Modules.pullbackTensorPowIso _ _ n).symm⟩⟩

theorem eulerChar_ne_zero_of_closedImmersionBySections_aux
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (G : RelativeGroupLaw k f) (hc : G.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hCI : Scheme.Modules.ClosedImmersionBySections M f) (𝒦 : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f M).eulerChar 𝒦 ≠ 0 := by
  have : IsProper f := hA.proper
  have hvan : ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules f M).HSucc 𝒦 i) := fun i =>
    Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed k f G hA M hM hCI 𝒦 i
  have hpos := AbelianSchemePropertyBundle.geomFibreH0Finrank_pos_of_closedImmersionBySections
    f hA M hM hCI k (RingHom.id k)
  rw [Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k f M hM] at hpos
  rw [← OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc f M M
    (Iso.refl _) 𝒦 hvan]
  exact_mod_cast hpos.ne'

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
