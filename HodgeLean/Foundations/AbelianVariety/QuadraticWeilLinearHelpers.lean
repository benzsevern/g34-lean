module

public import HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransportDefs

@[expose] public section

/-! # Linear algebra for quadratic Weil pullbacks

Exterior powers transport the quadratic derivation kernels.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport

theorem qwt_contract_map {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W)
    (ω : ⋀[ℚ]^2 V) (φ : Module.Dual ℚ W) :
    f (Foundations.Symplectic.contract ω (φ.comp f)) =
      Foundations.Symplectic.contract (exteriorPower.map 2 f ω) φ := by
  let L : ⋀[ℚ]^2 V →ₗ[ℚ] W :=
    f.comp ((LinearMap.applyₗ (φ.comp f)).comp Foundations.Symplectic.contract)
  let R : ⋀[ℚ]^2 V →ₗ[ℚ] W :=
    ((LinearMap.applyₗ φ).comp Foundations.Symplectic.contract).comp
      (exteriorPower.map 2 f)
  have hLR : L = R := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp [L, R, Foundations.Symplectic.contract_ιMulti]
  exact LinearMap.congr_fun hLR ω

theorem qwt_surjective_of_map_nondegenerate
    {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ V] [Module.Finite ℚ W]
    (f : V →ₗ[ℚ] W) (ωV : ⋀[ℚ]^2 V) (ωW : ⋀[ℚ]^2 W)
    (hW : Foundations.Symplectic.IsNondegenerate ωW) (c : ℚ) (hc : c ≠ 0)
    (hmap : exteriorPower.map 2 f ωV = c • ωW)
    (hdim : Module.finrank ℚ V = Module.finrank ℚ W) : Function.Surjective f := by
  letI : Module.Free ℚ V := Module.Free.of_divisionRing ℚ V
  let fd : Module.Dual ℚ W →ₗ[ℚ] Module.Dual ℚ V := LinearMap.lcomp ℚ ℚ f
  have hfd : Function.Injective fd := by
    intro φ ψ hφψ
    apply LinearMap.ext
    intro y
    have hz : Foundations.Symplectic.contract ωW (φ - ψ) = 0 := by
      have hcomp : (φ - ψ).comp f = 0 := by
        change fd (φ - ψ) = 0
        rw [map_sub, hφψ, sub_self]
      have hn := qwt_contract_map f ωV (φ - ψ)
      rw [hmap, hcomp, map_zero, map_zero] at hn
      have hcz : c • Foundations.Symplectic.contract ωW (φ - ψ) = 0 := by
        simpa only [map_smul, LinearMap.smul_apply] using hn.symm
      exact (smul_eq_zero.mp hcz).resolve_left hc
    exact LinearMap.congr_fun
      (sub_eq_zero.mp (hW.1 (hz.trans (map_zero _).symm))) y
  have hdimd : Module.finrank ℚ (Module.Dual ℚ W) =
      Module.finrank ℚ (Module.Dual ℚ V) := by
    simpa only [Subspace.dual_finrank_eq] using hdim.symm
  have hfdsurj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimd).mp hfd
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
  intro x y hxy
  rw [← sub_eq_zero]
  apply LinearMap.eval_separatingLeft (R := ℚ) (M := V) (x - y)
  intro ψ
  obtain ⟨φ, rfl⟩ := hfdsurj ψ
  change φ (f (x - y)) = 0
  rw [map_sub, hxy, sub_self, map_zero]

theorem qwt_derivationExt_map {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W)
    (Jv : Module.End ℚ V) (Jw : Module.End ℚ W)
    (hJ : ∀ x, f (Jv x) = Jw (f x)) (n : ℕ) :
    (HodgeBlocks.derivationExt Jw n).comp (exteriorPower.map n f) =
      (exteriorPower.map n f).comp (HodgeBlocks.derivationExt Jv n) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
    exteriorPower.map_apply_ιMulti, HodgeBlocks.derivationExt_ιMulti, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  by_cases hij : j = i
  · subst j
    simp [hJ]
  · simp [hij]


theorem qwt_polarization_wedge {d : ℚ} {P Q : Variety d} (f : Isogeny P Q) :
    exteriorPower.map 2 (homPullback f.hom 1)
      (polarizationVec (torusCohomology_cupProductOf Q.X) Q.pol) =
      f.scale • polarizationVec (torusCohomology_cupProductOf P.X) P.pol := by
  apply ((torusCohomology_cupProductOf P.X).cupWedgeEquiv 2).injective
  simp only [TorusCohomology.cupWedgeEquiv_apply]
  have hn := LinearMap.congr_fun (spec_homPullback_cupWedgeMap f.hom 2)
    (polarizationVec (torusCohomology_cupProductOf Q.X) Q.pol)
  simp only [LinearMap.comp_apply] at hn
  rw [← hn, cupWedgeMap_polarizationVec, f.polarization, map_smul,
    cupWedgeMap_polarizationVec]

theorem qwt_h1_bijective {d : ℚ} {n : ℕ} {P Q : Variety d}
    (hP : Polarized n P) (hQ : Polarized n Q) (f : Isogeny P Q) :
    Function.Bijective (homPullback f.hom 1) := by
  letI := (torusCohomology_cupProductOf P.X).finite
  letI := (torusCohomology_cupProductOf Q.X).finite
  have hdim : Module.finrank ℚ (HQ Q.X 1) = Module.finrank ℚ (HQ P.X 1) := by
    rw [(torusCohomology_cupProductOf P.X).finrank_eq,
      (torusCohomology_cupProductOf Q.X).finrank_eq, hP.dim_eq, hQ.dim_eq]
  have hs := qwt_surjective_of_map_nondegenerate (homPullback f.hom 1) _ _
    hP.nondegenerate f.scale (ne_of_gt f.scale_pos) (qwt_polarization_wedge f) hdim
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩


theorem qwt_kernel_transport {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ V] [Module.Finite ℚ W]
    {MV : HodgeBlocks.QHodgeStructure 1 V} {MW : HodgeBlocks.QHodgeStructure 1 W}
    {d : ℚ} (A : HodgeBlocks.WeilAction MV d) (B : HodgeBlocks.WeilAction MW d)
    (f : V →ₗ[ℚ] W) (hf : Function.Bijective f)
    (hJ : ∀ x, f (A.J x) = B.J (f x)) (n : ℕ) :
    (LinearMap.ker (HodgeBlocks.WeilAction.derivationKernelOperatorQ A n)).map
      (exteriorPower.map (n + n) f) =
      LinearMap.ker (HodgeBlocks.WeilAction.derivationKernelOperatorQ B n) := by
  have hder := qwt_derivationExt_map f A.J B.J hJ (n + n)
  have hquad : (HodgeBlocks.WeilAction.derivationKernelOperatorQ B n).comp
      (exteriorPower.map (n + n) f) =
      (exteriorPower.map (n + n) f).comp
        (HodgeBlocks.WeilAction.derivationKernelOperatorQ A n) := by
    unfold HodgeBlocks.WeilAction.derivationKernelOperatorQ
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_assoc, hder,
      ← LinearMap.comp_assoc, hder]
    ext z
    simp
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    change A.derivationKernelOperatorQ n v = 0 at hv
    change B.derivationKernelOperatorQ n _ = 0
    have hz := LinearMap.congr_fun hquad v
    simpa only [LinearMap.comp_apply, hv, map_zero] using hz
  · intro hw
    obtain ⟨v, rfl⟩ := exteriorPower.map_surjective hf.2 w
    refine ⟨v, ?_, rfl⟩
    change B.derivationKernelOperatorQ n _ = 0 at hw
    change A.derivationKernelOperatorQ n v = 0
    apply exteriorPower.map_injective_field hf.1
    have hz := LinearMap.congr_fun hquad v
    simpa only [LinearMap.comp_apply, hw, map_zero] using hz.symm

theorem qwt_pullback_cast {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (f : X ⟶ Y)
    {a b : ℕ} (h : a = b) (x : HQ Y a) :
    homPullback f b (HQ.castEquiv Y h x) =
      HQ.castEquiv X h (homPullback f a x) := by
  subst b
  rfl


theorem qwt_pullback_cast_cup {X Y : Over (Spec ↧ℂ)}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) {a b : ℕ} (h : a = b) :
    (homPullback f b).comp ((HQ.castEquiv Y h).toLinearMap.comp
      ((cupProductOf Y).cupWedgeMap a)) =
    ((HQ.castEquiv X h).toLinearMap.comp ((cupProductOf X).cupWedgeMap a)).comp
      (exteriorPower.map a (homPullback f 1)) := by
  subst b
  exact spec_homPullback_cupWedgeMap f a


theorem qwt_reindex_kernel_image (X : Over (Spec ↧ℂ))
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {d : ℚ} (A : letI := (torusCohomology_cupProductOf X).finite
      HodgeBlocks.WeilAction
      (abelianVarietyCohomologyOf (finiteBetti_abelian X) (spec_bettiDeRhamIso_abelian X)
        (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1 d)
    {k n : ℕ} (hk : k = n) (he : 2 * k = 2 * n) :
    letI := (torusCohomology_cupProductOf X).finite
    ((LinearMap.ker (HodgeBlocks.WeilAction.derivationKernelOperatorQ A k)).map
      ((HQ.castEquiv X (two_mul k).symm).toLinearMap.comp
        ((cupProductOf X).cupWedgeMap (k + k)))).map
      (HQ.castEquiv X he).toLinearMap =
    (LinearMap.ker (HodgeBlocks.WeilAction.derivationKernelOperatorQ A n)).map
      ((HQ.castEquiv X (two_mul n).symm).toLinearMap.comp
        ((cupProductOf X).cupWedgeMap (n + n))) := by
  subst n
  change Submodule.map LinearMap.id _ = _
  rw [Submodule.map_id]

theorem qwt_weilSpace_kernel {d : ℚ} (hd : 0 < d) {n : ℕ} {P : Variety d}
    (h : Polarized n P) :
    letI := (torusCohomology_cupProductOf P.X).finite
    weilSpace hd h =
    (LinearMap.ker (HodgeBlocks.WeilAction.derivationKernelOperatorQ P.W n)).map
      ((HQ.castEquiv P.X (two_mul n).symm).toLinearMap.comp
        ((cupProductOf P.X).cupWedgeMap (n + n))) := by
  letI := (torusCohomology_cupProductOf P.X).finite
  have he := (two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian P.X)
    (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X)
    (torusCohomology_cupProductOf P.X) hd P.W h.isWeilType).trans h.dim_eq
  have hk := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) he
  unfold weilSpace weilClassOf
  rw [P.W.weilClasses_eq_ker_derivationKernelOperatorQ _ h.isWeilType hd]
  exact qwt_reindex_kernel_image P.X P.W hk he

end HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport
