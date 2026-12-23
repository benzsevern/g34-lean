module

public import HodgeLean.Papers.IsogWeilTransportDefs
public import HodgeLean.Papers.QuasiInverseDerive
public import HodgeLean.Papers.G32Transport
public import HodgeLean.Foundations.AbelianVariety.QuadraticWeilLinearHelpers

@[expose] public section

noncomputable section

set_option maxRecDepth 2000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations

namespace HodgeLean.Papers

private theorem injective_of_comp_smul_id {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) {c : K} (hc : c ≠ 0)
    (h : g ∘ₗ f = c • LinearMap.id) : Function.Injective f := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz := LinearMap.congr_fun h x
  rw [LinearMap.mem_ker] at hx
  simp only [LinearMap.comp_apply, hx, map_zero, LinearMap.smul_apply, LinearMap.id_apply] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left hc

private theorem pullback_comp_of_witness {P Q : g32t_Sixfold} {f : P.X ⟶ Q.X}
    (w : qinv_Witness P Q f) :
    homPullback w.g 1 ∘ₗ homPullback f 1 = (w.N : ℚ) • LinearMap.id := by
  rw [← spec_homPullback_comp, w.gf, spec_homPullback_zpow_degree,
    spec_homPullback_id, Int.cast_natCast, pow_one]

private theorem comp_smul_baseChange {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {f : V →ₗ[ℚ] W} {g : W →ₗ[ℚ] V} {c : ℚ}
    (h : g ∘ₗ f = c • LinearMap.id) :
    g.baseChange ℂ ∘ₗ f.baseChange ℂ = (c : ℂ) • LinearMap.id := by
  have hh := congrArg (fun T : V →ₗ[ℚ] V => T.baseChange ℂ) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_id] at hh
  exact hh.trans (algebraMap_smul ℂ c _).symm

private theorem pullback_eigenspace {P Q : g32t_Sixfold} (f : P.X ⟶ Q.X)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x)) :
    letI := (torusCohomology_cupProductOf P.X).finite
    letI := (torusCohomology_cupProductOf Q.X).finite
    ∀ x ∈ Q.W.Vs, (homPullback f 1).baseChange ℂ x ∈ P.W.Vs := by
  letI := (torusCohomology_cupProductOf P.X).finite
  letI := (torusCohomology_cupProductOf Q.X).finite
  have h : homPullback f 1 ∘ₗ Q.W.J = P.W.J ∘ₗ homPullback f 1 := LinearMap.ext hJ
  have hc := congrArg (fun T : HQ Q.X 1 →ₗ[ℚ] HQ P.X 1 => T.baseChange ℂ) h
  simp only [LinearMap.baseChange_comp] at hc
  intro x hx
  rw [HodgeBlocks.WeilAction.Vs, Module.End.mem_eigenspace_iff] at hx ⊢
  change P.W.Jc ((homPullback f 1).baseChange ℂ x) = _
  rw [← LinearMap.comp_apply, ← hc, LinearMap.comp_apply, hx, map_smul]

private theorem finrank_le_of_mapsTo {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {S : Submodule ℂ V} {T : Submodule ℂ W} [Module.Finite ℂ T]
    (f : V →ₗ[ℂ] W) (hi : Function.Injective f) (h : ∀ x ∈ S, f x ∈ T) :
    Module.finrank ℂ S ≤ Module.finrank ℂ T :=
  LinearMap.finrank_le_finrank_of_injective
    (f := (f.comp S.subtype).codRestrict T (fun x => h x x.property))
    (fun x y hxy => Subtype.ext (hi (congrArg Subtype.val hxy)))

private theorem plane_eq_kernel_image (P : g32t_Sixfold)
    (hP : letI := (torusCohomology_cupProductOf P.X).finite; P.W.IsWeilType) :
    letI := (torusCohomology_cupProductOf P.X).finite
    let k := IsogWeilTransportDefs.weilCodim P
    IsogWeilTransportDefs.weilPlane P hP =
      (LinearMap.ker (HodgeBlocks.WeilAction.derivationKernelOperatorQ P.W k)).map
        ((HQ.castEquiv P.X (two_mul k).symm).toLinearMap.comp
          ((cupProductOf P.X).cupWedgeMap (k + k))) := by
  letI := (torusCohomology_cupProductOf P.X).finite
  unfold IsogWeilTransportDefs.weilPlane weilClassOf
  rw [P.W.weilClasses_eq_ker_derivationKernelOperatorQ _ hP (by norm_num : (0 : ℚ) < 3)]
  rfl

set_option maxHeartbeats 400000 in
theorem wtr_weilPlane_pullback_aux {P Q : g32t_Sixfold} (f : P.X ⟶ Q.X)
    [IsMonHom f] (hf : ccm2_IsogenyOnPoints f)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x))
    (hP : letI := (torusCohomology_cupProductOf P.X).finite; P.W.IsWeilType) :
    ∃ (hQ : letI := (torusCohomology_cupProductOf Q.X).finite; Q.W.IsWeilType)
      (h : IsogWeilTransportDefs.weilCodim Q = IsogWeilTransportDefs.weilCodim P),
      ((IsogWeilTransportDefs.weilPlane Q hQ).map
        (HQ.castEquiv Q.X (congrArg (fun k : ℕ => 2 * k) h)).toLinearMap).map
          (homPullback f (2 * IsogWeilTransportDefs.weilCodim P)) =
        IsogWeilTransportDefs.weilPlane P hP := by
  letI := (torusCohomology_cupProductOf P.X).finite
  letI := (torusCohomology_cupProductOf Q.X).finite
  obtain ⟨w⟩ := qderiv_witness (n := 0) P Q f inferInstance hf
  letI : IsMonHom w.g := w.g_mon
  obtain ⟨v⟩ := qderiv_witness (n := 0) Q P w.g w.g_mon w.g_isogeny
  let F := homPullback f 1
  let G := homPullback w.g 1
  have hc : (w.N : ℚ) ≠ 0 := by exact_mod_cast w.N_pos.ne'
  have hd : (v.N : ℚ) ≠ 0 := by exact_mod_cast v.N_pos.ne'
  have hcomp : G ∘ₗ F = (w.N : ℚ) • LinearMap.id := pullback_comp_of_witness w
  have hcomp' : homPullback v.g 1 ∘ₗ G = (v.N : ℚ) • LinearMap.id :=
    pullback_comp_of_witness v
  have hF : Function.Injective F := injective_of_comp_smul_id F G hc hcomp
  have hG : Function.Injective G := injective_of_comp_smul_id G _ hd hcomp'
  have hgfx (x : HQ Q.X 1) : G (F x) = (w.N : ℚ) • x :=
    LinearMap.congr_fun hcomp x
  have hFs : Function.Surjective F := by
    intro y
    refine ⟨(w.N : ℚ)⁻¹ • G y, hG ?_⟩
    rw [hgfx, smul_inv_smul₀ hc]
  have hGJ (x : HQ P.X 1) : G (P.W.J x) = Q.W.J (G x) := by
    obtain ⟨y, rfl⟩ := hFs x
    change G (P.W.J (F y)) = _
    rw [← hJ y, hgfx, hgfx, map_smul]
  have hFc : Function.Injective (F.baseChange ℂ) :=
    injective_of_comp_smul_id (F.baseChange ℂ) (G.baseChange ℂ)
      (by exact_mod_cast w.N_pos.ne') (comp_smul_baseChange hcomp)
  have hGc : Function.Injective (G.baseChange ℂ) :=
    injective_of_comp_smul_id (G.baseChange ℂ) _
      (by exact_mod_cast v.N_pos.ne') (comp_smul_baseChange hcomp')
  have hfVs := pullback_eigenspace f hJ
  have hgVs := pullback_eigenspace w.g hGJ
  have hVs : Module.finrank ℂ ↥Q.W.Vs = Module.finrank ℂ ↥P.W.Vs :=
    le_antisymm (finrank_le_of_mapsTo _ hFc hfVs) (finrank_le_of_mapsTo _ hGc hgVs)
  have hk : IsogWeilTransportDefs.weilCodim Q = IsogWeilTransportDefs.weilCodim P := by
    change Module.finrank ℂ ↥(Q.W.Vs ⊓ cohomologyHodgePiece Q.X 1 (1, 0)) =
      Module.finrank ℂ ↥(P.W.Vs ⊓ cohomologyHodgePiece P.X 1 (1, 0))
    apply le_antisymm
    · apply finrank_le_of_mapsTo _ hFc
      intro x hx
      exact ⟨hfVs x hx.1, spec_homPullback_hodgePiece_one f (1, 0)
        (Submodule.mem_map_of_mem hx.2)⟩
    · apply finrank_le_of_mapsTo _ hGc
      intro x hx
      exact ⟨hgVs x hx.1, spec_homPullback_hodgePiece_one w.g (1, 0)
        (Submodule.mem_map_of_mem hx.2)⟩
  have hQ : Q.W.IsWeilType := by
    change 2 * IsogWeilTransportDefs.weilCodim Q = Module.finrank ℂ ↥Q.W.Vs
    rw [hk, hVs]
    exact hP
  refine ⟨hQ, hk, ?_⟩
  let k := IsogWeilTransportDefs.weilCodim P
  rw [plane_eq_kernel_image Q hQ, plane_eq_kernel_image P hP,
    HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport.qwt_reindex_kernel_image
      Q.X Q.W hk (congrArg (fun k : ℕ => 2 * k) hk)]
  rw [← Submodule.map_comp,
    HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport.qwt_pullback_cast_cup
      f (two_mul k).symm,
    Submodule.map_comp,
    HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport.qwt_kernel_transport
      Q.W P.W F ⟨hF, hFs⟩ hJ k]

private theorem weilAlg_pullback {n : ℕ} (P Q : wtr_Variety n) (h : wtr_KIsog P Q)
    (hAlg : wtr_WeilAlg Q) : wtr_WeilAlg P := by
  obtain ⟨f, hMon, hIsog, hJ, _, _, _⟩ := h
  letI : IsMonHom f := hMon
  intro hP
  obtain ⟨hQ, h, hPlane⟩ := wtr_weilPlane_pullback_aux (P := P) (Q := Q) f hIsog hJ hP
  have hAlgQ := hAlg hQ
  change IsogWeilTransportDefs.weilPlane Q hQ ≤
    algebraicCycleClassSpan Q.X (IsogWeilTransportDefs.weilCodim Q) at hAlgQ
  change IsogWeilTransportDefs.weilPlane P hP ≤
    algebraicCycleClassSpan P.X (IsogWeilTransportDefs.weilCodim P)
  rw [← hPlane]
  refine le_trans (Submodule.map_mono ?_) (g32tr_isogeny_pullback_span (P := P) (Q := Q) f hIsog _)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact g32tr_span_cast Q.X h y (hAlgQ hy)

theorem wtr_weilAlg_iff_of_KIsog_aux {n : ℕ} (P Q : wtr_Variety n) (h : wtr_KIsog P Q) :
    wtr_WeilAlg P ↔ wtr_WeilAlg Q := by
  refine ⟨weilAlg_pullback (n := n) Q P ?_, weilAlg_pullback (n := n) P Q h⟩
  obtain ⟨f, hf, hi, hJ, c, hc, hp⟩ := h
  obtain ⟨w⟩ := qderiv_witness (n := n) P Q f hf hi
  exact qinv_wtr_KIsog_reverse_of_witness (n := n) P Q f hf hi hJ c hc hp w

theorem g32t_weilAlg_iff_of_KIsog_aux (P Q : g32t_Sixfold) (h : g32t_KIsog P Q) :
    g32t_WeilAlg P ↔ g32t_WeilAlg Q :=
  wtr_weilAlg_iff_of_KIsog_aux (n := 3) P Q h

set_option linter.unusedVariables false in
theorem wtr_weilPlane_pullback_paper_aux {n : ℕ} (hn : 0 < n) {P Q : wtr_Variety n} (f : P.X ⟶ Q.X)
    [IsMonHom f] (hf : ccm2_IsogenyOnPoints f)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x))
    (hP : wtr_PolarizedWeil n P) (hQ : wtr_PolarizedWeil n Q) :
    ∃ (h : IsogWeilTransportDefs.weilCodim Q = IsogWeilTransportDefs.weilCodim P),
      ((IsogWeilTransportDefs.weilPlane Q hQ.isWeilType).map
        (HQ.castEquiv Q.X (congrArg (fun k : ℕ => 2 * k) h)).toLinearMap).map
          (homPullback f (2 * IsogWeilTransportDefs.weilCodim P)) =
        IsogWeilTransportDefs.weilPlane P hP.isWeilType := by
  obtain ⟨_, hk, hPlane⟩ :=
    wtr_weilPlane_pullback_aux (P := P) (Q := Q) f hf hJ hP.isWeilType
  exact ⟨hk, hPlane⟩

set_option linter.unusedVariables false in
theorem wtr_weilAlg_iff_of_KIsog_paper_aux {n : ℕ} (hn : 0 < n)
    (P Q : wtr_Variety n)
    (hP : wtr_PolarizedWeil n P) (hQ : wtr_PolarizedWeil n Q)
    (h : wtr_KIsog P Q) :
    wtr_WeilAlg P ↔ wtr_WeilAlg Q :=
  wtr_weilAlg_iff_of_KIsog_aux (n := n) P Q h

#print axioms wtr_weilPlane_pullback_paper_aux
#print axioms wtr_weilAlg_iff_of_KIsog_paper_aux

end HodgeLean.Papers
