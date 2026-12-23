module

public import HodgeLean.Foundations.Program.CompensationAssemblyDefs
public import HodgeLean.Foundations.Program.CompensationAssemblyContraction
public import HodgeLean.Foundations.Program.CompensationAssemblyPullback
public import HodgeLean.Foundations.Program.CompensationAssemblySpan
public import HodgeLean.Foundations.HermitianClassC6
public import HodgeLean.Foundations.Program.CompensationAssemblyLinear
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! # Proofs for compensation assembly -/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 10000
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Symplectic
open HodgeLean.Foundations
open HodgeLean.Foundations.HermitianForm HodgeLean.Papers ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem cq_curve_polarization_aux (E : Over (Spec ↧ℂ))
    [GrpObj E] [IsCommMonObj E] [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom]
    (hdim : TopologicalSpace.dim E.left = 1) :
    ∃ (pol : HQ E 2) (hpol : IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf E) pol)),
      PolarizationPositive (finiteBetti_abelian E) (spec_bettiDeRhamIso_abelian E)
        (hodgeDecomposition_of_abelian E) (torusCohomology_cupProductOf E) hpol := by
  let hT := torusCohomology_cupProductOf E
  letI := hT.finite
  have hr : Module.finrank ℚ (HQ E 1) = 2 := by simpa only [hdim, mul_one] using hT.finrank_eq
  let b : Module.Basis (Fin 2) ℚ (HQ E 1) := (Module.finBasis ℚ (HQ E 1)).reindex (finCongr hr)
  let I := weightOneComplexStructure E (finiteBetti_abelian E) (spec_bettiDeRhamIso_abelian E)
  have hI : I ∘ₗ I = -LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact (spec_weightOneComplexStructure E (finiteBetti_abelian E)
      (spec_bettiDeRhamIso_abelian E)).1 x
  obtain ⟨ω, hω⟩ := cq_rank_two_positive b I hI
  let pol := hT.cupWedgeEquiv 2 ω
  have hp : p1_IsPolarization E pol := by
    change p1_IsPositive ((hT.cupWedgeEquiv 2).symm (hT.cupWedgeEquiv 2 ω)) I
    simpa only [LinearEquiv.symm_apply_apply] using hω
  exact ⟨pol, (p1_isPolarization_iff E pol).mp hp⟩

theorem cq_projection_smooth_aux (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    Smooth (snd A Y).left := by
  change Smooth (Limits.pullback.snd A.hom Y.hom)
  infer_instance

theorem cq_smooth_pullback_span_aux {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) :
    (algebraicCycleClassSpan Z q).map (homPullback f (2 * q)) ≤
      algebraicCycleClassSpan X q := cq_smooth_pullback_span_core f q

theorem cq_norm_class_bridge_aux (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : SameNormClass 3 a b) :
    cq_ratClass a ha = cq_ratClass b hb := by
  obtain ⟨x, y, hn, hab⟩ := h
  symm
  apply QuotientGroup.eq.mpr
  apply mem_normSubgroup_iff.mpr
  refine ⟨⟨x, y⟩, ?_⟩
  change x * x + 0 * x * y - (-3) * y * y = b⁻¹ * a
  rw [hab]
  field_simp
  <;> ring

theorem cq_sixfold_negative_class_aux (P : g32t_Sixfold) (h : g32t_PolarizedWeil P) :
    ∃ (t : ℚ) (ht : t < 0), g32t_disc h = cq_ratClass t (ne_of_lt ht) := by
  let hT := torusCohomology_cupProductOf P.X
  letI := hT.finite
  let J : {f : Module.End ℚ (HQ P.X 1) // f * f = (-3 : ℚ) • 1} :=
    ⟨P.W.J, P.W.J_sq⟩
  let W := WeilHermitian.WithJ (HQ P.X 1) J
  let H := WeilHermitian.weilHermitian (polarizationForm hT h.nondegenerate) J
    (polarizationForm_skew hT h.nondegenerate h.rosati)
  have hh : H.IsSymm :=
    WeilHermitian.isSymm_weilHermitian (isAlt_polarizationForm hT h.nondegenerate)
  have hn : H.Nondegenerate :=
    WeilHermitian.nondegenerate_weilHermitian (nondegenerate_polarizationForm hT h.nondegenerate)
  have hsig : hermSignature H = (3, 3) :=
    (spec_isWeilType_iff_hermSignature_eq P.X (finiteBetti_abelian P.X)
      (spec_bettiDeRhamIso_abelian P.X) (by norm_num : (0 : ℚ) < 3)
      h.dim_eq P.W h.nondegenerate h.rosati h.positive).mp h.isWeilType
  obtain ⟨d, hd, e, he⟩ := HermitianClass.hermClass_diagonalize W H hh hn
  have hs := HermitianClass.hermSignature_eq_of_equiv W _ H (diagForm d) e he
  rw [hs, hermSignature_diagForm (by norm_num)] at hsig
  have hc : {i | d i < 0}.ncard = 3 := congrArg Prod.snd hsig
  have ht : ∏ i, d i < 0 := cq_product_negative_of_three d hd hc
  refine ⟨∏ i, d i, ht, ?_⟩
  change detClass H hh hn = _
  rw [HermitianClass.detClass_eq_of_equiv W _ H (diagForm d) hh hn
    (diagForm_isSymm d) (diagForm_nondegenerate hd) e he, detClass_diagForm hd]
  rfl

theorem cq_complex_surface_witness_aux (D : ℚ) (hD : 0 < D) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      -(w 0 * w 0 + (D : ℂ) * w 1 * w 1) = 0 ∧
      -(w 0 * conj (w 0) + (D : ℂ) * w 1 * conj (w 1)) ≠ 0 := by
  let r : ℝ := Real.sqrt (D : ℝ)
  have hr : r ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
  have hrC : (r : ℂ) ^ 2 = (D : ℂ) := by exact_mod_cast hr
  refine ⟨![(r : ℂ) * Complex.I, 1], ?_, ?_, ?_⟩
  · intro hz
    have he := congrFun hz 1
    norm_num at he
  · change -((r : ℂ) * Complex.I * ((r : ℂ) * Complex.I) + (D : ℂ) * 1 * 1) = 0
    calc
      _ = -(-((r : ℂ) ^ 2) + (D : ℂ)) := by ring_nf; rw [Complex.I_sq]; ring
      _ = 0 := by rw [hrC]; ring
  · change -((r : ℂ) * Complex.I * conj ((r : ℂ) * Complex.I) +
        (D : ℂ) * 1 * conj 1) ≠ 0
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, map_one]
    have he : -((r : ℂ) * Complex.I * ((r : ℂ) * -Complex.I) + (D : ℂ) * 1 * 1) =
        -2 * (D : ℂ) := by
      calc
        _ = -((r : ℂ) ^ 2 + (D : ℂ)) := by ring_nf; rw [Complex.I_sq]; ring
        _ = _ := by rw [hrC]; ring
    rw [he]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast (ne_of_gt hD))

theorem cq_eigenline_kunneth_aux {V T : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (J : Module.End ℂ V) (K : Module.End ℂ T) (c : ℂ)
    (hJ : Module.finrank ℂ (Module.End.eigenspace J c) = 6)
    (hK : Module.finrank ℂ (Module.End.eigenspace K c) = 2) :
    LinearMap.range (exteriorPower.map 8
      (Module.End.eigenspace (J.prodMap K) c).subtype) =
      HodgeBlocks.wedgeType
        ((Module.End.eigenspace J c).map (LinearMap.inl ℂ V T))
        ((Module.End.eigenspace K c).map (LinearMap.inr ℂ V T)) 6 2 := by
  let P := (Module.End.eigenspace J c).map (LinearMap.inl ℂ V T)
  let Q := (Module.End.eigenspace K c).map (LinearMap.inr ℂ V T)
  have hP : Module.finrank ℂ P = 6 := by
    rw [← (Submodule.equivMapOfInjective (LinearMap.inl ℂ V T)
      (fun x y h => congrArg Prod.fst h) (Module.End.eigenspace J c)).finrank_eq]
    exact hJ
  have hQ : Module.finrank ℂ Q = 2 := by
    rw [← (Submodule.equivMapOfInjective (LinearMap.inr ℂ V T)
      (fun x y h => congrArg Prod.snd h) (Module.End.eigenspace K c)).finrank_eq]
    exact hK
  have hdis : P ⊓ Q = ⊥ := by
    apply le_bot_iff.mp
    rintro x ⟨⟨v, hv, hvx⟩, ⟨t, ht, htx⟩⟩
    change x = 0
    have hfst := congrArg Prod.fst htx
    have hsnd := congrArg Prod.snd hvx
    exact Prod.ext hfst.symm hsnd.symm
  have he : Module.End.eigenspace (J.prodMap K) c = P ⊔ Q := by
    ext x
    constructor
    · intro hx
      have h := Module.End.mem_eigenspace_iff.mp hx
      have hv : x.1 ∈ Module.End.eigenspace J c :=
        Module.End.mem_eigenspace_iff.mpr (congrArg Prod.fst h)
      have ht : x.2 ∈ Module.End.eigenspace K c :=
        Module.End.mem_eigenspace_iff.mpr (congrArg Prod.snd h)
      exact Submodule.mem_sup.mpr ⟨(x.1, 0), ⟨x.1, hv, rfl⟩,
        (0, x.2), ⟨x.2, ht, rfl⟩, by ext <;> simp only [Prod.fst_add,
          Prod.snd_add, add_zero, zero_add]⟩
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨v, ⟨v', hv', rfl⟩, t, ⟨t', ht', rfl⟩, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      have hv := Module.End.mem_eigenspace_iff.mp hv'
      have ht := Module.End.mem_eigenspace_iff.mp ht'
      exact Prod.ext (by simpa using hv) (by simpa using ht)
  apply le_antisymm
  · have hh := cq_topExteriorPower_sup_le_wedgeType P Q hdis
    rw [hP, hQ] at hh
    rw [he]
    exact hh
  · apply Submodule.span_le.mpr
    rintro x ⟨p, hp, q, hq, rfl⟩
    let u : Fin 8 → Module.End.eigenspace (J.prodMap K) c :=
      Fin.append (fun i : Fin 6 => (⟨p i, he.symm ▸ Submodule.mem_sup_left (hp i)⟩ :
        Module.End.eigenspace (J.prodMap K) c))
        (fun i : Fin 2 => (⟨q i, he.symm ▸ Submodule.mem_sup_right (hq i)⟩ :
        Module.End.eigenspace (J.prodMap K) c))
    refine ⟨exteriorPower.ιMulti ℂ 8 u, ?_⟩
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext i
    refine Fin.addCases (motive := fun j : Fin (6 + 2) =>
      ((Module.End.eigenspace (J.prodMap K) c).subtype ∘ u) j = Fin.append p q j)
      (fun j => ?_) (fun j => ?_) i <;>
      simp only [Function.comp_apply, u, Fin.append_left, Fin.append_right,
        Submodule.subtype_apply]

theorem cq_surfaceEnd_isIso (E : Over (Spec ↧ℂ)) [GrpObj E] [IsCommMonObj E]
    (ρ : E ⟶ E) [IsMonHom ρ] (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1) :
    IsIso (cq_surfaceEnd E ρ) := by
  have hc : (ρ * (ρ ≫ ρ))⁻¹ = 𝟙 E :=
    inv_eq_of_mul_eq_one_left (by simpa only [mul_assoc] using hρ)
  let e : E ≅ E :=
    { hom := 𝟙 E * ρ
      inv := ρ⁻¹
      hom_inv_id := by
        rw [GrpObj.comp_inv, MonObj.mul_comp, Category.id_comp]
        exact hc
      inv_hom_id := by
        rw [MonObj.comp_mul, Category.comp_id, GrpObj.inv_comp]
        simpa only [mul_inv] using hc }
  have he : cq_surfaceEnd E ρ = e.hom ⊗ₘ 𝟙 E := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [cq_surfaceEnd, lift_fst, tensorHom_fst, e, MonObj.comp_mul,
        Category.comp_id]
    · simp only [cq_surfaceEnd, lift_snd, tensorHom_snd, Category.comp_id]
  have hi : IsIso (cq_surfaceEnd E ρ) := by
    rw [he]
    change IsIso (tensorIso e (Iso.refl E)).hom
    infer_instance
  exact hi

theorem cq_surface_end_action_aux (E : Over (Spec ↧ℂ))
    [GrpObj E] [IsCommMonObj E] [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom]
    (ρ : E ⟶ E) [IsMonHom ρ]
    (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1)
    (hdim : TopologicalSpace.dim E.left = 1) :
    IsIso (cq_surfaceEnd E ρ) ∧
      (∀ q : ℕ, (algebraicCycleClassSpan (E ⊗ E) q).map
        (homPullback (cq_surfaceEnd E ρ) (2 * q)) ≤
          algebraicCycleClassSpan (E ⊗ E) q) ∧
      homPullback (cq_surfaceEnd E ρ) 1 ∘ₗ homPullback (fst E E) 1 =
        homPullback (fst E E) 1 ∘ₗ (LinearMap.id + homPullback ρ 1) := by
  have hi := cq_surfaceEnd_isIso E ρ hρ
  letI := hi
  have hs : Smooth (cq_surfaceEnd E ρ).left := by infer_instance
  letI := hs
  refine ⟨hi, fun q => cq_smooth_pullback_span_aux (cq_surfaceEnd E ρ) q, ?_⟩
  rw [← spec_homPullback_comp, cq_surfaceEnd, lift_fst,
    spec_homPullback_mul, spec_homPullback_comp]
  rw [LinearMap.comp_add, LinearMap.comp_id]

end HodgeLean.Foundations.Program
