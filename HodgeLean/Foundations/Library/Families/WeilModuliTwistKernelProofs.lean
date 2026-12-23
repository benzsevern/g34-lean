module

public import HodgeLean.Foundations.Library.Families.WeilModuliTwistKernelDefs
import HodgeLean.Foundations.Library.LinearAlgebra.WedgeComplementFrame
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Proof target for paired graphs of the common twist kernel -/

@[expose] public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel

open HodgeLean.Foundations.Library.Families.AbelianDeformJointLift (wedgeTwist)

private theorem isCompl_of_quadratic_action {W : Type} [AddCommGroup W] [Module ℂ W]
    (U : W →ₗ[ℂ] W) {firstWeight μ : ℂ} (hne : firstWeight ≠ μ)
    (hquad : ∀ w, U (U w) = (firstWeight + μ) • U w - (firstWeight * μ) • w) :
    IsCompl (Module.End.eigenspace U firstWeight) (Module.End.eigenspace U μ) := by
  constructor
  · exact (Module.End.eigenspaces_iSupIndep U).pairwiseDisjoint hne
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    refine Submodule.mem_sup.mpr
      ⟨(firstWeight - μ)⁻¹ • (U w - μ • w), ?_,
        (μ - firstWeight)⁻¹ • (U w - firstWeight • w), ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      simp only [map_smul, map_sub, hquad, smul_sub, smul_smul]
      module
    · rw [Module.End.mem_eigenspace_iff]
      simp only [map_smul, map_sub, hquad, smul_sub, smul_smul]
      module
    · rw [show μ - firstWeight = -(firstWeight - μ) by ring, inv_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      have h : U w - μ • w - (U w - firstWeight • w) = (firstWeight - μ) • w := by module
      rw [h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private noncomputable def tensorCoordinates {ι M : Type} [Finite ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] (b : Module.Basis ι ℂ M) (I : Type) [AddCommGroup I] [Module ℂ I] :
    M ⊗[ℂ] I ≃ₗ[ℂ] (ι → I) :=
  (TensorProduct.congr b.repr (LinearEquiv.refl ℂ I)).trans
    ((TensorProduct.finsuppScalarLeft ℂ I ι).trans (Finsupp.linearEquivFunOnFinite ℂ I ι))

private theorem tensorCoordinates_tmul {ι M I : Type} [Finite ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup I] [Module ℂ I]
    (b : Module.Basis ι ℂ M) (i : ι) (t : I) :
    tensorCoordinates b I (b i ⊗ₜ[ℂ] t) = Pi.single i t := by
  simp [tensorCoordinates, TensorProduct.finsuppScalarLeft_apply_tmul]

private theorem tensorBasis_ext {ι M I V : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup I] [Module ℂ I] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ M) {f g : M ⊗[ℂ] I →ₗ[ℂ] V}
    (h : ∀ i t, f (b i ⊗ₜ[ℂ] t) = g (b i ⊗ₜ[ℂ] t)) : f = g := by
  apply TensorProduct.ext'
  intro x t
  have he := b.ext (f₁ := f.comp ((TensorProduct.mk ℂ M I).flip t))
    (f₂ := g.comp ((TensorProduct.mk ℂ M I).flip t)) (fun i ↦ h i t)
  exact LinearMap.congr_fun he x

private theorem wedgeTwist_tmul {W L I : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup I] [Module ℂ I]
    (κ : L ≃ₗ[ℂ] W) (w : W) (v : L) (t : I) :
    wedgeTwist κ.toLinearMap ((w ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] t) =
      exteriorPower.ιMulti ℂ 2 ![w, κ v] ⊗ₜ[ℂ] t := by
  have happend : Fin.append (fun _ : Fin 1 ↦ w) (fun _ : Fin 1 ↦ κ v) = ![w, κ v] := by
    funext i
    fin_cases i <;> rfl
  simp only [wedgeTwist, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
    exteriorPower.oneEquiv_symm_apply, HodgeLean.Foundations.WedgeComplementFrame.wedge_ιMulti,
    happend]

private theorem alternatingDual_basis_pair {ι W I : Type} [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup I] [Module ℂ I]
    (b : Module.Basis ι ℂ W) (i j p q : ι) (t : I) :
    exteriorPower.alternatingMapToDual ℂ W 2 ![b.coord i, b.coord j]
        (exteriorPower.ιMulti ℂ 2 ![b p, b q]) • t =
      (Pi.single (p, q) t : ι × ι → I) (i, j) - (Pi.single (p, q) t : ι × ι → I) (j, i) := by
  have hprod (a d : ι) :
      ((if p = a then 1 else 0) * (if q = d then 1 else 0) : ℂ) • t =
        (Pi.single (p, q) t : ι × ι → I) (a, d) := by
    rw [Pi.single_comm (p, q) t (a, d)]
    simp only [Pi.single_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul,
      ite_smul, one_smul, zero_smul]
  simp only [exteriorPower.alternatingMapToDual_apply_ιMulti, Matrix.det_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, sub_smul, hprod]

set_option maxHeartbeats 400000 in
theorem weilTwistCommonKernel_equiv_pairedGraphs_aux
    {W L : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [AddCommGroup L] [Module ℂ L] {sig : ℕ}
    (U : W →ₗ[ℂ] W) (D : L →ₗ[ℂ] L) (κ : L ≃ₗ[ℂ] W) (leftRoot rightRoot : ℂ)
    (hroots : leftRoot ≠ rightRoot)
    (hquad : ∀ w, U (U w) = (leftRoot + rightRoot) • U w - (leftRoot * rightRoot) • w)
    (hleft : Module.finrank ℂ (Module.End.eigenspace U leftRoot) = sig)
    (hright : Module.finrank ℂ (Module.End.eigenspace U rightRoot) = sig)
    (hκ : ∀ v, U (κ v) = (leftRoot + rightRoot) • κ v - κ (D v)) :
    WeilTwistGraphComparison sig U D κ := by
  classical
  let ι := Fin sig ⊕ Fin sig
  let firstWeight : ι → ℂ := Sum.elim (fun _ ↦ leftRoot) (fun _ ↦ rightRoot)
  let μ : ι → ℂ := Sum.elim (fun _ ↦ rightRoot) (fun _ ↦ leftRoot)
  let bl := Module.finBasisOfFinrankEq ℂ (Module.End.eigenspace U leftRoot) hleft
  let br := Module.finBasisOfFinrankEq ℂ (Module.End.eigenspace U rightRoot) hright
  let e := Submodule.prodEquivOfIsCompl _ _ (isCompl_of_quadratic_action U hroots hquad)
  let b : Module.Basis ι ℂ W := (bl.prod br).map e
  let c : Module.Basis ι ℂ L := b.map κ.symm
  have hb (i : ι) : U (b i) = firstWeight i • b i := by
    cases i with
    | inl i =>
      have hi : b (.inl i) = (bl i : W) := by
        change e ((bl.prod br) (Sum.inl i : Fin sig ⊕ Fin sig)) = (bl i : W)
        rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
          Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
      rw [hi]
      exact Module.End.mem_eigenspace_iff.mp (bl i).property
    | inr i =>
      have hi : b (.inr i) = (br i : W) := by
        change e ((bl.prod br) (Sum.inr i : Fin sig ⊕ Fin sig)) = (br i : W)
        rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
          Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
      rw [hi]
      exact Module.End.mem_eigenspace_iff.mp (br i).property
  have hk (j : ι) : κ (c j) = b j := κ.apply_symm_apply (b j)
  have hc (j : ι) : D (c j) = μ j • c j := by
    apply κ.injective
    rw [map_smul, hk, eq_sub_of_add_eq (show κ (D (c j)) + U (b j) =
        (leftRoot + rightRoot) • b j by rw [← hk j, hκ]; abel), hb]
    have hs : leftRoot + rightRoot - firstWeight j = μ j := by cases j <;> simp [firstWeight, μ]
    rw [← sub_smul, hs]

  let C (I : Type) [AddCommGroup I] [Module ℂ I] :=
    tensorCoordinates (b.tensorProduct c) I
  have basisCoord (I : Type) [AddCommGroup I] [Module ℂ I] (p : ι × ι) (t : I) :
      C I ((b p.1 ⊗ₜ[ℂ] c p.2) ⊗ₜ[ℂ] t) = Pi.single p t := by
    rcases p with ⟨i, j⟩
    simpa only [Module.Basis.tensorProduct_apply] using
      tensorCoordinates_tmul (b.tensorProduct c) (i, j) t
  have actionCoord (I : Type) [AddCommGroup I] [Module ℂ I]
      (F : W →ₗ[ℂ] W) (G : L →ₗ[ℂ] L) (r s : ι → ℂ)
      (hF : ∀ i, F (b i) = r i • b i) (hG : ∀ j, G (c j) = s j • c j)
      (x : (W ⊗[ℂ] L) ⊗[ℂ] I) (p : ι × ι) :
      C I (TensorProduct.map (TensorProduct.map F G) LinearMap.id x) p =
        (r p.1 * s p.2) • C I x p := by
    let read : (W ⊗[ℂ] L) ⊗[ℂ] I →ₗ[ℂ] I :=
      (LinearMap.proj p).comp (C I).toLinearMap
    have h :
        read.comp (TensorProduct.map (TensorProduct.map F G) LinearMap.id) =
          (r p.1 * s p.2) • read := by
      apply tensorBasis_ext (b.tensorProduct c)
      rintro ⟨i, j⟩ t
      rw [Module.Basis.tensorProduct_apply]
      let v := (b i ⊗ₜ[ℂ] c j) ⊗ₜ[ℂ] t
      change C I (TensorProduct.map (TensorProduct.map F G) LinearMap.id v) p =
        (r p.1 * s p.2) • C I v p
      have hv : TensorProduct.map (TensorProduct.map F G) LinearMap.id v =
          (r i * s j) • v := by
        simp only [v, TensorProduct.map_tmul, LinearMap.id_apply, hF, hG,
          TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul']
      rw [hv, map_smul, Pi.smul_apply, show C I v = Pi.single (i, j) t from
        basisCoord I (i, j) t]
      by_cases hp : p = (i, j)
      · subst p
        rfl
      · simp only [Pi.single_apply, if_neg hp, smul_zero]
    exact LinearMap.congr_fun h x
  have matching (I : Type) [AddCommGroup I] [Module ℂ I]
      (x : (W ⊗[ℂ] L) ⊗[ℂ] I) :
      TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id x =
        TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id x ↔
      (∀ i j : Fin sig, C I x (.inl i, .inl j) = 0) ∧
        (∀ i j : Fin sig, C I x (.inr i, .inr j) = 0) := by
    have hu (p : ι × ι) := actionCoord I U LinearMap.id firstWeight (fun _ ↦ 1) hb
      (fun j ↦ by simp only [LinearMap.id_apply, one_smul]) x p
    have hd (p : ι × ι) := actionCoord I LinearMap.id D (fun _ ↦ 1) μ
      (fun i ↦ by simp only [LinearMap.id_apply, one_smul]) hc x p
    simp only [mul_one] at hu
    simp only [one_mul] at hd
    constructor
    · intro h
      have vanish (p : ι × ι) (hne : firstWeight p.1 ≠ μ p.2) : C I x p = 0 := by
        have he := congrArg (fun z ↦ C I z p) h
        rw [hu, hd] at he
        exact (smul_eq_zero.mp (by simpa only [sub_smul, sub_eq_zero] using he :
          (firstWeight p.1 - μ p.2) • C I x p = 0)).resolve_left (sub_ne_zero.mpr hne)
      exact ⟨fun i j ↦ vanish (.inl i, .inl j) hroots,
        fun i j ↦ vanish (.inr i, .inr j) hroots.symm⟩
    · rintro ⟨hl, hr⟩
      apply (C I).injective
      funext p
      rw [hu, hd]
      rcases p with ⟨i, j⟩
      cases i <;> cases j <;> simp [firstWeight, μ, hl, hr]

  have wedgeCoord (I : Type) [AddCommGroup I] [Module ℂ I]
      (x : (W ⊗[ℂ] L) ⊗[ℂ] I) (i j : Fin sig) :
      wedgeTwist κ.toLinearMap x = 0 →
        C I x (.inl i, .inr j) = C I x (.inr j, .inl i) := by
    let dual := exteriorPower.alternatingMapToDual ℂ W 2 ![b.coord (.inl i), b.coord (.inr j)]
    let eval := (TensorProduct.lid ℂ I).toLinearMap.comp
      (TensorProduct.map dual LinearMap.id)
    let read (p : ι × ι) : (W ⊗[ℂ] L) ⊗[ℂ] I →ₗ[ℂ] I :=
      (LinearMap.proj p).comp (C I).toLinearMap
    have h : eval.comp (wedgeTwist κ.toLinearMap) = read (.inl i, .inr j) -
        read (.inr j, .inl i) := by
      apply tensorBasis_ext (b.tensorProduct c)
      rintro ⟨p, q⟩ t
      simp only [LinearMap.comp_apply, Module.Basis.tensorProduct_apply, wedgeTwist_tmul, hk,
        eval, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul, dual, LinearMap.sub_apply, read, LinearMap.proj_apply,
        basisCoord I (p, q) t]
      exact alternatingDual_basis_pair b (.inl i) (.inr j) p q t
    intro hx
    have he := LinearMap.congr_fun h x
    change eval (wedgeTwist κ.toLinearMap x) =
      C I x (.inl i, .inr j) - C I x (.inr j, .inl i) at he
    rw [hx, map_zero] at he
    exact sub_eq_zero.mp he.symm

  let fill (I : Type) [AddCommGroup I] [Module ℂ I] (A : Matrix (Fin sig) (Fin sig) I) :
      ι × ι → I
    | (.inl i, .inr j) => A i j
    | (.inr j, .inl i) => A i j
    | _ => 0
  have reconstruct (I : Type) [AddCommGroup I] [Module ℂ I]
      (x : WeilTwistCommonKernel U D κ I) :
      fill I (fun i j ↦ C I x.val (.inl i, .inr j)) = C I x.val := by
    obtain ⟨hl, hr⟩ := (matching I x.val).mp x.property.1
    funext p
    rcases p with ⟨a, d⟩
    cases a with
    | inl a =>
      cases d with
      | inl d => exact (hl a d).symm
      | inr d => rfl
    | inr a =>
      cases d with
      | inl d => exact wedgeCoord I x.val d a x.property.2
      | inr d => exact (hr a d).symm
  have liftMatrix (I : Type) [AddCommGroup I] [Module ℂ I]
      (A : Matrix (Fin sig) (Fin sig) I) :
      ∃ x : WeilTwistCommonKernel U D κ I, C I x.val = fill I A := by
    let x := (C I).symm (fill I A)
    have hx : C I x = fill I A := (C I).apply_symm_apply _
    refine ⟨⟨x, (matching I x).mpr ?_, ?_⟩, hx⟩
    · rw [hx]
      exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · have hsum : x = ∑ p : ι × ι, (b p.1 ⊗ₜ[ℂ] c p.2) ⊗ₜ[ℂ] fill I A p := by
        apply (C I).injective
        rw [hx, map_sum]
        funext p
        simp only [Finset.sum_apply, basisCoord, Pi.single_apply, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
      have hswap (i j : Fin sig) :
          exteriorPower.ιMulti ℂ 2 ![b (.inr j), b (.inl i)] =
            -exteriorPower.ιMulti ℂ 2 ![b (.inl i), b (.inr j)] := by
        let w := b (.inl i)
        let z := b (.inr j)
        change exteriorPower.ιMulti ℂ 2 ![z, w] = -exteriorPower.ιMulti ℂ 2 ![w, z]
        have hvec : ![z, w] = ![w, z] ∘ Equiv.swap (0 : Fin 2) 1 := by
          funext i
          fin_cases i <;> rfl
        rw [hvec]
        exact (exteriorPower.ιMulti ℂ 2 (M := W)).map_swap _ (by decide)
      rw [hsum, map_sum, Fintype.sum_prod_type]
      change (∑ a : Fin sig ⊕ Fin sig, ∑ d : Fin sig ⊕ Fin sig,
        wedgeTwist κ.toLinearMap ((b a ⊗ₜ[ℂ] c d) ⊗ₜ[ℂ] fill I A (a, d))) = 0
      simp only [Fintype.sum_sum_type, wedgeTwist_tmul, hk, fill, TensorProduct.tmul_zero,
        Finset.sum_const_zero, zero_add, add_zero, hswap,
        TensorProduct.neg_tmul, Finset.sum_neg_distrib]
      let term (i j : Fin sig) := exteriorPower.ιMulti ℂ 2 ![b (.inl i), b (.inr j)] ⊗ₜ[ℂ] A i j
      change (∑ i, ∑ j, term i j) + -(∑ j, ∑ i, term i j) = 0
      rw [Finset.sum_comm (f := term), add_neg_cancel]

  let first (I : Type) [AddCommGroup I] [Module ℂ I] :
      WeilTwistCommonKernel U D κ I ≃ Matrix (Fin sig) (Fin sig) I :=
    Equiv.ofBijective (fun x i j ↦ C I x.val (.inl i, .inr j))
      ⟨fun x y h ↦ Subtype.ext ((C I).injective
        ((reconstruct I x).symm.trans ((congrArg (fill I) h).trans (reconstruct I y)))),
      fun A ↦ by
        obtain ⟨x, hx⟩ := liftMatrix I A
        exact ⟨x, funext fun i ↦ funext fun j ↦ congrFun hx (.inl i, .inr j)⟩⟩
  refine ⟨fun I _ _ _ _ _ ↦ (first I).trans PairedGraphLifts.firstMatrix.symm, ?_⟩
  intro I J _ _ _ _ _ _ _ _ _ _ φ x y hxy
  apply PairedGraphLifts.firstMatrix.injective
  rw [PairedGraphLifts.firstMatrix_map]
  have hmap : (C J).toLinearMap.comp (TensorProduct.map LinearMap.id φ) =
      (LinearMap.pi fun p ↦ φ.comp (LinearMap.proj p)).comp (C I).toLinearMap := by
    apply tensorBasis_ext (b.tensorProduct c)
    rintro ⟨i, j⟩ t
    rw [Module.Basis.tensorProduct_apply]
    funext p
    change C J (TensorProduct.map LinearMap.id φ ((b i ⊗ₜ[ℂ] c j) ⊗ₜ[ℂ] t)) p =
      φ (C I ((b i ⊗ₜ[ℂ] c j) ⊗ₜ[ℂ] t) p)
    rw [TensorProduct.map_tmul, LinearMap.id_apply, basisCoord J (i, j) (φ t),
      basisCoord I (i, j) t]
    by_cases hp : p = (i, j)
    · simp only [Pi.single_apply, if_pos hp]
    · simp only [Pi.single_apply, if_neg hp, map_zero]
  have he := LinearMap.congr_fun hmap x.val
  change C J (TensorProduct.map LinearMap.id φ x.val) = (fun p ↦ φ (C I x.val p)) at he
  change PairedGraphLifts.firstMatrix (PairedGraphLifts.firstMatrix.symm (first J y)) =
    (PairedGraphLifts.firstMatrix (PairedGraphLifts.firstMatrix.symm (first I x))).map φ
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Matrix.ext fun i j ↦ (congrArg (fun t ↦ C J t (.inl i, .inr j)) hxy).trans
    (congrFun he (.inl i, .inr j))

#print axioms weilTwistCommonKernel_equiv_pairedGraphs_aux

end HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel
