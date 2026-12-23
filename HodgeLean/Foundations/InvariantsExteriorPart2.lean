module

public import HodgeLean.Foundations.SchurWeylLie
public import HodgeLean.Foundations.InvariantsExteriorPart1

@[expose] public section

open PiTensorProduct Finset Module
open scoped TensorProduct

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HodgeLean.Foundations.SchurWeyl.dualAddCommGroup

namespace HodgeLean.Foundations.InvariantsExterior
open SchurWeyl

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

section Falsification

/-- For `W = K²`, `U = U' = K`, a single summand of θ is not invariant.
The traceless matrix sending `e₀` to `e₁` detects it. -/
theorem elementary_pair_not_invariant :
    let e₀ : Fin 2 → K := Pi.single 0 1
    let φ₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
    let z : ⋀[K]^2 (Space K (Fin 2 → K) K K) :=
      wedgePair (vectorIn (1 : K) e₀) (dualIn (1 : K) φ₀)
    z ∉ LieModule.maxTrivSubmodule K (slEnd K (Fin 2 → K))
      (⋀[K]^2 (Space K (Fin 2 → K) K K)) := by
  dsimp only
  intro hz
  let e₀ : Fin 2 → K := Pi.single 0 1
  let e₁ : Fin 2 → K := Pi.single 1 1
  let φ₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
  let f : Module.End K (Fin 2 → K) := φ₀.smulRight e₁
  have hf : f ∈ slEnd K (Fin 2 → K) := by
    rw [mem_slEnd, LinearMap.trace_smulRight]
    simp [φ₀, e₁]
  rw [LieModule.mem_maxTrivSubmodule] at hz
  have h := hz ⟨f, hf⟩
  rw [LieSubalgebra.coe_bracket_of_module, lie_eq_exteriorDer] at h
  change exteriorDer 2 (multiplicityLie K (Fin 2 → K) K K f)
    (wedgePair (vectorIn (1 : K) e₀) (dualIn (1 : K) φ₀)) = 0 at h
  have hv : (multiplicityLie K (Fin 2 → K) K K f) (vectorIn (1 : K) e₀) =
      vectorIn (1 : K) e₁ := by
    simp [multiplicityLie, LinearMap.prodMap_apply, f, e₀, e₁, φ₀]
  have hφ : dualLie K (Fin 2 → K) f φ₀ = 0 := by
    apply LinearMap.ext
    intro x
    simp [dualLie_apply, LinearMap.dualMap_apply, f, φ₀, e₁]
  have hd : (multiplicityLie K (Fin 2 → K) K K f) (dualIn (1 : K) φ₀) = 0 := by
    calc
      _ = dualIn (U := K) (1 : K) (dualLie K (Fin 2 → K) f φ₀) :=
        LinearMap.congr_fun (multiplicityLie_dualIn (U := K) f (1 : K)) φ₀
      _ = 0 := by rw [hφ, map_zero]
  rw [exteriorDer_wedgePair, hv, hd, map_zero, add_zero] at h
  let p : Module.Dual K (Space K (Fin 2 → K) K K) :=
    (LinearMap.proj 1).comp ((TensorProduct.rid K (Fin 2 → K)).toLinearMap.comp
      (LinearMap.fst K _ _))
  let q : Module.Dual K (Space K (Fin 2 → K) K K) :=
    ((Module.Dual.eval K (Fin 2 → K)) e₀).comp
      ((TensorProduct.rid K (Module.Dual K (Fin 2 → K))).toLinearMap.comp
        (LinearMap.snd K _ _))
  have hp := congrArg
    (exteriorPower.pairingDual K (Space K (Fin 2 → K) K K) 2
      (exteriorPower.ιMulti K 2 ![p, q])) h
  simp [wedgePair_apply, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two,
    p, q, e₀, e₁, φ₀] at hp

/-- Consequently that single summand is outside the span of the prescribed degree-two products. -/
theorem elementary_pair_not_generated :
    let e₀ : Fin 2 → K := Pi.single 0 1
    let φ₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
    let z : ⋀[K]^2 (Space K (Fin 2 → K) K K) :=
      wedgePair (vectorIn (1 : K) e₀) (dualIn (1 : K) φ₀)
    z ∉ generatedDegree 2 := by
  dsimp only
  intro hz
  exact elementary_pair_not_invariant (K := K) (generatedDegree_le_invariants 2 hz)

end Falsification

section TrivialTensorFactor

variable {V T : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]

omit [CharZero K] in
/-- Adding a trivial finite-dimensional tensor factor adds arbitrary multiplicity vectors
to a spanning set of invariants. No complete reducibility is needed. -/
theorem invariant_rTensor_iff_mem_span (S : Set (Module.End K V)) (t : V ⊗[K] T) :
    (∀ f ∈ S, f.rTensor T t = 0) ↔
      t ∈ Submodule.span K (Set.range
        (fun p : {v : V // ∀ f ∈ S, f v = 0} × T => p.1.val ⊗ₜ[K] p.2)) := by
  let b := Module.finBasis K T
  let c (i : Fin (finrank K T)) : V ⊗[K] T →ₗ[K] V :=
    (TensorProduct.rid K V).toLinearMap.comp ((b.coord i).lTensor V)
  have hc (i : Fin (finrank K T)) (f : Module.End K V) (x : V ⊗[K] T) :
      c i (f.rTensor T x) = f (c i x) := by
    induction x using TensorProduct.inductionOn with
    | tmul v w => simp [c]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hsum (x : V ⊗[K] T) : ∑ i, c i x ⊗ₜ[K] b i = x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [c, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_sum]
      change v ⊗ₜ[K] (∑ i, b.repr w i • b i) = v ⊗ₜ[K] w
      rw [b.sum_repr]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
  constructor
  · intro ht
    rw [← hsum t]
    apply Submodule.sum_mem
    intro i _
    refine Submodule.subset_span ⟨(⟨c i t, ?_⟩, b i), rfl⟩
    intro f hf
    rw [← hc, ht f hf, map_zero]
  · intro ht f hf
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨v, w⟩, rfl⟩ := hx
      simp [v.property f hf]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]

end TrivialTensorFactor

section Examples

example (v w : M) : wedgeQuotient 2 (tprod K ![v, w]) = wedgePair v w :=
  wedgeQuotient_tprod 2 ![v, w]

example (f : Module.End K M) (v w : M) :
    exteriorLie 2 f (wedgePair v w) = wedgePair (f v) w + wedgePair v (f w) :=
  exteriorDer_wedgePair f v w

variable {W U U' : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']

example (f : Module.End K W) (w : W) (φ : Module.Dual K W) (a : U) (a' : U') :
    multiplicityLie K W U U' f (w ⊗ₜ[K] a, φ ⊗ₜ[K] a') =
      (f w ⊗ₜ[K] a, -(φ.comp f) ⊗ₜ[K] a') := rfl

example (f : Module.End K W) (x y : Space K W U U') :
    invariantExteriorLie K W U U' 2 f (wedgePair x y) =
      wedgePair (multiplicityLie K W U U' f x) y +
        wedgePair x (multiplicityLie K W U U' f y) := exteriorDer_wedgePair _ _ _

example (w : W) (φ : Module.Dual K W) (a : U) (a' : U') :
    contractionToExterior a a' (w ⊗ₜ[K] φ) =
      exteriorPower.ιMulti K 2 ![vectorIn a w, dualIn a' φ] := rfl

example (t : Fin (finrank K W) → W) (a : U) :
    detWOf (U' := U') (exteriorPower.ιMulti K _ t) a =
      exteriorPower.ιMulti K _ (fun i => (t i ⊗ₜ[K] a, 0)) := by
  simp [detWOf, Function.comp_def]

example (t : Fin (finrank K W) → Module.Dual K W) (a' : U') :
    detWDualOf (U := U) (exteriorPower.ιMulti K _ t) a' =
      exteriorPower.ιMulti K _ (fun i => (0, t i ⊗ₜ[K] a')) := by
  simp [detWDualOf, Function.comp_def]

example (a : U) (a' : U') :
    detW (K := K) (W := W) (U' := U') a =
      exteriorPower.ιMulti K _ (fun i => ((Module.finBasis K W i) ⊗ₜ[K] a, 0)) ∧
    detWDual (K := K) (W := W) (U := U) a' =
      exteriorPower.ιMulti K _ (fun i => (0, (Module.finBasis K W).dualBasis i ⊗ₜ[K] a')) :=
  ⟨detW_eq a, detWDual_eq a'⟩

example : identityTensor (K := K) (W := Fin 2 → K) =
    (Pi.basisFun K (Fin 2) 0) ⊗ₜ[K] (Pi.basisFun K (Fin 2)).dualBasis 0 +
      (Pi.basisFun K (Fin 2) 1) ⊗ₜ[K] (Pi.basisFun K (Fin 2)).dualBasis 1 := by
  rw [identityTensor_eq_sum (Pi.basisFun K (Fin 2)), Fin.sum_univ_two]

example (a : U) (a' : U') : theta (K := K) (W := Fin 2 → K) a a' =
    wedgePair (vectorIn a (Pi.basisFun K (Fin 2) 0))
      (dualIn a' ((Pi.basisFun K (Fin 2)).dualBasis 0)) +
    wedgePair (vectorIn a (Pi.basisFun K (Fin 2) 1))
      (dualIn a' ((Pi.basisFun K (Fin 2)).dualBasis 1)) := by
  rw [theta_eq_sum (Pi.basisFun K (Fin 2)), Fin.sum_univ_two]

example (j : W →ₗ[K] U →ₗ[K] M) (w₀ w₁ : W) (a : U) :
    mixedDeterminant j ![w₀, w₁] (fun _ => a) =
      (2 : K) • multiplicityWedge j ![w₀, w₁] (fun _ => a) := by
  simpa using mixedDeterminant_const j ![w₀, w₁] a

example (a b : U) (a' b' : U') :
    exteriorPower.wedge K (Space K W U U') 2 2 (theta a a') (theta b b') ∈
      generatedDegree 4 :=
  Submodule.subset_span (GeneratorProduct.wedge (GeneratorProduct.theta a a')
    (GeneratorProduct.theta b b'))

end Examples

section TensorWords

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- Expand a tensor power using complementary operators in each slot. For the
projections onto the two summands this is the expansion into colored tensor words. -/
theorem sum_tensor_words (p q : Module.End K M) (h : p + q = 1) :
    (∑ s : Finset ι, PiTensorProduct.map (s.piecewise (fun _ => p) (fun _ => q))) =
      (1 : Module.End K (⨂[K] _ : ι, M)) := by
  let F := mapMultilinear K (fun _ : ι => M) (fun _ => M)
  have hh := F.map_add_univ (fun _ => p) (fun _ => q)
  have he : (fun _ : ι => p) + (fun _ => q) = (fun _ => (1 : Module.End K M)) := by
    funext i
    exact h
  rw [he] at hh
  simpa only [F, mapMultilinear_apply, PiTensorProduct.map_one] using hh.symm

omit [CharZero K] in
/-- Slotwise maps commuting with the action commute with its tensor derivation. -/
theorem tensorDer_map_commute (f : Module.End K M) (g : ι → Module.End K M)
    (h : ∀ i, f.comp (g i) = (g i).comp f) :
    (tensorDer ι f).comp (PiTensorProduct.map g) =
      (PiTensorProduct.map g).comp (tensorDer ι f) := by
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    map_tprod, tensorDer_tprod, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simpa using LinearMap.congr_fun (h i) (x i)
  · simp [Function.update_of_ne hj]

omit [CharZero K] in
/-- Each colored component of an invariant tensor remains invariant. -/
theorem invariant_tensor_word (p q f : Module.End K M)
    (hp : f.comp p = p.comp f) (hq : f.comp q = q.comp f)
    (s : Finset ι) (t : ⨂[K] _ : ι, M) (ht : tensorDer ι f t = 0) :
    tensorDer ι f (PiTensorProduct.map (s.piecewise (fun _ => p) (fun _ => q)) t) = 0 := by
  have hc := tensorDer_map_commute f (s.piecewise (fun _ => p) (fun _ => q))
    (by
      intro i
      by_cases hi : i ∈ s
      · simpa [hi] using hp
      · simpa [hi] using hq)
  have he := LinearMap.congr_fun hc t
  simpa only [LinearMap.comp_apply, ht, map_zero] using he

omit [CharZero K] in
/-- Slotwise intertwiners induce an intertwiner of tensor derivations. -/
theorem tensorDer_map {P : Type*} [AddCommGroup P] [Module K P]
    (f : Module.End K M) (g : Module.End K P) (j : ι → M →ₗ[K] P)
    (hj : ∀ i, g.comp (j i) = (j i).comp f) (t : ⨂[K] _ : ι, M) :
    tensorDer ι g (PiTensorProduct.map j t) = PiTensorProduct.map j (tensorDer ι f t) := by
  suffices h : (tensorDer ι g).comp (PiTensorProduct.map j) =
      (PiTensorProduct.map j).comp (tensorDer ι f) from LinearMap.congr_fun h t
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    map_tprod, tensorDer_tprod, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext l
  by_cases hl : l = i
  · subst l
    simpa using LinearMap.congr_fun (hj i) (x i)
  · simp [Function.update_of_ne hl]

end TensorWords

section TensorMultiplicity

variable (K) (W U ι : Type*) [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [FiniteDimensional K W] [FiniteDimensional K U]
  [Fintype ι] [DecidableEq ι]

/-- Canonical regrouping of tensor and multiplicity factors. A basis proves
invertibility; `tensorMultiplicityEquiv_toLinearMap` identifies its underlying
map with the basis-free tensor product of the slotwise bilinear maps.
Source: Bourbaki, *Algebra*, Chapter III, §5 (tensor products). -/
def tensorMultiplicityEquiv :
    (⨂[K] _ : ι, W) ⊗[K] (⨂[K] _ : ι, U) ≃ₗ[K] (⨂[K] _ : ι, W ⊗[K] U) :=
  ((Basis.piTensorProduct (fun _ : ι => Module.finBasis K W)).tensorProduct
    (Basis.piTensorProduct (fun _ : ι => Module.finBasis K U))).equiv
    (Basis.piTensorProduct (fun _ : ι =>
      (Module.finBasis K W).tensorProduct (Module.finBasis K U)))
    { toFun p := fun i => (p.1 i, p.2 i)
      invFun p := (fun i => (p i).1, fun i => (p i).2)
      left_inv := fun p => by cases p; rfl
      right_inv := fun p => rfl }

variable {K W U ι}

omit [CharZero K] in
theorem tensorMultiplicityEquiv_toLinearMap :
    (tensorMultiplicityEquiv K W U ι).toLinearMap =
      TensorProduct.lift (PiTensorProduct.map₂ (fun _ : ι => TensorProduct.mk K W U)) := by
  apply ((Basis.piTensorProduct (fun _ : ι => Module.finBasis K W)).tensorProduct
    (Basis.piTensorProduct (fun _ : ι => Module.finBasis K U))).ext
  intro p
  change tensorMultiplicityEquiv K W U ι _ = _
  unfold tensorMultiplicityEquiv
  rw [Basis.equiv_apply]
  simp [Basis.tensorProduct_apply', PiTensorProduct.map₂_tprod_tprod]

omit [CharZero K] in
theorem tensorMultiplicityEquiv_tprod (v : ι → W) (a : ι → U) :
    tensorMultiplicityEquiv K W U ι (tprod K v ⊗ₜ[K] tprod K a) =
      tprod K (fun i => v i ⊗ₜ[K] a i) := by
  change (tensorMultiplicityEquiv K W U ι).toLinearMap _ = _
  rw [tensorMultiplicityEquiv_toLinearMap]
  simp [Basis.tensorProduct_apply', PiTensorProduct.map₂_tprod_tprod]

omit [CharZero K] in
theorem tensorMultiplicityEquiv_tensorDer (f : Module.End K W)
    (t : (⨂[K] _ : ι, W) ⊗[K] (⨂[K] _ : ι, U)) :
    tensorDer ι (f.rTensor U) (tensorMultiplicityEquiv K W U ι t) =
      tensorMultiplicityEquiv K W U ι ((tensorDer ι f).rTensor _ t) := by
  suffices h : (tensorDer ι (f.rTensor U)).comp (tensorMultiplicityEquiv K W U ι).toLinearMap =
      (tensorMultiplicityEquiv K W U ι).toLinearMap.comp ((tensorDer ι f).rTensor _) from
    LinearMap.congr_fun h t
  apply ((Basis.piTensorProduct (fun _ : ι => Module.finBasis K W)).tensorProduct
    (Basis.piTensorProduct (fun _ : ι => Module.finBasis K U))).ext
  intro p
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.tensorProduct_apply',
    Basis.piTensorProduct_apply, tensorMultiplicityEquiv_tprod, LinearMap.rTensor_tmul,
    tensorDer_tprod, TensorProduct.sum_tmul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj]

example (w : W) (a : U) :
    tensorMultiplicityEquiv K W U (Fin 1)
      (tprod K (fun _ => w) ⊗ₜ[K] tprod K (fun _ => a)) =
      tprod K (fun _ => w ⊗ₜ[K] a) := tensorMultiplicityEquiv_tprod _ _

/-- Regroup both kinds of multiplicity slots, keeping `U` and `U'` separate.
Source: constructed here from Mathlib's tensor-factor commutation and `tensorMultiplicityEquiv`. -/
def mixedMultiplicityEquiv
    (U' κ : Type*) [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
    [Fintype κ] [DecidableEq κ] :
    MixedTensor K W ι κ ⊗[K] ((⨂[K] _ : ι, U) ⊗[K] (⨂[K] _ : κ, U')) ≃ₗ[K]
      (⨂[K] _ : ι, W ⊗[K] U) ⊗[K] (⨂[K] _ : κ, Module.Dual K W ⊗[K] U') :=
  (TensorProduct.tensorTensorTensorComm K _ _ _ _).trans
    (TensorProduct.congr (tensorMultiplicityEquiv K W U ι)
      (tensorMultiplicityEquiv K (Module.Dual K W) U' κ))

example (U' κ : Type*) [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
    [Fintype κ] [DecidableEq κ]
    (t : MixedTensor K W ι κ ⊗[K] ((⨂[K] _ : ι, U) ⊗[K] (⨂[K] _ : κ, U'))) :
    (mixedMultiplicityEquiv (K := K) (W := W) (U := U) (U' := U') (ι := ι) κ).symm
      (mixedMultiplicityEquiv (K := K) (W := W) (U := U) (U' := U') (ι := ι) κ t) = t :=
  LinearEquiv.symm_apply_apply _ t

variable {U' κ : Type*} [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
  [Fintype κ] [DecidableEq κ]

omit [CharZero K] in
/-- The regrouping is equivariant; the two multiplicity tensor powers are trivial factors. -/
theorem mixedMultiplicityEquiv_lie (f : Module.End K W)
    (t : MixedTensor K W ι κ ⊗[K] ((⨂[K] _ : ι, U) ⊗[K] (⨂[K] _ : κ, U'))) :
    mixedMultiplicityEquiv (K := K) (W := W) (U := U) (ι := ι) U' κ
      ((mixedLie K W ι κ f).rTensor _ t) =
    ((tensorDer ι (f.rTensor U)).rTensor (⨂[K] _ : κ, Module.Dual K W ⊗[K] U') +
      (tensorDer κ ((dualLie K W f).rTensor U')).lTensor (⨂[K] _ : ι, W ⊗[K] U))
      (mixedMultiplicityEquiv (K := K) (W := W) (U := U) (ι := ι) U' κ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z a =>
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      induction a using TensorProduct.inductionOn with
      | tmul u u' =>
        change mixedMultiplicityEquiv (K := K) (W := W) (U := U) (ι := ι) U' κ
          ((((tensorDer ι f).rTensor (⨂[K] _ : κ, Module.Dual K W) + (tensorDer κ (dualLie K W f)).lTensor (⨂[K] _ : ι, W))
            (v ⊗ₜ[K] w)) ⊗ₜ[K] (u ⊗ₜ[K] u')) = _
        simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          mixedMultiplicityEquiv, LinearEquiv.trans_apply,
          TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.congr_tmul,
          tensorMultiplicityEquiv_tensorDer]
      | add a b ha hb => simp_all only [TensorProduct.tmul_add, map_add]
    | add a b ha hb => simp_all only [TensorProduct.add_tmul, map_add]
  | add a b ha hb => simp_all only [map_add]

end TensorMultiplicity

section SlotReindex

variable {ι κ ι' κ' : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

omit [CharZero K] in
/-- Relabelling tensor slots intertwines the derivation action. -/
theorem reindex_tensorDer (e : ι ≃ κ) (f : Module.End K M)
    (t : ⨂[K] _ : ι, M) :
    PiTensorProduct.reindex K (fun _ : ι => M) e (tensorDer ι f t) =
      tensorDer κ f (PiTensorProduct.reindex K (fun _ : ι => M) e t) := by
  suffices h : (PiTensorProduct.reindex K (fun _ : ι => M) e).toLinearMap.comp
      (tensorDer ι f) = (tensorDer κ f).comp
        (PiTensorProduct.reindex K (fun _ : ι => M) e).toLinearMap from
    LinearMap.congr_fun h t
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, tensorDer_tprod, map_sum, reindex_tprod]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  by_cases h : e.symm j = i
  · have hj : j = e i := by simpa using congrArg e h
    subst j
    simp only [Equiv.symm_apply_apply, Function.update_self]
    exact congrArg (fun j => f (x j)) (e.symm_apply_apply i).symm
  · have hj : j ≠ e i := by
      intro hj
      apply h
      rw [hj, Equiv.symm_apply_apply]
    simp [Function.update_of_ne h, Function.update_of_ne hj]

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Independently relabel the vector and covector slots of a mixed tensor.
Source: Mathlib's `PiTensorProduct.reindex`, applied independently to both tensor factors. -/
def mixedReindex (e : ι ≃ ι') (d : κ ≃ κ') :
    MixedTensor K W ι κ ≃ₗ[K] MixedTensor K W ι' κ' :=
  TensorProduct.congr (PiTensorProduct.reindex K (fun _ : ι => W) e)
    (PiTensorProduct.reindex K (fun _ : κ => Module.Dual K W) d)

example (e : ι ≃ ι') (d : κ ≃ κ') (t : MixedTensor K W ι κ) :
    (mixedReindex (K := K) (W := W) e d).symm (mixedReindex e d t) = t :=
  LinearEquiv.symm_apply_apply _ t

omit [CharZero K] in
/-- Mixed-slot relabelling is equivariant for `gl(W)`, hence also for `sl(W)`. -/
theorem mixedReindex_lie (e : ι ≃ ι') (d : κ ≃ κ') (f : Module.End K W)
    (t : MixedTensor K W ι κ) :
    mixedReindex e d ⁅f, t⁆ = ⁅f, mixedReindex e d t⁆ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [lie_mixedTensor, mixedLie_apply, LinearMap.sub_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_sub, mixedReindex,
      TensorProduct.congr_tmul, reindex_tensorDer]
  | add x y hx hy => simp only [lie_add, map_add, hx, hy]

/-- Invariant membership is preserved and reflected by slot relabelling. -/
theorem mixedReindex_mem_invariants_iff (e : ι ≃ ι') (d : κ ≃ κ')
    (t : MixedTensor K W ι κ) :
    mixedReindex e d t ∈ LieModule.maxTrivSubmodule K (slEnd K W)
      (MixedTensor K W ι' κ') ↔
    t ∈ LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) := by
  simp only [LieModule.mem_maxTrivSubmodule, LieSubalgebra.coe_bracket_of_module,
    ← mixedReindex_lie, map_eq_zero_iff _ (mixedReindex e d).injective]

/-- Transport an invariant spanning family along arbitrary slot bijections. -/
theorem mixedReindex_invariants_eq_span {A : Type*}
    (e : ι ≃ ι') (d : κ ≃ κ') (g : A → MixedTensor K W ι κ)
    (hg : (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) :
      Submodule K _) = Submodule.span K (Set.range g)) :
    (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι' κ') :
      Submodule K _) = Submodule.span K (Set.range (fun a => mixedReindex e d (g a))) := by
  have hm : Submodule.map (mixedReindex (K := K) (W := W) e d).toLinearMap
      (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) : Submodule K _) =
      (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι' κ') : Submodule K _) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mixedReindex_mem_invariants_iff e d y).2 hy
    · intro hx
      obtain ⟨y, rfl⟩ := (mixedReindex (K := K) (W := W) e d).surjective x
      exact ⟨y, (mixedReindex_mem_invariants_iff e d y).1 hx, rfl⟩
  rw [← hm, hg, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨g a, ⟨a, rfl⟩, rfl⟩

variable [FiniteDimensional K W]

/-- T8(a), with extra covector slots in any finite index type of the required size. -/
theorem invariants_eq_span_detPow_reindex (m : ℕ)
    (d : (ι ⊕ Blocks (finrank K W) m) ≃ κ) :
    (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) : Submodule K _) =
      Submodule.span K (Set.range fun τ : Equiv.Perm (ι ⊕ Blocks (finrank K W) m) =>
        mixedReindex (Equiv.refl ι) d
          ((permRep K (Module.Dual K W) _ τ).lTensor _
            (extendDual (detPow K W m) (contraction K W ι 1)))) :=
  mixedReindex_invariants_eq_span (Equiv.refl ι) d _ (maxTriv_slEnd_eq_span_detPow ι m)

/-- T8(a), with extra vector slots in any finite index type of the required size. -/
theorem invariants_eq_span_detPowDual_reindex (m : ℕ)
    (e : (κ ⊕ Blocks (finrank K W) m) ≃ ι) :
    (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) : Submodule K _) =
      Submodule.span K (Set.range fun τ : Equiv.Perm (κ ⊕ Blocks (finrank K W) m) =>
        mixedReindex e (Equiv.refl κ)
          ((permRep K W _ τ).rTensor _
            (extendVec (detPowDual K W m) (contraction K W κ 1)))) :=
  mixedReindex_invariants_eq_span e (Equiv.refl κ) _ (maxTriv_slEnd_eq_span_detPowDual κ m)

/-- Equal vector and covector cardinalities give the relabelled contraction span. -/
theorem invariants_eq_span_contraction_reindex (d : ι ≃ κ) :
    (LieModule.maxTrivSubmodule K (slEnd K W) (MixedTensor K W ι κ) : Submodule K _) =
      Submodule.span K (Set.range fun τ : Equiv.Perm ι =>
        mixedReindex (Equiv.refl ι) d (contraction K W ι τ)) :=
  mixedReindex_invariants_eq_span (Equiv.refl ι) d _ maxTriv_slEnd_eq_span_contraction

/-- The cardinality condition supplies the slot bijection used by T8(a).
Source: constructed here from Mathlib's `Fintype.equivOfCardEq`. -/
def blockSlotEquiv (m : ℕ)
    (h : Fintype.card κ = Fintype.card ι + m * finrank K W) :
    (ι ⊕ Blocks (finrank K W) m) ≃ κ :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum, card_blocks]; exact h.symm)

example (m : ℕ) (h : Fintype.card κ = Fintype.card ι + m * finrank K W) :
    Function.Bijective (blockSlotEquiv (K := K) (W := W) m h) :=
  (blockSlotEquiv (K := K) (W := W) m h).bijective

end SlotReindex

section OrderedWords

variable {V D : Type*} [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Embed an ordered colored word into the tensor power of the direct sum.
Source: constructed here from Mathlib's direct-sum inclusions and tensor-product maps. -/
def orderedWordIn :
    (⨂[K] _ : ι, V) ⊗[K] (⨂[K] _ : κ, D) →ₗ[K] (⨂[K] _ : ι ⊕ κ, V × D) :=
  (tmulEquiv K (V × D)).toLinearMap.comp
    (TensorProduct.map (PiTensorProduct.map (fun _ : ι => LinearMap.inl K V D))
      (PiTensorProduct.map (fun _ : κ => LinearMap.inr K V D)))

/-- Recover the vector and dual slots of an ordered colored word.
Source: constructed here from Mathlib's product projections and tensor-product maps. -/
def orderedWordOut :
    (⨂[K] _ : ι ⊕ κ, V × D) →ₗ[K] (⨂[K] _ : ι, V) ⊗[K] (⨂[K] _ : κ, D) :=
  (TensorProduct.map (PiTensorProduct.map (fun _ : ι => LinearMap.fst K V D))
      (PiTensorProduct.map (fun _ : κ => LinearMap.snd K V D))).comp
    (tmulEquiv K (V × D)).symm.toLinearMap

omit [CharZero K] in
/-- The ordered colored-word embedding is split injective. -/
theorem orderedWordOut_in (t : (⨂[K] _ : ι, V) ⊗[K] (⨂[K] _ : κ, D)) :
    orderedWordOut (orderedWordIn t) = t := by
  suffices h : (orderedWordOut (K := K) (V := V) (D := D) (ι := ι) (κ := κ)).comp
      orderedWordIn = LinearMap.id from LinearMap.congr_fun h t
  ext v w
  simp [orderedWordOut, orderedWordIn, tmulEquiv_apply, tmulEquiv_symm_apply]

omit [CharZero K] in
/-- Grouping an ordered colored word intertwines the two tensor derivations. -/
theorem tensorDer_orderedWordIn (f : Module.End K V) (g : Module.End K D)
    (t : (⨂[K] _ : ι, V) ⊗[K] (⨂[K] _ : κ, D)) :
    tensorDer (ι ⊕ κ) (f.prodMap g) (orderedWordIn t) =
      orderedWordIn (((tensorDer ι f).rTensor (⨂[K] _ : κ, D) + (tensorDer κ g).lTensor (⨂[K] _ : ι, V)) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    have hl : ∀ _ : ι, (f.prodMap g).comp (LinearMap.inl K V D) =
        (LinearMap.inl K V D).comp f := by intro i; ext x <;> simp
    have hr : ∀ _ : κ, (f.prodMap g).comp (LinearMap.inr K V D) =
        (LinearMap.inr K V D).comp g := by intro i; ext x <;> simp
    simp only [orderedWordIn, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, tensorDer_tmulEquiv, tensorDer_map f (f.prodMap g) _ hl,
      tensorDer_map g (f.prodMap g) _ hr, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add]
  | add a b ha hb => simp_all only [map_add]

/-- The colored component with vector slots first and covector slots second.
Source: constructed here by tensoring the two canonical product projections. -/
def orderedWordProjection : Module.End K (⨂[K] _ : ι ⊕ κ, V × D) :=
  PiTensorProduct.map (Sum.elim
    (fun _ : ι => (LinearMap.inl K V D).comp (LinearMap.fst K V D))
    (fun _ : κ => (LinearMap.inr K V D).comp (LinearMap.snd K V D)))

omit [CharZero K] in
/-- Grouping and then inserting recovers exactly the chosen colored component. -/
theorem orderedWordIn_out (t : ⨂[K] _ : ι ⊕ κ, V × D) :
    orderedWordIn (orderedWordOut t) = orderedWordProjection t := by
  suffices h : (orderedWordIn (K := K) (V := V) (D := D) (ι := ι) (κ := κ)).comp
      orderedWordOut = orderedWordProjection from LinearMap.congr_fun h t
  ext v
  simp only [orderedWordOut, orderedWordIn, orderedWordProjection, LinearMap.comp_apply,
    LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, tmulEquiv_symm_apply,
    TensorProduct.map_tmul, map_tprod, tmulEquiv_apply]
  congr 1
  funext i
  cases i <;> rfl

omit [CharZero K] in
/-- Invariant colored tensors give invariant ordered mixed tensors, without semisimplicity. -/
theorem invariant_orderedWordOut (f : Module.End K V) (g : Module.End K D)
    (t : ⨂[K] _ : ι ⊕ κ, V × D) (ht : tensorDer (ι ⊕ κ) (f.prodMap g) t = 0) :
    ((tensorDer ι f).rTensor (⨂[K] _ : κ, D) + (tensorDer κ g).lTensor (⨂[K] _ : ι, V)) (orderedWordOut t) = 0 := by
  have hinj : Function.Injective
      (orderedWordIn (K := K) (V := V) (D := D) (ι := ι) (κ := κ)) :=
    Function.LeftInverse.injective orderedWordOut_in
  apply hinj
  rw [map_zero, ← tensorDer_orderedWordIn, orderedWordIn_out]
  have hc := tensorDer_map_commute (f.prodMap g)
    (Sum.elim (fun _ : ι => (LinearMap.inl K V D).comp (LinearMap.fst K V D))
      (fun _ : κ => (LinearMap.inr K V D).comp (LinearMap.snd K V D))) (by
        intro i
        cases i <;> ext x <;> simp)
  have he := LinearMap.congr_fun hc t
  simpa only [LinearMap.comp_apply, ht, map_zero, orderedWordProjection] using he

omit [CharZero K] in
/-- The projection to an ordered word intertwines the full derivation action. -/
theorem orderedWordOut_tensorDer (f : Module.End K V) (g : Module.End K D)
    (t : ⨂[K] _ : ι ⊕ κ, V × D) :
    orderedWordOut (tensorDer (ι ⊕ κ) (f.prodMap g) t) =
      ((tensorDer ι f).rTensor (⨂[K] _ : κ, D) +
        (tensorDer κ g).lTensor (⨂[K] _ : ι, V)) (orderedWordOut t) := by
  have hinj : Function.Injective
      (orderedWordIn (K := K) (V := V) (D := D) (ι := ι) (κ := κ)) :=
    Function.LeftInverse.injective orderedWordOut_in
  apply hinj
  rw [← tensorDer_orderedWordIn, orderedWordIn_out, orderedWordIn_out]
  have hc := tensorDer_map_commute (f.prodMap g)
    (Sum.elim (fun _ : ι => (LinearMap.inl K V D).comp (LinearMap.fst K V D))
      (fun _ : κ => (LinearMap.inr K V D).comp (LinearMap.snd K V D))) (by
        intro i
        cases i <;> ext x <;> simp)
  exact (LinearMap.congr_fun hc t).symm

end OrderedWords

section ColoredWords

variable {V D : Type*} [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Insert a word with vector slots `s` and dual slots its complement.
Source: constructed here by reindexing `orderedWordIn` along `Equiv.sumCompl`. -/
def coloredWordIn (s : Finset ι) :
    (⨂[K] _ : {i // i ∈ s}, V) ⊗[K] (⨂[K] _ : {i // i ∉ s}, D) →ₗ[K]
      (⨂[K] _ : ι, V × D) :=
  (PiTensorProduct.reindex K (fun _ => V × D) (Equiv.sumCompl (· ∈ s))).toLinearMap.comp
    orderedWordIn

/-- Group a colored word into its vector slots and its dual slots.
Source: constructed here by reindexing `orderedWordOut` along `Equiv.sumCompl`. -/
def coloredWordOut (s : Finset ι) :
    (⨂[K] _ : ι, V × D) →ₗ[K]
      (⨂[K] _ : {i // i ∈ s}, V) ⊗[K] (⨂[K] _ : {i // i ∉ s}, D) :=
  orderedWordOut.comp
    (PiTensorProduct.reindex K (fun _ : ι => V × D) (Equiv.sumCompl (· ∈ s)).symm).toLinearMap

omit [CharZero K] in
/-- The split maps recover precisely the complementary-slot component. -/
theorem coloredWordIn_out (s : Finset ι) (t : ⨂[K] _ : ι, V × D) :
    coloredWordIn s (coloredWordOut s t) =
      PiTensorProduct.map (s.piecewise
        (fun _ => (LinearMap.inl K V D).comp (LinearMap.fst K V D))
        (fun _ => (LinearMap.inr K V D).comp (LinearMap.snd K V D))) t := by
  suffices h : (coloredWordIn (K := K) (V := V) (D := D) s).comp (coloredWordOut s) =
      PiTensorProduct.map (s.piecewise
        (fun _ => (LinearMap.inl K V D).comp (LinearMap.fst K V D))
        (fun _ => (LinearMap.inr K V D).comp (LinearMap.snd K V D))) from
    LinearMap.congr_fun h t
  ext v
  simp only [coloredWordIn, coloredWordOut, LinearMap.compMultilinearMap_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, reindex_tprod, Equiv.symm_symm,
    orderedWordOut, orderedWordIn, tmulEquiv_symm_apply, TensorProduct.map_tmul,
    map_tprod, tmulEquiv_apply, reindex_tprod]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp [Equiv.sumCompl_symm_apply_of_pos hi, hi]
  · simp [Equiv.sumCompl_symm_apply_of_neg hi, hi]

omit [CharZero K] in
/-- Every tensor is the sum of its grouped colored words. -/
theorem sum_coloredWordIn_out (t : ⨂[K] _ : ι, V × D) :
    ∑ s : Finset ι, coloredWordIn s (coloredWordOut s t) = t := by
  simp_rw [coloredWordIn_out]
  have h := LinearMap.congr_fun (sum_tensor_words (ι := ι)
    ((LinearMap.inl K V D).comp (LinearMap.fst K V D))
    ((LinearMap.inr K V D).comp (LinearMap.snd K V D)) (by ext x <;> simp)) t
  simpa only [LinearMap.sum_apply, Module.End.one_apply] using h

omit [CharZero K] in
/-- Grouping any coloring preserves invariance for the block-diagonal action. -/
theorem invariant_coloredWordOut (s : Finset ι) (f : Module.End K V) (g : Module.End K D)
    (t : ⨂[K] _ : ι, V × D) (ht : tensorDer ι (f.prodMap g) t = 0) :
    ((tensorDer {i // i ∈ s} f).rTensor (⨂[K] _ : {i // i ∉ s}, D) +
      (tensorDer {i // i ∉ s} g).lTensor (⨂[K] _ : {i // i ∈ s}, V))
        (coloredWordOut s t) = 0 := by
  apply invariant_orderedWordOut
  have he := reindex_tensorDer (K := K) (M := V × D)
    (Equiv.sumCompl (· ∈ s)).symm (f.prodMap g) t
  rw [ht, map_zero] at he
  exact he.symm

omit [CharZero K] in
/-- The grouping for an arbitrary coloring is equivariant for the full action. -/
theorem coloredWordOut_tensorDer (s : Finset ι) (f : Module.End K V) (g : Module.End K D)
    (t : ⨂[K] _ : ι, V × D) :
    coloredWordOut s (tensorDer ι (f.prodMap g) t) =
      ((tensorDer {i // i ∈ s} f).rTensor (⨂[K] _ : {i // i ∉ s}, D) +
        (tensorDer {i // i ∉ s} g).lTensor (⨂[K] _ : {i // i ∈ s}, V))
          (coloredWordOut s t) := by
  change orderedWordOut ((PiTensorProduct.reindex K (fun _ : ι => V × D)
    (Equiv.sumCompl (· ∈ s)).symm) (tensorDer ι (f.prodMap g) t)) = _
  rw [reindex_tensorDer, orderedWordOut_tensorDer]
  rfl

end ColoredWords

section ColoredMultiplicities

variable {W U U' : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The grouped mixed tensor and its two distinct multiplicity factors for one coloring. Source:
constructed here. -/
abbrev ColoredMultiplicityTensor (s : Finset ι) :=
  MixedTensor K W {i // i ∈ s} {i // i ∉ s} ⊗[K]
    ((⨂[K] _ : {i // i ∈ s}, U) ⊗[K] (⨂[K] _ : {i // i ∉ s}, U'))

/-- Include a grouped mixed tensor with multiplicities into its colored summand.
Source: constructed here from `mixedMultiplicityEquiv` and `coloredWordIn`. -/
def coloredMultiplicityIn (s : Finset ι) :
    ColoredMultiplicityTensor (K := K) (W := W) (U := U) (U' := U') s →ₗ[K]
      (⨂[K] _ : ι, Space K W U U') :=
  (coloredWordIn s).comp
    (mixedMultiplicityEquiv (K := K) (W := W) (U := U) U' {i // i ∉ s}).toLinearMap

/-- Group any colored component as mixed tensors tensored with trivial multiplicities.
Source: constructed here from `coloredWordOut` and the inverse of `mixedMultiplicityEquiv`. -/
def coloredMultiplicityOut (s : Finset ι) :
    (⨂[K] _ : ι, Space K W U U') →ₗ[K]
      ColoredMultiplicityTensor (K := K) (W := W) (U := U) (U' := U') s :=
  (mixedMultiplicityEquiv (K := K) (W := W) (U := U) U' {i // i ∉ s}).symm.toLinearMap.comp
    (coloredWordOut s)

/-- Grouping and re-inserting all colorings recovers the original tensor. -/
theorem sum_coloredMultiplicityIn_out (t : ⨂[K] _ : ι, Space K W U U') :
    ∑ s : Finset ι, coloredMultiplicityIn s (coloredMultiplicityOut s t) = t := by
  simpa only [coloredMultiplicityIn, coloredMultiplicityOut, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using sum_coloredWordIn_out t

/-- Each grouped colored component of an invariant tensor is a mixed invariant with
trivial multiplicity factors. This is the `gl(W)`-equivariant colored-word reduction. -/
theorem invariant_coloredMultiplicityOut (s : Finset ι) (f : Module.End K W)
    (t : ⨂[K] _ : ι, Space K W U U')
    (ht : tensorDer ι (multiplicityLie K W U U' f) t = 0) :
    (mixedLie K W {i // i ∈ s} {i // i ∉ s} f).rTensor
      ((⨂[K] _ : {i // i ∈ s}, U) ⊗[K] (⨂[K] _ : {i // i ∉ s}, U'))
      (coloredMultiplicityOut s t) = 0 := by
  apply (mixedMultiplicityEquiv (K := K) (W := W) (U := U)
    (ι := {i // i ∈ s}) U' {i // i ∉ s}).injective
  rw [map_zero, mixedMultiplicityEquiv_lie]
  simp only [coloredMultiplicityOut, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact invariant_coloredWordOut s (f.rTensor U) ((dualLie K W f).rTensor U') t ht

/-- Full `gl(W)` equivariance of grouping a colored tensor with its multiplicities. -/
theorem coloredMultiplicityOut_tensorDer (s : Finset ι) (f : Module.End K W)
    (t : ⨂[K] _ : ι, Space K W U U') :
    coloredMultiplicityOut s (tensorDer ι (multiplicityLie K W U U' f) t) =
      (mixedLie K W {i // i ∈ s} {i // i ∉ s} f).rTensor
        ((⨂[K] _ : {i // i ∈ s}, U) ⊗[K] (⨂[K] _ : {i // i ∉ s}, U'))
        (coloredMultiplicityOut s t) := by
  apply (mixedMultiplicityEquiv (K := K) (W := W) (U := U)
    (ι := {i // i ∈ s}) U' {i // i ∉ s}).injective
  rw [mixedMultiplicityEquiv_lie]
  simp only [coloredMultiplicityOut, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact coloredWordOut_tensorDer s (f.rTensor U) ((dualLie K W f).rTensor U') t

set_option maxHeartbeats 400000 in
/-- The remaining block-image obligation suffices for the reverse inclusion.
The premise concerns only mixed-tensor invariants with a trivial multiplicity factor;
T8(a) and `mixedReindex_invariants_eq_span` supply their spanning families. -/
theorem invariants_le_generatedDegree_of_colored_images (k : ℕ)
    (himages : ∀ (s : Finset (Fin k))
      (v : MixedTensor K W {i // i ∈ s} {i // i ∉ s}),
      v ∈ LieModule.maxTrivSubmodule K (slEnd K W)
        (MixedTensor K W {i // i ∈ s} {i // i ∉ s}) →
      ∀ a : (⨂[K] _ : {i // i ∈ s}, U) ⊗[K] (⨂[K] _ : {i // i ∉ s}, U'),
        wedgeQuotient k (coloredMultiplicityIn s (v ⊗ₜ[K] a)) ∈ generatedDegree k) :
    (LieModule.maxTrivSubmodule K (slEnd K W) (⋀[K]^k (Space K W U U')) : Submodule K _) ≤
      generatedDegree (K := K) (W := W) (U := U) (U' := U') k := by
  intro v hv
  change ∀ f : slEnd K W, ⁅f, v⁆ = 0 at hv
  let t := (k.factorial : K)⁻¹ • exteriorPower.toTensorPower K (Space K W U U') k v
  have hq : wedgeQuotient k t = v := by
    simp only [t, map_smul, wedgeQuotient_toTensorPower, smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_smul]
  have ht (f : slEnd K W) : tensorDer (Fin k) (multiplicityLie K W U U' f) t = 0 := by
    have hh := hv f
    rw [LieSubalgebra.coe_bracket_of_module] at hh
    simp only [t, map_smul, ← toTensorPower_lie, hh, map_zero, smul_zero]
  rw [← hq, ← sum_coloredMultiplicityIn_out t, map_sum]
  apply Submodule.sum_mem
  intro s _
  let S : Set (Module.End K (MixedTensor K W {i // i ∈ s} {i // i ∉ s})) :=
    Set.range (fun f : slEnd K W => mixedLie K W {i // i ∈ s} {i // i ∉ s} f)
  have hz : ∀ f ∈ S, f.rTensor
      ((⨂[K] _ : {i // i ∈ s}, U) ⊗[K] (⨂[K] _ : {i // i ∉ s}, U'))
      (coloredMultiplicityOut s t) = 0 := by
    rintro _ ⟨f, rfl⟩
    exact invariant_coloredMultiplicityOut (K := K) (W := W) (U := U) (U' := U')
      (ι := Fin k) s (f : Module.End K W) t (ht f)
  have hs := (invariant_rTensor_iff_mem_span (K := K)
    (V := MixedTensor K W {i // i ∈ s} {i // i ∉ s})
    (T := (⨂[K] _ : {i // i ∈ s}, U) ⊗[K] (⨂[K] _ : {i // i ∉ s}, U'))
    S (coloredMultiplicityOut s t)).1 hz
  generalize hzdef : coloredMultiplicityOut s t = z at hs ⊢
  clear hzdef
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, a⟩, rfl⟩ := hx
    apply himages s w.val
    rw [LieModule.mem_maxTrivSubmodule]
    intro f
    rw [LieSubalgebra.coe_bracket_of_module, lie_mixedTensor]
    exact w.property _ ⟨f, rfl⟩
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => simp only [map_smul]; exact Submodule.smul_mem _ c hx

end ColoredMultiplicities

end HodgeLean.Foundations.InvariantsExterior
