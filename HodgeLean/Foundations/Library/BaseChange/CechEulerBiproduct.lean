module

public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulDefs
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring

/-! # Ordered Čech Euler values of finite biproduct powers

Sections of the biproduct of `m` copies of a module over an open are the `m`-tuples of sections
(`sectionEquiv`, from `biproduct.total` and `biproduct.ι_π`), compatibly with restriction, so the
Čech cochains of the biproduct are `m`-tuples of cochains (`cochainEquiv`, commuting with the
differential). Cocycles and cohomology of a complex that is degreewise an `m`-fold power are
`m`-fold powers (`kerEquiv`, `cohomEquiv`), which gives
`orderedCechEulerBiproductPower_of_cochains`. No separatedness or quasi-coherence is used.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open Scheme.Modules
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)
open HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul (OrderedCechEulerBiproductPower)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.CechEulerBiproduct

universe u

section Complex

variable {k : Type u} [Field k] {C D : ℕ → Type u} [∀ q, AddCommGroup (C q)]
  [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
  (dC : ∀ q, C q →ₗ[k] C (q + 1)) (dD : ∀ q, D q →ₗ[k] D (q + 1)) {m : ℕ}
  (E : ∀ q, C q ≃ₗ[k] (Fin m → D q))
  (hE : ∀ q (c : C q) (j : Fin m), E (q + 1) (dC q c) j = dD q (E q c j))

include hE

/-- The differential through the inverse of a degreewise power identification. -/
theorem dC_symm (q : ℕ) (v : Fin m → D q) :
    dC q ((E q).symm v) = (E (q + 1)).symm (fun j => dD q (v j)) := by
  apply (E (q + 1)).injective
  funext j
  rw [hE, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Cocycles of a complex that is degreewise an `m`-fold power are `m`-tuples of cocycles. -/
def kerEquiv (q : ℕ) : LinearMap.ker (dC q) ≃ₗ[k] (Fin m → LinearMap.ker (dD q)) where
  toFun z j := ⟨E q z.1 j, by
    rw [LinearMap.mem_ker, ← hE q z.1 j, LinearMap.mem_ker.mp z.2, map_zero, Pi.zero_apply]⟩
  map_add' z w := by
    funext j
    apply Subtype.ext
    simp
  map_smul' a z := by
    funext j
    apply Subtype.ext
    simp
  invFun w := ⟨(E q).symm (fun j => (w j).1), by
    have hz : (fun j => dD q (w j).1) = 0 := funext fun j => LinearMap.mem_ker.mp (w j).2
    rw [LinearMap.mem_ker, dC_symm dC dD E hE, hz, map_zero]⟩
  left_inv z := Subtype.ext ((E q).symm_apply_apply z.1)
  right_inv w := by
    funext j
    exact Subtype.ext (congrFun ((E q).apply_symm_apply (fun j => (w j).1)) j)

/-- The coboundaries correspond under `kerEquiv`. -/
theorem map_kerEquiv (q : ℕ) :
    ((LinearMap.range (dC q)).comap (LinearMap.ker (dC (q + 1))).subtype).map
        (kerEquiv dC dD E hE (q + 1) : LinearMap.ker (dC (q + 1)) →ₗ[k]
          (Fin m → LinearMap.ker (dD (q + 1)))) =
      Submodule.pi Set.univ
        (fun _ : Fin m => (LinearMap.range (dD q)).comap (LinearMap.ker (dD (q + 1))).subtype) := by
  apply le_antisymm
  · rintro w ⟨z, hz, rfl⟩
    rw [Submodule.mem_pi]
    intro j _
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hz)
    refine Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨E q c j, ?_⟩)
    change dD q (E q c j) = E (q + 1) z.1 j
    exact (hE q c j).symm.trans (congrArg (fun t => E (q + 1) t j) hc)
  · intro w hw
    rw [Submodule.mem_pi] at hw
    have hw' : ∀ j, ∃ c, dD q c = ((w j : LinearMap.ker (dD (q + 1))) : D (q + 1)) := fun j =>
      LinearMap.mem_range.mp (Submodule.mem_comap.mp (hw j (Set.mem_univ j)))
    choose c hc using hw'
    refine ⟨(kerEquiv dC dD E hE (q + 1)).symm w,
      Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨(E q).symm c, ?_⟩),
      LinearEquiv.apply_symm_apply _ _⟩
    rw [dC_symm dC dD E hE]
    change (E (q + 1)).symm (fun j => dD q (c j)) = (E (q + 1)).symm (fun j => (w j).1)
    congr 1
    funext j
    exact hc j

/-- Cohomology in positive degree of a complex that is degreewise an `m`-fold power is the
`m`-fold power of the cohomology. -/
def cohomEquiv (q : ℕ) :
    (LinearMap.ker (dC (q + 1)) ⧸
        (LinearMap.range (dC q)).comap (LinearMap.ker (dC (q + 1))).subtype) ≃ₗ[k]
      (Fin m → LinearMap.ker (dD (q + 1)) ⧸
        (LinearMap.range (dD q)).comap (LinearMap.ker (dD (q + 1))).subtype) :=
  (Submodule.Quotient.equiv _ _ (kerEquiv dC dD E hE (q + 1)) (map_kerEquiv dC dD E hE q)).trans
    (Submodule.quotientPi _)

end Complex

/-- The dimension of an `m`-fold power. -/
theorem finrank_fin_pi {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (m : ℕ) : finrank k (Fin m → V) = m * finrank k V := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Evaluation of morphisms of modules on a fixed section, as an additive map. -/
def evalSection {X : Scheme.{u}} {M M' : X.Modules} (U : X.Opens) (y : Γ(M, U)) :
    (M ⟶ M') →+ Γ(M', U) where
  toFun φ := φ.app U y
  map_zero' := rfl
  map_add' _ _ := rfl

section Sections

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (N : X.Modules) (m : ℕ)

/-- A section of the biproduct is the sum of the inclusions of its components. -/
theorem section_total (U : X.Opens) (x : Γ(⨁ fun _ : Fin m => N, U)) :
    ∑ j, (biproduct.ι (fun _ : Fin m => N) j).app U
      ((biproduct.π (fun _ : Fin m => N) j).app U x) = x := by
  have h := map_sum (evalSection (M' := ⨁ fun _ : Fin m => N) U x)
    (fun j => biproduct.π (fun _ : Fin m => N) j ≫ biproduct.ι (fun _ : Fin m => N) j)
    Finset.univ
  rw [biproduct.total] at h
  exact h.symm

/-- The components of a sum of included sections. -/
theorem section_proj_sum (U : X.Opens) (w : Fin m → Γ(N, U)) (j' : Fin m) :
    (biproduct.π (fun _ : Fin m => N) j').app U
      (∑ j, (biproduct.ι (fun _ : Fin m => N) j).app U (w j)) = w j' := by
  rw [map_sum, Finset.sum_eq_single j']
  · exact congrArg (fun φ => evalSection U (w j') φ)
      (biproduct.ι_π_self (fun _ : Fin m => N) j')
  · intro j _ hj
    exact (congrArg (fun φ => evalSection U (w j) φ)
      (biproduct.ι_π_ne (fun _ : Fin m => N) hj)).trans (map_zero _)
  · intro h
    exact absurd (Finset.mem_univ j') h


/-- Sections of the biproduct of `m` copies of `N` over an open are `m`-tuples of sections. -/
def sectionEquiv (U : X.Opens) :
    (toOModulePresheaf f (⨁ fun _ : Fin m => N)).obj U ≃ₗ[k]
      (Fin m → (toOModulePresheaf f N).obj U) where
  toFun x j := (toOModulePresheafHom f (biproduct.π (fun _ : Fin m => N) j)).app U x
  map_add' x y := funext fun j => map_add _ x y
  map_smul' a x := funext fun j => map_smul _ a x
  invFun w := ∑ j, (toOModulePresheafHom f (biproduct.ι (fun _ : Fin m => N) j)).app U (w j)
  left_inv x := section_total N m U x
  right_inv w := funext fun j' => section_proj_sum N m U w j'

/-- Čech cochains of the biproduct of `m` copies of `N` are `m`-tuples of cochains of `N`. -/
def cochainEquiv (K : X.OrderedAffineCover) (q : ℕ) :
    (toOModulePresheaf f (⨁ fun _ : Fin m => N)).cochain K q ≃ₗ[k]
      (Fin m → (toOModulePresheaf f N).cochain K q) where
  toFun c j s := sectionEquiv f N m (K.inter s) (c s) j
  map_add' c c' := by
    funext j s
    exact congrFun (map_add (sectionEquiv f N m (K.inter s)) (c s) (c' s)) j
  map_smul' a c := by
    funext j s
    exact congrFun (map_smul (sectionEquiv f N m (K.inter s)) a (c s)) j
  invFun c' s := (sectionEquiv f N m (K.inter s)).symm (fun j => c' j s)
  left_inv c := by
    funext s
    exact (sectionEquiv f N m (K.inter s)).symm_apply_apply (c s)
  right_inv c' := by
    funext j s
    exact congrFun ((sectionEquiv f N m (K.inter s)).apply_symm_apply (fun j => c' j s)) j

/-- The cochain identification commutes with the Čech differential. -/
theorem cochainEquiv_d (K : X.OrderedAffineCover) (q : ℕ)
    (c : (toOModulePresheaf f (⨁ fun _ : Fin m => N)).cochain K q) (j : Fin m) :
    cochainEquiv f N m K (q + 1) ((toOModulePresheaf f (⨁ fun _ : Fin m => N)).d K q c) j =
      (toOModulePresheaf f N).d K q (cochainEquiv f N m K q c j) := by
  funext s
  change (toOModulePresheafHom f (biproduct.π (fun _ : Fin m => N) j)).app (K.inter s)
      ((toOModulePresheaf f (⨁ fun _ : Fin m => N)).d K q c s) =
    (toOModulePresheaf f N).d K q (cochainEquiv f N m K q c j) s
  rw [OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, OModulePresheaf.Hom.naturality_apply]
  rfl

end Sections

/-- The Euler value of the biproduct of `m` copies of a module is `m` times its Euler value.
Source: Hartshorne, Algebraic Geometry (1977), Chapter III, §4 (the Čech complex of a finite direct
sum is the direct sum of the Čech complexes), citation not checked against the text. -/
theorem orderedCechEulerBiproductPower_of_cochains : OrderedCechEulerBiproductPower.{u} := by
  intro k _ X f N K m χ hχ
  obtain ⟨h0, hs, Nt, ht, hv⟩ := hχ
  let e0 := kerEquiv ((toOModulePresheaf f (⨁ fun _ : Fin m => N)).d K)
    ((toOModulePresheaf f N).d K) (cochainEquiv f N m K) (cochainEquiv_d f N m K) 0
  let eS := fun q => cohomEquiv ((toOModulePresheaf f (⨁ fun _ : Fin m => N)).d K)
    ((toOModulePresheaf f N).d K) (cochainEquiv f N m K) (cochainEquiv_d f N m K) q
  haveI := h0
  have hfin0 : finrank k ((toOModulePresheaf f (⨁ fun _ : Fin m => N)).H0 K) =
      m * finrank k ((toOModulePresheaf f N).H0 K) :=
    (LinearEquiv.finrank_eq e0).trans (finrank_fin_pi m)
  have hfinS : ∀ q, finrank k ((toOModulePresheaf f (⨁ fun _ : Fin m => N)).HSucc K q) =
      m * finrank k ((toOModulePresheaf f N).HSucc K q) := fun q => by
    haveI := hs q
    exact (LinearEquiv.finrank_eq (eS q)).trans (finrank_fin_pi m)
  refine ⟨Module.Finite.equiv e0.symm, fun q => ?_, Nt, fun q hq => ?_, ?_⟩
  · haveI := hs q
    exact Module.Finite.equiv (eS q).symm
  · haveI := ht q hq
    exact (eS q).toEquiv.subsingleton
  · have hsum : ∑ q ∈ Finset.range Nt, (-1 : ℤ) ^ (q + 1) *
          (finrank k ((toOModulePresheaf f (⨁ fun _ : Fin m => N)).HSucc K q) : ℤ) =
        (m : ℤ) * ∑ q ∈ Finset.range Nt, (-1 : ℤ) ^ (q + 1) *
          (finrank k ((toOModulePresheaf f N).HSucc K q) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hfinS q, Nat.cast_mul]
      ring
    rw [hv, hfin0, hsum, Nat.cast_mul]
    ring

#print axioms cohomEquiv
#print axioms sectionEquiv
#print axioms orderedCechEulerBiproductPower_of_cochains

end HodgeLean.Foundations.Library.BaseChange.CechEulerBiproduct
