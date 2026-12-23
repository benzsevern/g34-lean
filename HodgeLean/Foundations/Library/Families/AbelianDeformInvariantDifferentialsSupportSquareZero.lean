module

public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The inclusion `k ⊕ N → A ⊕ N` of square-zero extensions

Support for the bijectivity step of the affine trivialization of Kähler
differentials. For a `k`-algebra `A` and an `A`-module `N`, the square-zero
extension `k ⊕ N` maps to `A ⊕ N`; the map is injective when `k` is a field
and `A` is nonzero, and a `k`-algebra map into `A ⊕ N` whose reduction factors
through `k` factors through `k ⊕ N`. The opposite actions are binders, so a
caller supplies them (for instance through `Module.compHom` along
`RingEquiv.toOpposite`).
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero

universe u

variable {k A N : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup N]
  [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
  [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [SMulCommClass A Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]

/-- The inclusion of `N` into `A ⊕ N` as a `k`-linear map.
Source: Mathlib `TrivSqZeroExt.inr` (the second-factor inclusion of the trivial
square-zero extension). -/
noncomputable def inrLin : N →ₗ[k] TrivSqZeroExt A N where
  toFun := TrivSqZeroExt.inr
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- The inclusion `k ⊕ N → A ⊕ N` of trivial square-zero extensions, the
structure map on the first factor and the identity on `N`.
Source: Mathlib `TrivSqZeroExt.lift` (the universal property of the trivial
square-zero extension). -/
noncomputable def baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N :=
  TrivSqZeroExt.lift (Algebra.ofId k (TrivSqZeroExt A N)) inrLin
    (fun x y => by ext <;> simp [inrLin])
    (fun r x => by ext <;> simp [inrLin, TrivSqZeroExt.algebraMap_eq_inl'])
    (fun r x => by ext <;> simp [inrLin, TrivSqZeroExt.algebraMap_eq_inl'])

private theorem fst_baseIncl (x : TrivSqZeroExt k N) :
    (baseIncl x : TrivSqZeroExt A N).fst = algebraMap k A x.fst := by
  simp [baseIncl, TrivSqZeroExt.lift_def, inrLin, TrivSqZeroExt.algebraMap_eq_inl']

private theorem snd_baseIncl (x : TrivSqZeroExt k N) :
    (baseIncl x : TrivSqZeroExt A N).snd = x.snd := by
  simp [baseIncl, TrivSqZeroExt.lift_def, inrLin, TrivSqZeroExt.algebraMap_eq_inl']

/-- Over a field, the inclusion `k ⊕ N → A ⊕ N` is injective for nonzero `A`. -/
private theorem baseIncl_injective {k : Type u} [Field k] [Algebra k A] [Module k N]
    [Module kᵐᵒᵖ N] [IsCentralScalar k N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
    [Nontrivial A] :
    Function.Injective (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N) := by
  intro x y h
  refine TrivSqZeroExt.ext ?_ ?_
  · apply (algebraMap k A).injective
    rw [← fst_baseIncl, ← fst_baseIncl, h]
  · rw [← snd_baseIncl (A := A), ← snd_baseIncl (A := A) y, h]

/-- A `k`-algebra map into `A ⊕ N` whose reduction factors through `k`
factors through the inclusion `k ⊕ N → A ⊕ N`. -/
private theorem exists_baseIncl_comp {R : Type u} [CommRing R] [Algebra k R]
    (φ : R →ₐ[k] TrivSqZeroExt A N) (ev : R →ₐ[k] k)
    (h : ∀ r, (φ r).fst = algebraMap k A (ev r)) :
    ∃ φ' : R →ₐ[k] TrivSqZeroExt k N, baseIncl.comp φ' = φ := by
  let φ' : R →ₐ[k] TrivSqZeroExt k N :=
    { toFun := fun r => show TrivSqZeroExt k N from (ev r, (φ r).snd)
      map_one' := TrivSqZeroExt.ext (map_one ev) (by
        change (φ 1).snd = 0
        rw [map_one]
        rfl)
      map_mul' := fun r s => TrivSqZeroExt.ext (map_mul ev r s) (by
        change (φ (r * s)).snd = ev r • (φ s).snd + MulOpposite.op (ev s) • (φ r).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, h r, h s, algebraMap_smul, op_smul_eq_smul,
          op_smul_eq_smul, algebraMap_smul])
      map_zero' := TrivSqZeroExt.ext (map_zero ev) (by
        change (φ 0).snd = 0
        rw [map_zero]
        rfl)
      map_add' := fun r s => TrivSqZeroExt.ext (map_add ev r s) (by
        change (φ (r + s)).snd = (φ r).snd + (φ s).snd
        rw [map_add]
        rfl)
      commutes' := fun c => TrivSqZeroExt.ext (ev.commutes c) (by
        change (φ (algebraMap k R c)).snd = 0
        rw [φ.commutes]
        simp [TrivSqZeroExt.algebraMap_eq_inl']) }
  refine ⟨φ', AlgHom.ext fun r => TrivSqZeroExt.ext ?_ ?_⟩
  · rw [AlgHom.comp_apply, fst_baseIncl]
    exact (h r).symm
  · rw [AlgHom.comp_apply, snd_baseIncl]
    rfl

section Instances

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

/-- The opposite action of a commutative ring on a module, through the ring itself. -/
private noncomputable abbrev opModule : Module Rᵐᵒᵖ M :=
  Module.compHom M (RingEquiv.toOpposite R).symm.toRingHom

private theorem isCentralScalar_opModule :
    letI := opModule R M
    IsCentralScalar R M := by
  let _ := opModule R M
  exact ⟨fun _ _ => rfl⟩

private theorem smulCommClass_opModule :
    letI := opModule R M
    SMulCommClass R Rᵐᵒᵖ M := by
  let _ := opModule R M
  exact ⟨fun a b n => smul_comm a (MulOpposite.unop b) n⟩

private theorem isScalarTower_opModule {S : Type u} [CommRing S] [Algebra S R] [Module S M]
    [IsScalarTower S R M] :
    letI := opModule R M
    IsScalarTower S Rᵐᵒᵖ M := by
  let _ := opModule R M
  exact ⟨fun c b n => smul_assoc c (MulOpposite.unop b) n⟩

/-- With the opposite actions through the rings themselves, the inclusion
`k ⊕ N → A ⊕ N` is defined and injective for every `A`-module `N`. -/
private theorem baseIncl_injective_of_module {k A N : Type u} [Field k] [CommRing A]
    [Algebra k A] [Nontrivial A] [AddCommGroup N] [Module A N] [Module k N]
    [IsScalarTower k A N] :
    letI := opModule A N
    letI := opModule k N
    haveI := isCentralScalar_opModule A N
    haveI := isCentralScalar_opModule k N
    haveI := smulCommClass_opModule A N
    haveI := isScalarTower_opModule (S := k) A N
    Function.Injective (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N) := by
  let _ := opModule A N
  let _ := opModule k N
  have := isCentralScalar_opModule A N
  have := isCentralScalar_opModule k N
  have := smulCommClass_opModule A N
  have := isScalarTower_opModule (S := k) A N
  exact baseIncl_injective

end Instances

#print axioms baseIncl_injective
#print axioms baseIncl_injective_of_module
#print axioms exists_baseIncl_comp

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
