module

public import HodgeLean.Foundations.Algebraic.GrassmannianSheafMinor
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # Fibre ranks of maps of sheaves of modules -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Algebraic.ConstantRank

/-- Local trivializations of finite rank, with the rank allowed to vary.
Source: Stacks Project, Tag 01C5. -/
def FiniteLocallyFree {X : Scheme.{0}} (E : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (n : ℕ), x ∈ U ∧
    Nonempty (E.restrict U.ι ≅ SheafOfModules.free (Fin n))

example {X : Scheme.{0}} {E : X.Modules} {n : ℕ}
    (h : f5_IsLocallyFreeOfRank n E) : FiniteLocallyFree E := by
  intro x
  obtain ⟨U, hx, he⟩ := h x
  exact ⟨U, n, hx, he⟩

/-- The fibre map, expressed on global sections after pullback to the spectrum of the residue
field. The scalar ring on these sections is canonically isomorphic to the residue field.
Source: Stacks Project, Tag 01AJ (pullback of modules). -/
def fibreLinearMap {X : Scheme.{0}} {E F : X.Modules} (f : E ⟶ F) (x : X) :=
  (((Scheme.Modules.pullback (X.fromSpecResidueField x)).map f).val.app (Opposite.op ⊤)).hom

/-- The dimension of the image of the fibre map over the residue field.
Source: Stacks Project, §15.8, Tag 07Z6 (rank conditions by minors). -/
def fibreImageRank {X : Scheme.{0}} {E F : X.Modules} (f : E ⟶ F) (x : X) : ℕ :=
  Module.finrank (Γ(Spec (X.residueField x), ⊤)) (LinearMap.range (fibreLinearMap f x))

-- Evaluate the first projection at the closed point of Spec ℂ. The second
-- named generator is evaluated on the unit section of the pulled-back unit sheaf.
example :
    let X := Spec ↧ℂ
    let x : X := IsLocalRing.closedPoint ℂ
    let u := X.fromSpecResidueField x
    let G := Scheme.Modules.pullback u ⋙
      SheafOfModules.evaluation (Spec (X.residueField x)).ringCatSheaf (Opposite.op ⊤)
    let p : f5sheaf_free X (Fin 2) ⟶ f5sheaf_unit X := f5sheaf_freeProj 0
    let unitIso := (SheafOfModules.evaluation (Spec (X.residueField x)).ringCatSheaf
      (Opposite.op ⊤)).mapIso
        (asIso (SheafOfModules.pullbackObjUnitToUnit u.toRingCatSheafHom))
    let v := (G.map (f5sheaf_ιFree (1 : Fin 2))).hom (unitIso.inv (1 : Γ(Spec (X.residueField x), ⊤)))
    LinearMap.ker (fibreLinearMap p x) =
        Submodule.span Γ(Spec (X.residueField x), ⊤) {v} ∧ fibreImageRank p x = 1 := by
  dsimp only
  let X := Spec ↧ℂ
  let x : X := IsLocalRing.closedPoint ℂ
  let u := X.fromSpecResidueField x
  let Y := Spec (X.residueField x)
  let ev := SheafOfModules.forget Y.ringCatSheaf ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.obj (Opposite.op ⊤)
  letI : ev.Additive := by
    dsimp only [ev]
    infer_instance
  let G := Scheme.Modules.pullback u ⋙ ev
  letI : G.Additive := by
    constructor
    intro A B f g
    change ev.map ((Scheme.Modules.pullback u).map (f + g)) =
      ev.map ((Scheme.Modules.pullback u).map f) + ev.map ((Scheme.Modules.pullback u).map g)
    exact (congrArg ev.map ((Scheme.Modules.pullback u).map_add (f := f) (g := g))).trans
      (ev.map_add (f := (Scheme.Modules.pullback u).map f)
        (g := (Scheme.Modules.pullback u).map g))
  let R := Γ(Y, ⊤)
  let p (i : Fin 2) := (G.map (f5sheaf_freeProj (X := X) i)).hom
  let j (i : Fin 2) := (G.map (f5sheaf_ιFree (X := X) i)).hom
  let e := (ev.mapIso (asIso (SheafOfModules.pullbackObjUnitToUnit u.toRingCatSheafHom))).toLinearEquiv
  change LinearMap.ker (p 0) = Submodule.span R {j 1 (e.symm (1 : R))} ∧
    Module.finrank R (LinearMap.range (p 0)) = 1
  have h00 : (p 0).comp (j 0) = LinearMap.id := by
    have h := calc
      G.map (f5sheaf_ιFree (X := X) (0 : Fin 2)) ≫
          G.map (f5sheaf_freeProj (X := X) (0 : Fin 2)) = _ := (G.map_comp _ _).symm
      _ = G.map (𝟙 (f5sheaf_unit X)) := by rw [f5sheaf_ιFree_freeProj, if_pos rfl]
      _ = 𝟙 _ := G.map_id _
    exact congrArg (fun g => g.hom) h
  have h10 : (p 0).comp (j 1) = 0 := by
    have h := calc
      G.map (f5sheaf_ιFree (X := X) (1 : Fin 2)) ≫
          G.map (f5sheaf_freeProj (X := X) (0 : Fin 2)) = _ := (G.map_comp _ _).symm
      _ = G.map 0 := by rw [f5sheaf_ιFree_freeProj, if_neg (by decide : (1 : Fin 2) ≠ 0)]
      _ = 0 := G.map_zero _ _
    exact congrArg (fun g => g.hom) h
  have hsum : (j 0).comp (p 0) + (j 1).comp (p 1) = LinearMap.id := by
    have hs := f5sheaf_sum_freeProj (X := X) (κ := Fin 2)
    rw [Fin.sum_univ_two] at hs
    have h := congrArg G.map hs
    rw [G.map_add, G.map_comp, G.map_comp, G.map_id] at h
    exact congrArg (fun g => g.hom) h
  constructor
  · apply le_antisymm
    · intro z hz
      have hz0 : p 0 z = 0 := hz
      have hzsum := LinearMap.congr_fun hsum z
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz0,
        map_zero, zero_add] at hzsum
      let a : R := e (p 1 z)
      have hscalar : a • e.symm (1 : R) = p 1 z := by
        apply e.injective
        have h := e.map_smul a (e.symm (1 : R))
        rw [e.apply_symm_apply (1 : R)] at h
        exact h.trans (mul_one a)
      have hz' : z = a • j 1 (e.symm (1 : R)) :=
        hzsum.symm.trans ((congrArg (j 1) hscalar.symm).trans ((j 1).map_smul a _))
      rw [hz']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · apply Submodule.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact LinearMap.congr_fun h10 (e.symm (1 : R))
  · have hsurj : Function.Surjective (p 0) := fun z =>
      ⟨j 0 z, LinearMap.congr_fun h00 z⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    calc
      _ = Module.finrank R R := e.finrank_eq
      _ = 1 := CommSemiring.finrank_self R

end HodgeLean.Foundations.Algebraic.ConstantRank
