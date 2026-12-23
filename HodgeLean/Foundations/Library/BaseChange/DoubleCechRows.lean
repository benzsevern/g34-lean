module

public import HodgeLean.Foundations.Library.BaseChange.CechOpenGluing

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (M : X.Modules)
    (K L : X.OrderedAffineCover)

/-- The double Čech terms consist of sections on the actual pairwise
intersections of ordered simplices of the two covers. -/
abbrev doubleCech (a b : ℕ) :=
  ∀ s : K.Idx a, (toOModulePresheaf f M).cochainOn L (K.inter s) b

/-- The vertical differential retains the original restriction maps. -/
def doubleCechVertical (a b : ℕ) :
    doubleCech f M K L a b →ₗ[R] doubleCech f M K L a (b + 1) :=
  LinearMap.pi fun s =>
    ((toOModulePresheaf f M).dOn L (K.inter s) b).comp (LinearMap.proj s)

/-- The horizontal differential restricts along faces of the first cover. -/
def doubleCechHorizontal (a b : ℕ) :
    doubleCech f M K L a b →ₗ[R] doubleCech f M K L (a + 1) b :=
  { toFun := fun c s t => ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (toOModulePresheaf f M).res
        (inf_le_inf_right (L.inter t) (K.inter_le_inter_face s j)) (c (K.face s j) t)
    map_add' := by
      intro c d
      funext s t
      simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r c
      funext s t
      simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [LinearMap.map_smul]
      exact smul_comm ((-1 : ℤ) ^ (j : ℕ)) r _ }

/-- Restriction to the second cover augments each row of the double complex. -/
def doubleCechAugment (a : ℕ) :
    (toOModulePresheaf f M).cochain K a →ₗ[R] doubleCech f M K L a 0 :=
  LinearMap.pi fun s => LinearMap.pi fun _ =>
    ((toOModulePresheaf f M).res inf_le_left).comp (LinearMap.proj s)

/-- Sheaf gluing gives the exact augmented degree-zero row, on the original
intersections and with the original restriction augmentation.
Source: Hartshorne, Algebraic Geometry, II.1 and III.4.5. -/
theorem doubleCech_row_initial (a : ℕ)
    (c : doubleCech f M K L a 0)
    (hc : doubleCechVertical f M K L a 0 c = 0) :
    ∃! x : (toOModulePresheaf f M).cochain K a,
      doubleCechAugment f M K L a x = c := by
  let E (s : K.Idx a) := openSectionsEquivH0 f M L (K.inter s)
  have hz (s : K.Idx a) :
      c s ∈ LinearMap.ker ((toOModulePresheaf f M).dOn L (K.inter s) 0) := by
    exact congrFun hc s
  let z (s : K.Idx a) : ((toOModulePresheaf f M).onOpen (K.inter s)).H0 L :=
    ⟨c s, hz s⟩
  refine ⟨fun s => (E s).symm (z s), ?_, ?_⟩
  · funext s t
    exact congrFun (congrArg Subtype.val ((E s).apply_symm_apply (z s))) t
  · intro y hy
    funext s
    apply (E s).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact congrFun hy s

/-- Positive rows of the double Čech complex are exact by affine
acyclicity on the original first-cover intersections.
Source: Hartshorne, Algebraic Geometry, III.3.5 and III.4.5. -/
theorem doubleCech_row_positive [IsSeparated f] [M.IsQuasicoherent]
    (a b : ℕ) (z : doubleCech f M K L a (b + 1))
    (hz : doubleCechVertical f M K L a (b + 1) z = 0) :
    ∃ c : doubleCech f M K L a b,
      doubleCechVertical f M K L a b c = z := by
  have h (s : K.Idx a) : ∃ c : (toOModulePresheaf f M).cochainOn L (K.inter s) b,
      (toOModulePresheaf f M).dOn L (K.inter s) b c = z s :=
    affineOpen_cocycle_is_boundary f M L (K.inter s)
      (K.affineInter f s).property b (z s) (congrFun hz s)
  choose c hc using h
  exact ⟨c, funext hc⟩

#print axioms doubleCech_row_initial
#print axioms doubleCech_row_positive
end AlgebraicGeometry.Scheme.Modules
