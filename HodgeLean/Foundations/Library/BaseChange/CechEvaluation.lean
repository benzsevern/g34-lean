module

public import HodgeLean.Foundations.Library.BaseChange.CechFiniteIndices

@[expose] public section

/-! # Evaluating finite ordered Čech cochains on a common open subset -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.OModulePresheaf
open HodgeLean.Foundations.Library.Hilbert
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (F : OModulePresheaf f)
    (K : X.OrderedAffineCover) (W V : X.Opens)

theorem res_cochainOn_at_eq {q : ℕ} {s t : K.Idx q} (h : s = t)
    (c : F.cochainOn K W q) (hs : V ≤ W ⊓ K.inter s) (ht : V ≤ W ⊓ K.inter t) :
    F.res hs (c s) = F.res ht (c t) := by
  subst t
  rfl

/-- Restrict one finite-set component to a common smaller open subset. -/
def evalOn {q : ℕ} (S : Finset K.ι) (hS : S.card = q + 1)
    (hW : V ≤ W) (hV : ∀ j ∈ S, V ≤ K.U j) :
    F.cochainOn K W q →ₗ[R] F.obj V :=
  (F.res (le_inf hW (le_iInf fun j => hV _
    (Finset.orderEmbOfFin_mem S hS j)))).comp (LinearMap.proj (K.indexOfSet S hS))

theorem evalOn_indexSet {q : ℕ} (s : K.Idx q)
    (hW : V ≤ W) (hV : ∀ j ∈ K.indexSet s, V ≤ K.U j)
    (c : F.cochainOn K W q) :
    F.evalOn K W V (K.indexSet s) (K.card_indexSet s) hW hV c =
      F.res (le_inf hW (le_iInf fun j =>
        hV _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) (c s) := by
  exact F.res_cochainOn_at_eq K W V (K.indexOfSet_indexSet s) c _ _

theorem res_evalOn {q : ℕ} (S : Finset K.ι) (hS : S.card = q + 1)
    (hW : V ≤ W) (hV : ∀ j ∈ S, V ≤ K.U j) {T : X.Opens} (hT : T ≤ V)
    (c : F.cochainOn K W q) :
    F.res hT (F.evalOn K W V S hS hW hV c) =
      F.evalOn K W T S hS (hT.trans hW) (fun j hj => hT.trans (hV j hj)) c := by
  exact F.res_res _ _ _

theorem evalOn_congr {q : ℕ} (S T : Finset K.ι)
    (hS : S.card = q + 1) (hT : T.card = q + 1)
    (hW : V ≤ W) (hV : ∀ j ∈ S, V ≤ K.U j) (hV' : ∀ j ∈ T, V ≤ K.U j)
    (h : S = T) (c : F.cochainOn K W q) :
    F.evalOn K W V S hS hW hV c = F.evalOn K W V T hT hW hV' c := by
  subst T
  rfl

/-- Evaluation of the differential is the original signed sum of
evaluated faces, with all restrictions landing in the same section module. -/
theorem evalOn_dOn {q : ℕ} (s : K.Idx (q + 1))
    (hW : V ≤ W) (hV : ∀ j ∈ K.indexSet s, V ≤ K.U j)
    (c : F.cochainOn K W q) :
    F.evalOn K W V (K.indexSet s) (K.card_indexSet s) hW hV (F.dOn K W q c) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        F.evalOn K W V (K.indexSet (K.face s j)) (K.card_indexSet _) hW
          (fun k hk => hV k (by
            rw [K.indexSet_face] at hk
            exact (Finset.mem_erase.mp hk).2)) c := by
  rw [F.evalOn_indexSet, F.dOn_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, F.evalOn_indexSet]
  exact congrArg (fun x => (-1 : ℤ) ^ (j : ℕ) • x) (F.res_res _ _ _)

/-- The finite-set Koszul differential with unit coefficients agrees with
the native differential when the face values are the original restrictions. -/
theorem evalOn_dOn_eq_koszul {q : ℕ} (s : K.Idx (q + 1))
    (hW : V ≤ W) (hV : ∀ j ∈ K.indexSet s, V ≤ K.U j)
    (c : F.cochainOn K W q) (m : Finset K.ι → F.obj V)
    (hm : ∀ j : Fin (q + 2), m (K.indexSet (K.face s j)) =
      F.evalOn K W V (K.indexSet (K.face s j)) (K.card_indexSet _) hW
        (fun k hk => hV k (by
          rw [K.indexSet_face] at hk
          exact (Finset.mem_erase.mp hk).2)) c) :
    F.evalOn K W V (K.indexSet s) (K.card_indexSet s) hW hV (F.dOn K W q c) =
      finiteCechKoszulD (fun _ => (1 : ℤ)) m (K.indexSet s) := by
  classical
  rw [F.evalOn_dOn, finiteCechKoszulD]
  change _ = ∑ j ∈ Finset.univ.image s.1, _
  rw [Finset.sum_image (by intro a _ b _ h; exact s.2.injective h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [K.indexSign, mul_one]
  exact congrArg (fun x => (-1 : ℤ) ^ (j : ℕ) • x)
    ((hm j).symm.trans (congrArg m (K.indexSet_face s j)))

#print axioms evalOn
#print axioms evalOn_indexSet
#print axioms res_evalOn
#print axioms evalOn_congr
#print axioms evalOn_dOn
#print axioms evalOn_dOn_eq_koszul
end AlgebraicGeometry.OModulePresheaf
