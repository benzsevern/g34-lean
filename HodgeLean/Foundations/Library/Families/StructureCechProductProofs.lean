module

public import HodgeLean.Foundations.Library.Families.StructureCechProductDefs
import HodgeLean.Foundations.Library.Families.StructureCechProductSteps
import all HodgeLean.Foundations.Library.Families.StructureCechProductCover
import HodgeLean.Foundations.Library.BaseChange.AffineCechAcyclicity
import HodgeLean.Foundations.Library.BaseChange.OrderedEdges
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneExtension
import all HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Cech
import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CechVanishingCriteria.OnABasisDegreeOne

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TopologicalSpace
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProduct

open WeilModuliSmallLiftAxisH1
open WeilModuliSmallLiftRosatiRigid (OneCochain restrictSection pullbackOneCochain)
open WeilModuliSmallLiftAxisH1.WeilModuliSmallLiftAxisH1Cech
  (localFamily restrict_comp restrict_refl cochainSheaf cocycleSheaf augmentation boundary
    cechSequence shortExact_cechSequence globalCocycle compare compare_eq_zero compare_pullback
    inverseFamily restrict_app)

private abbrev refineLocal {X : Scheme.{u}} {I J : Type u} {U : I → X.Opens}
    {V : J → X.Opens} {index : J → I} (h : ∀ a, V a ≤ U (index a))
    (W : X.Opens) (a : J) : localFamily V W a ≤ localFamily U W (index a) :=
  inf_le_inf_left W (h a)

private noncomputable def refineSequence {X : Scheme.{u}} {I J : Type u}
    {U : I → X.Opens} {V : J → X.Opens} (index : J → I) (h : ∀ a, V a ≤ U (index a)) :
    cechSequence U ⟶ cechSequence V where
  τ₁ := 𝟙 _
  τ₂ :=
    ⟨{ app := fun W => AddCommGrpCat.ofHom
          { toFun := fun s a => restrictSection (refineLocal h W.unop a) (s (index a))
            map_zero' := funext fun _ => map_zero _
            map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
       naturality := by
         intro W T f
         apply AddCommGrpCat.ext
         intro s
         funext a
         exact (restrict_comp _ _ (s (index a))).trans (restrict_comp _ _ (s (index a))).symm }⟩
  τ₃ :=
    ⟨{ app := fun W => AddCommGrpCat.ofHom
          { toFun := fun z => ⟨fun a b =>
                restrictSection (inf_le_inf (refineLocal h W.unop a) (refineLocal h W.unop b))
                  (z.1 (index a) (index b)), by
                intro a b c
                let inc :
                    localFamily V W.unop a ⊓ localFamily V W.unop b ⊓ localFamily V W.unop c ≤
                      localFamily U W.unop (index a) ⊓ localFamily U W.unop (index b) ⊓
                        localFamily U W.unop (index c) :=
                  inf_le_inf (inf_le_inf (refineLocal h W.unop a) (refineLocal h W.unop b))
                    (refineLocal h W.unop c)
                have e := congrArg (restrictSection inc) (z.2 (index a) (index b) (index c))
                simpa only [map_add, restrict_comp] using e⟩
            map_zero' := Subtype.ext (funext fun a => funext fun b => map_zero _)
            map_add' := fun _ _ => Subtype.ext (funext fun a => funext fun b => map_add _ _ _) }
       naturality := by
         intro W T f
         apply AddCommGrpCat.ext
         intro z
         apply Subtype.ext
         funext a b
         exact (restrict_comp _ _ (z.1 (index a) (index b))).trans
           (restrict_comp _ _ (z.1 (index a) (index b))).symm }⟩
  comm₁₂ := by
    change (𝟙 (structureAdditiveSheaf X)) ≫ augmentation V = augmentation U ≫ _
    rw [Category.id_comp]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply AddCommGrpCat.ext
    intro s
    funext a
    exact (restrict_comp _ _ s).symm
  comm₂₃ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    funext a b
    change restrictSection _ (restrictSection _ (s (index b))) -
        restrictSection _ (restrictSection _ (s (index a))) =
      restrictSection _ (restrictSection _ (s (index b)) - restrictSection _ (s (index a)))
    simp only [map_sub, restrict_comp]

private theorem compare_refinement {X : Scheme.{u}} {I J : Type u}
    {U : I → X.Opens} {V : J → X.Opens} (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (index : J → I) (h : ∀ a, V a ≤ U (index a))
    (z : structureCechCocycles U) (t : structureCechCocycles V)
    (ht : ∀ a b, t.1 a b = restrictSection (inf_le_inf (h a) (h b)) (z.1 (index a) (index b))) :
    compare V hV t = compare U hU z := by
  let m := refineSequence index h
  have e : m.τ₃.hom.app (op ⊤) (globalCocycle U z) = globalCocycle V t := by
    apply Subtype.ext
    funext a b
    change restrictSection _ (restrictSection _ (z.1 (index a) (index b))) =
      restrictSection _ (t.1 a b)
    rw [ht a b, restrict_comp, restrict_comp]
  have n := Sheaf.H.δ_naturality 0 1 rfl (shortExact_cechSequence U hU)
    (shortExact_cechSequence V hV) m
    ((Sheaf.H.equiv₀ (cocycleSheaf U) isTerminalTop).symm (globalCocycle U z))
  have en := Sheaf.H.equiv₀_symm_naturality isTerminalTop m.τ₃ (globalCocycle U z)
  rw [e] at en
  exact (congrArg (Sheaf.H.δ (shortExact_cechSequence V hV) 0 1 rfl) en.symm).trans
    (n.trans (Sheaf.H.map_id_apply _))

private theorem compare_refinedPullback {X Y : Scheme.{u}} (g : Y ⟶ X)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover)
    (index : L.ι → K.ι) (h : ∀ a, L.U a ≤ g ⁻¹ᵁ K.U (index a))
    (z : structureCechCocycles K.U)
    (hz : IsStructureCechCocycle L.U (refinedPullbackOneCochain g K L index h z.1)) :
    compare L.U L.iSup_eq_top ⟨_, hz⟩ =
      structureH1Pullback g (compare K.U K.iSup_eq_top z) := by
  have hV : iSup (inverseFamily g K.U) = ⊤ := by
    change (⨆ a, g ⁻¹ᵁ K.U a) = ⊤
    rw [← Scheme.Hom.preimage_iSup, K.iSup_eq_top]
    rfl
  have hPull : IsStructureCechCocycle (inverseFamily g K.U) (pullbackOneCochain g z.1) := by
    intro a b c
    let U := K.U
    let T := U a ⊓ U b ⊓ U c
    have hab := restrict_app g (V := T) inf_le_left (z.1 a b)
    have hbc := restrict_app g (V := T)
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (z.1 b c)
    have hac := restrict_app g (V := T)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (z.1 a c)
    exact (congrArg₂ (· + ·) hab hbc).trans
      (((map_add (g.app T).hom _ _).symm.trans (congrArg (g.app T).hom (z.2 a b c))).trans hac.symm)
  let t : structureCechCocycles (inverseFamily g K.U) := ⟨_, hPull⟩
  exact (compare_refinement hV L.iSup_eq_top index h t ⟨_, hz⟩ (fun _ _ => rfl)).trans
    (compare_pullback g K.U K.iSup_eq_top hV z hPull)

private theorem globalCocycle_surjective {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) :
    Function.Surjective (globalCocycle U) := by
  intro t
  have inc (a : I) : U a ≤ localFamily U ⊤ a := le_inf le_top le_rfl
  let z : OneCochain U :=
    fun a b => restrictSection (inf_le_inf (inc a) (inc b)) (t.1 a b)
  have hz : IsStructureCechCocycle U z := by
    intro a b c
    have e := congrArg (restrictSection (inf_le_inf (inf_le_inf (inc a) (inc b)) (inc c)))
      (t.2 a b c)
    simpa only [z, map_add, restrict_comp] using e
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  funext a b
  change restrictSection _ (restrictSection _ (t.1 a b)) = t.1 a b
  rw [restrict_comp, restrict_refl]

private theorem affineComparison_of_augmentation_zero
    (h : ∀ (X : Scheme.{u}) (K : X.OrderedAffineCover) (w : StructureH1 X),
      Sheaf.H.map (augmentation K.U) 1 w = 0) :
    StructureCechAffineH1Comparison.{u} := by
  refine ⟨fun _ K => compare K.U K.iSup_eq_top, ?_,
    fun _ K => compare_eq_zero K.U K.iSup_eq_top, ?_⟩
  · intro X K w
    let hS := shortExact_cechSequence K.U K.iSup_eq_top
    let e := Sheaf.H.equiv₀ (cocycleSheaf K.U) isTerminalTop
    obtain ⟨t, ht⟩ := Sheaf.H.longSequence_exact₁ hS w (h X K w) rfl
    obtain ⟨z, hz⟩ := globalCocycle_surjective K.U (e t)
    refine ⟨z, ?_⟩
    change Sheaf.H.δ hS 0 1 rfl (e.symm (globalCocycle K.U z)) = w
    have hsection : e.symm (globalCocycle K.U z) = t :=
      (congrArg e.symm hz).trans (e.symm_apply_apply t)
    exact (congrArg (Sheaf.H.δ hS 0 1 rfl) hsection).trans ht
  · intro X Y g K L index h z hz
    exact compare_refinedPullback g K L index h z hz

#print axioms refineLocal
#print axioms refineSequence
#print axioms compare_refinement
#print axioms compare_refinedPullback
#print axioms globalCocycle_surjective
#print axioms affineComparison_of_augmentation_zero

private theorem extendOrderedBoundary {X : Scheme.{u}} (K : X.OrderedAffineCover)
    {z : OneCochain K.U} (hz : IsStructureCechCocycle K.U z)
    (b : ∀ a, Γ(X, K.U a))
    (hb : ∀ a c : K.ι, a < c →
      z a c = restrictSection inf_le_right (b c) - restrictSection inf_le_left (b a)) :
    IsStructureCechCoboundary K.U z := by
  have hdiag (a : K.ι) : z a a = 0 := by
    let h : K.U a ⊓ K.U a ≤ K.U a ⊓ K.U a ⊓ K.U a := le_inf le_rfl inf_le_left
    have e := congrArg (restrictSection h) (hz a a a)
    have e' : z a a + z a a = z a a := by
      simpa only [map_add, restrict_comp, restrict_refl] using e
    exact add_left_cancel (e'.trans (add_zero _).symm)
  refine ⟨b, fun a c => ?_⟩
  rcases lt_trichotomy a c with hac | rfl | hca
  · exact hb a c hac
  · rw [hdiag, sub_self]
  · let hswap : K.U a ⊓ K.U c ≤ K.U c ⊓ K.U a := le_inf inf_le_right inf_le_left
    have hc : z a c + restrictSection hswap (z c a) = 0 := by
      let h : K.U a ⊓ K.U c ≤ K.U a ⊓ K.U c ⊓ K.U a := le_inf le_rfl inf_le_left
      have e := congrArg (restrictSection h) (hz a c a)
      simpa only [map_add, restrict_comp, restrict_refl, hdiag, map_zero] using e
    have hs := congrArg (restrictSection hswap) (hb c a hca)
    rw [map_sub, restrict_comp, restrict_comp] at hs
    rw [hs] at hc
    calc
      z a c = z a c + (restrictSection inf_le_left (b a) - restrictSection inf_le_right (b c)) +
          (restrictSection inf_le_right (b c) - restrictSection inf_le_left (b a)) := by abel
      _ = _ := by rw [hc, zero_add]

private noncomputable def orderedStructureOne {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (K : X.OrderedAffineCover) (z : OneCochain K.U) :
    (OModulePresheaf.unit f).cochain K 1 :=
  fun s => restrictSection (le_inf (K.inter_le s 0) (K.inter_le s 1)) (z (s.1 0) (s.1 1))

private theorem orderedStructureOne_closed {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (K : X.OrderedAffineCover) {z : OneCochain K.U}
    (hz : IsStructureCechCocycle K.U z) :
    (OModulePresheaf.unit f).d K 1 (orderedStructureOne f K z) = 0 := by
  funext s
  let a := s.1 0
  let b := s.1 1
  let c := s.1 2
  let h : K.inter s ≤ K.U a ⊓ K.U b ⊓ K.U c :=
    le_inf (le_inf (K.inter_le s 0) (K.inter_le s 1)) (K.inter_le s 2)
  have e := congrArg (restrictSection h) (hz a b c)
  rw [map_add, restrict_comp, restrict_comp, restrict_comp] at e
  rw [OModulePresheaf.d_apply, Fin.sum_univ_three]
  have hsign : (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) = 1 := by decide
  simp only [hsign, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul, Pi.zero_apply]
  let hbc : K.inter (K.face s 0) ≤ K.U b ⊓ K.U c :=
    le_inf (K.inter_le (K.face s 0) 0) (K.inter_le (K.face s 0) 1)
  let hac : K.inter (K.face s 1) ≤ K.U a ⊓ K.U c :=
    le_inf (K.inter_le (K.face s 1) 0) (K.inter_le (K.face s 1) 1)
  let hab : K.inter (K.face s 2) ≤ K.U a ⊓ K.U b :=
    le_inf (K.inter_le (K.face s 2) 0) (K.inter_le (K.face s 2) 1)
  let bc := restrictSection ((K.inter_le_inter_face s 0).trans hbc) (z b c)
  let ac := restrictSection ((K.inter_le_inter_face s 1).trans hac) (z a c)
  let ab := restrictSection ((K.inter_le_inter_face s 2).trans hab) (z a b)
  have hsum : bc + -ac + ab = 0 := by
    have hcycle : ab + bc = ac := e
    rw [← hcycle]
    abel
  exact (congrArg₂ (· + ·)
    (congrArg₂ (fun x y : Γ(X, K.inter s) => x + -y)
      (restrict_comp (K.inter_le_inter_face s 0) hbc (z b c))
      (restrict_comp (K.inter_le_inter_face s 1) hac (z a c)))
    (restrict_comp (K.inter_le_inter_face s 2) hab (z a b))).trans hsum

private theorem structureBoundary_of_ordered {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (K : X.OrderedAffineCover) {z : OneCochain K.U}
    (hz : IsStructureCechCocycle K.U z)
    (b : (OModulePresheaf.unit f).cochain K 0)
    (hb : (OModulePresheaf.unit f).d K 0 b = orderedStructureOne f K z) :
    IsStructureCechCoboundary K.U z := by
  let F := OModulePresheaf.unit f
  apply extendOrderedBoundary K hz (F.cochainZeroEquiv K b)
  intro a c hac
  let s := K.edge a c hac
  let T := K.U a ⊓ K.U c
  let h : T ≤ K.inter s := le_of_eq (K.edge_inter a c hac).symm
  let h' : K.inter s ≤ T := le_of_eq (K.edge_inter a c hac)
  let r (j : Fin 2) := K.inter_le_inter_face s j
  have e := congrFun hb s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two] at e
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at e
  let v (j : Fin 2) : Γ(X, K.inter s) := restrictSection (r j) (b (K.face s j))
  have ev : v 0 + -v 1 = restrictSection h' (z a c) := e
  have he : restrictSection h (v 0) - restrictSection h (v 1) = z a c := by
    calc
      _ = restrictSection h (v 0 + -v 1) := by rw [map_add, map_neg, sub_eq_add_neg]
      _ = restrictSection h (restrictSection h' (z a c)) :=
        congrArg (restrictSection h) ev
      _ = _ := (restrict_comp h h' (z a c)).trans (restrict_refl (z a c))
  have hres (j : Fin 2) (i : K.ι) (hi : T ≤ K.U i) (hj : K.face s j = K.vertex i) :
      restrictSection h (v j) = restrictSection hi (F.cochainZeroEquiv K b i) := by
    let t : K.U i ≤ K.inter (K.vertex i) := (K.vertex_inter i).ge
    have evtx {s₀ s₁ : K.Idx 0} (e : s₀ = s₁)
        (h₀ : T ≤ K.inter s₀) (h₁ : T ≤ K.inter s₁) :
        restrictSection h₀ (b s₀) = restrictSection h₁ (b s₁) := by
      subst s₁
      rfl
    exact (restrict_comp h (r j) (b (K.face s j))).trans
      ((evtx hj _ _).trans (restrict_comp hi t (b (K.vertex i))).symm)
  exact he.symm.trans (congrArg₂ Sub.sub
    (hres 0 c inf_le_right (K.edge_face_zero a c hac))
    (hres 1 a inf_le_left (K.edge_face_one a c hac)))

private theorem structureCocycle_is_boundary_on_spec (R : Type u) [CommRing R]
    (K : (Spec (.of R)).OrderedAffineCover) {z : OneCochain K.U}
    (hz : IsStructureCechCocycle K.U z) :
    IsStructureCechCoboundary K.U z := by
  let X := Spec (CommRingCat.of R)
  let f := 𝟙 X
  letI := Scheme.Modules.isQuasicoherent_unit_module X
  let E := Scheme.Modules.unitCochainEquiv f K
  let c := orderedStructureOne f K z
  have hc : (Scheme.Modules.toOModulePresheaf f (𝟙_ X.Modules)).d K 1 (E 1 c) = 0 := by
    rw [← Scheme.Modules.unitCochainEquiv_d, orderedStructureOne_closed f K hz, map_zero]
  obtain ⟨b, hb⟩ := Scheme.Modules.affine_orderedCech_cocycle_is_boundary R
    (𝟙_ X.Modules) K 0 (E 1 c) hc
  apply structureBoundary_of_ordered f K hz ((E 0).symm b)
  apply (E 1).injective
  rw [Scheme.Modules.unitCochainEquiv_d, LinearEquiv.apply_symm_apply]
  exact hb

/-- A global section of the quotient lifts across an extension by the additive structure
sheaf of a spectrum. -/
private theorem lift_section_on_spec {R : Type u} [CommRing R]
    {B D : TopCat.Sheaf AddCommGrpCat.{u} (Spec (.of R) : TopCat)}
    {f : structureAdditiveSheaf (Spec (.of R)) ⟶ B} {g : B ⟶ D}
    (hzero : f ≫ g = 0) (hS : (ShortComplex.mk f g hzero).ShortExact)
    (s : D.obj.obj (op ⊤)) : ∃ b : B.obj.obj (op ⊤), g.hom.app (op ⊤) b = s := by
  classical
  let X := Spec (CommRingCat.of R)
  let res (F : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat)) {V U : X.Opens} (h : V ≤ U) :=
    F.obj.map (homOfLE h).op
  have res_res (F : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat)) {T V U : X.Opens}
      (h : T ≤ V) (k : V ≤ U) (v : F.obj.obj (op U)) :
      res F h (res F k v) = res F (h.trans k) v := by
    change (F.obj.map (homOfLE k).op ≫ F.obj.map (homOfLE h).op) v = _
    rw [← F.obj.map_comp] <;> rfl
  haveI : Epi g := hS.epi_g
  have hlocal := TopCat.Presheaf.isLocallySurjective_iff g.hom |>.mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi g).mpr inferInstance)
  have hlift (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∃ b : B.obj.obj (op U), g.hom.app (op U) b = res D le_top s := by
    obtain ⟨V, hV, ⟨b, hb⟩, hxV⟩ := hlocal ⊤ s x (by trivial)
    obtain ⟨U, hU, hxU, hUV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxV
    refine ⟨U, hU, hxU, res B hUV b, ?_⟩
    exact (g.hom.naturality_apply (homOfLE hUV).op b).trans
      ((congrArg (res D hUV) hb).trans (res_res D hUV hV s))
  choose U hU hxU b hb using hlift
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let e := Fintype.equivFin ↥t
  let K : X.OrderedAffineCover :=
    { ι := ↥t
      instFintype := inferInstance
      instLinearOrder := LinearOrder.lift' e e.injective
      U := fun i => U i.1
      isAffineOpen := fun i => hU i.1
      iSup_eq_top := top_unique fun x _ => by
        obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
        obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
        exact Opens.mem_iSup.mpr ⟨⟨y, hyt⟩, hxy⟩ }
  let v (i : K.ι) : B.obj.obj (op (K.U i)) := b i.1
  have hv (i : K.ι) : g.hom.app (op (K.U i)) (v i) = res D le_top s := hb i.1
  let diff (i j : K.ι) : B.obj.obj (op (K.U i ⊓ K.U j)) :=
    res B inf_le_right (v j) - res B inf_le_left (v i)
  let evaluationAt (W : X.Opens) :
      TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat) ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)
  have hdiff (i j : K.ι) : g.hom.app (op (K.U i ⊓ K.U j)) (diff i j) = 0 := by
    dsimp only [diff]
    rw [map_sub, sub_eq_zero]
    have eq (k : K.ι) (h : K.U i ⊓ K.U j ≤ K.U k) :
        g.hom.app _ (res B h (v k)) = res D le_top s :=
      (g.hom.naturality_apply (homOfLE h).op (v k)).trans
        ((congrArg (res D h) (hv k)).trans (res_res D h le_top s))
    exact (eq j inf_le_right).trans (eq i inf_le_left).symm
  have preimage (i j : K.ι) :
      ∃ z : Γ(X, K.U i ⊓ K.U j), f.hom.app (op (K.U i ⊓ K.U j)) z = diff i j :=
    Stacks.Cohomology.Basis.exists_map_eq_of_isLimit_kernelFork
      (evaluationAt (K.U i ⊓ K.U j)) f g hzero hS.fIsKernel (diff i j) (hdiff i j)
  choose z hz using preimage
  have hzClosed : IsStructureCechCocycle K.U z := by
    intro i j k
    let T := K.U i ⊓ K.U j ⊓ K.U k
    haveI : Mono f := hS.mono_f
    apply (AddCommGrpCat.mono_iff_injective _).mp ((evaluationAt T).map_mono f)
    change f.hom.app (op T) (_ + _) = f.hom.app (op T) _
    rw [map_add]
    have image (a c : K.ι) (h : T ≤ K.U a ⊓ K.U c) :
        f.hom.app (op T) (restrictSection h (z a c)) =
          res B (h.trans inf_le_right) (v c) - res B (h.trans inf_le_left) (v a) := by
      have hn := f.hom.naturality_apply (homOfLE h).op (z a c)
      change f.hom.app (op T) (restrictSection h (z a c)) =
        res B h (f.hom.app _ (z a c)) at hn
      rw [hn, hz a c]
      simp only [diff, map_sub, res_res]
    rw [image i j inf_le_left,
      image j k (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
      image i k (le_inf (inf_le_left.trans inf_le_left) inf_le_right), add_comm]
    exact sub_add_sub_cancel
      (res B (inf_le_right : T ≤ K.U k) (v k))
      (res B (inf_le_left.trans inf_le_right : T ≤ K.U j) (v j))
      (res B (inf_le_left.trans inf_le_left : T ≤ K.U i) (v i))
  obtain ⟨a, ha⟩ := structureCocycle_is_boundary_on_spec R K hzClosed
  let w (i : K.ι) : B.obj.obj (op (K.U i)) := v i - f.hom.app _ (a i)
  have hw : TopCat.Presheaf.IsCompatible B.obj K.U w := by
    intro i j
    change res B inf_le_left (w i) = res B inf_le_right (w j)
    have image (k : K.ι) (h : K.U i ⊓ K.U j ≤ K.U k) :
        f.hom.app _ (restrictSection h (a k)) = res B h (f.hom.app _ (a k)) :=
      f.hom.naturality_apply (homOfLE h).op (a k)
    have eq := congrArg (fun x : Γ(X, K.U i ⊓ K.U j) => f.hom.app _ x) (ha i j)
    change f.hom.app _ (z i j) = f.hom.app _ (_ - _) at eq
    rw [hz, map_sub, image j inf_le_right, image i inf_le_left] at eq
    change res B inf_le_right (v j) - res B inf_le_left (v i) =
      res B inf_le_right (f.hom.app _ (a j)) - res B inf_le_left (f.hom.app _ (a i)) at eq
    simp only [w, map_sub]
    exact (sub_eq_sub_iff_sub_eq_sub.mp eq).symm
  obtain ⟨b₀, h₀, _⟩ := B.existsUnique_gluing' K.U ⊤ (fun _ => homOfLE le_top)
    K.iSup_eq_top.ge w hw
  refine ⟨b₀, D.eq_of_locally_eq' K.U ⊤ (fun _ => homOfLE le_top) K.iSup_eq_top.ge _ _ ?_⟩
  intro i
  change res D le_top (g.hom.app (op ⊤) b₀) = res D le_top s
  rw [← g.hom.naturality_apply (homOfLE (le_top : K.U i ≤ ⊤)).op b₀]
  change g.hom.app (op (K.U i)) (res B le_top b₀) = _
  have hglue : res B (le_top : K.U i ≤ ⊤) b₀ = w i := h₀ i
  have hfzero : g.hom.app (op (K.U i)) (f.hom.app (op (K.U i)) (a i)) = 0 :=
    congrArg (fun m => m.hom.app (op (K.U i)) (a i)) hzero
  rw [hglue]
  change g.hom.app (op (K.U i)) (v i - f.hom.app (op (K.U i)) (a i)) = _
  rw [map_sub, hfzero, sub_zero, hv]

/-- An extension of the constant integer sheaf by the additive structure sheaf splits
on a spectrum. -/
private theorem structureExtension_splits_on_spec {R : Type u} [CommRing R]
    {B : TopCat.Sheaf AddCommGrpCat.{u} (Spec (.of R) : TopCat)}
    {f : structureAdditiveSheaf (Spec (.of R)) ⟶ B}
    {g : B ⟶ (constantSheaf (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))}
    (hzero : f ≫ g = 0) (hS : (ShortComplex.mk f g hzero).ShortExact) :
    ∃ r : B ⟶ structureAdditiveSheaf (Spec (.of R)), f ≫ r = 𝟙 _ := by
  let adj := TopCat.SheafCohomology.constantSheafAdjunction (Spec (.of R) : TopCat)
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let D := (constantSheaf (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u}).obj Z
  let d := adj.homEquiv Z D (𝟙 D)
  obtain ⟨b, hb⟩ := lift_section_on_spec hzero hS (d (ULift.up 1))
  let v : Z ⟶ B.obj.obj (op ⊤) := AddCommGrpCat.ofHom
    ((zmultiplesHom _ b).comp (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom)
  let s := (adj.homEquiv Z B).symm v
  have hs : s ≫ g = 𝟙 D := by
    apply (adj.homEquiv Z D).injective
    simp only [s, adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply AddCommGrpCat.ext
    intro n
    change g.hom.app (op ⊤) (n.down • b) = d n
    have hn : n.down • (ULift.up 1 : ULift.{u} ℤ) = n := by
      apply ULift.ext
      change n.down * 1 = n.down
      exact mul_one _
    rw [map_zsmul, hb, ← map_zsmul, hn]
  let splitting := ShortComplex.Splitting.ofExactOfSection _ hS.exact s hs hS.mono_f
  exact ⟨splitting.r, splitting.f_r⟩

#print axioms extendOrderedBoundary
#print axioms orderedStructureOne
#print axioms orderedStructureOne_closed
#print axioms structureBoundary_of_ordered
#print axioms structureCocycle_is_boundary_on_spec
#print axioms lift_section_on_spec
#print axioms structureExtension_splits_on_spec

private noncomputable def chartStructureIso {Y X : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] : structureAdditiveSheaf Y ≅
      (j.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).obj (structureAdditiveSheaf X) := by
  let A := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{u}
  apply (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).preimageIso
  refine NatIso.ofComponents (fun W => A.mapIso (j.appIso W.unop).symm) ?_
  intro U V k
  change A.map (Y.presheaf.map k) ≫ A.map (j.appIso V.unop).inv =
    A.map (j.appIso U.unop).inv ≫ A.map (X.presheaf.map (j.opensFunctor.op.map k))
  rw [← A.map_comp, ← A.map_comp]
  exact congrArg A.map (j.appIso_inv_naturality k)

private theorem chartExtension_retraction {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {B : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat)}
    {f : structureAdditiveSheaf X ⟶ B}
    {g : B ⟶ (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))}
    (hzero : f ≫ g = 0) (hS : (ShortComplex.mk f g hzero).ShortExact) :
    let G := hU.fromSpec.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}
    ∃ r : G.obj B ⟶ G.obj (structureAdditiveSheaf X), G.map f ≫ r = 𝟙 _ := by
  let j := hU.fromSpec
  let F := Stacks.Cohomology.AbelianColimit.sheafPullback j.base
  let G := j.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}
  let a : F ≅ G := j.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}
  let e := chartStructureIso j
  let e₁ := a.app (structureAdditiveSheaf X) ≪≫ e.symm
  let e₃ := ((TopCat.SheafCohomology.constantSheafIsoPullback j.base).app
    (AddCommGrpCat.of (ULift.{u} ℤ))).symm
  let f' := e₁.inv ≫ F.map f
  let g' := F.map g ≫ e₃.hom
  have hz : f' ≫ g' = 0 := by
    dsimp only [f', g']
    rw [Category.assoc, ← F.map_comp_assoc, hzero, Functor.map_zero, zero_comp, comp_zero]
  let T := ShortComplex.mk f' g' hz
  have hT : T.ShortExact := by
    have hF := hS.map_of_exact F
    refine ShortComplex.shortExact_of_iso (S₁ := (ShortComplex.mk f g hzero).map F)
      (S₂ := T) (ShortComplex.isoMk e₁ (Iso.refl _) e₃ ?_ ?_) hF
    · change e₁.hom ≫ e₁.inv ≫ F.map f = F.map f ≫ 𝟙 _
      rw [Iso.hom_inv_id_assoc, Category.comp_id]
    · exact Category.id_comp _
  obtain ⟨r, hr⟩ := structureExtension_splits_on_spec hz hT
  have hr' : F.map f ≫ r = e₁.hom := by
    calc
      F.map f ≫ r = e₁.hom ≫ (f' ≫ r) := by
        dsimp only [f']
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      _ = e₁.hom := by rw [hr, Category.comp_id]
  change ∃ r : G.obj B ⟶ G.obj (structureAdditiveSheaf X), G.map f ≫ r = 𝟙 _
  refine ⟨a.inv.app B ≫ r ≫ e.hom, ?_⟩
  rw [← Category.assoc, a.inv.naturality, Category.assoc, ← Category.assoc (F.map f), hr']
  change (a.app (structureAdditiveSheaf X)).inv ≫
    ((a.app (structureAdditiveSheaf X)).hom ≫ e.inv) ≫ e.hom = _
  rw [← Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

private theorem augmentation_extends {X : Scheme.{u}} (K : X.OrderedAffineCover)
    {B : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat)}
    {f : structureAdditiveSheaf X ⟶ B}
    {g : B ⟶ (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))}
    (hzero : f ≫ g = 0) (hS : (ShortComplex.mk f g hzero).ShortExact) :
    ∃ r : B ⟶ cochainSheaf K.U, f ≫ r = augmentation K.U := by
  classical
  let j (i : K.ι) := (K.isAffineOpen i).fromSpec
  choose r hr using fun i => chartExtension_retraction (K.isAffineOpen i) hzero hS
  let cut (i : K.ι) (W : X.Opens) := j i ''ᵁ (j i ⁻¹ᵁ W)
  have hcut (i : K.ι) (W : X.Opens) : cut i W = W ⊓ K.U i := by
    change j i ''ᵁ (j i ⁻¹ᵁ W) = _
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, (K.isAffineOpen i).opensRange_fromSpec, inf_comm]
  let res {V W : X.Opens} (h : V ≤ W) := B.obj.map (homOfLE h).op
  have res_res {T V W : X.Opens} (h : T ≤ V) (k : V ≤ W) (s : B.obj.obj (op W)) :
      res h (res k s) = res (h.trans k) s := by
    change (B.obj.map (homOfLE k).op ≫ B.obj.map (homOfLE h).op) s = _
    rw [← B.obj.map_comp] <;> rfl
  let m (i : K.ι) (W : X.Opens) : B.obj.obj (op (cut i W)) ⟶
      (structureAdditiveSheaf X).obj.obj (op (cut i W)) :=
    (r i).hom.app (op (j i ⁻¹ᵁ W))
  let v (i : K.ι) (W : X.Opens) := (j i).image_preimage_le W
  let t (W : X.Opens) (s : B.obj.obj (op W)) (i : K.ι) : Γ(X, W ⊓ K.U i) :=
    restrictSection (hcut i W).ge (m i W (res (v i W) s))
  refine ⟨⟨{
    app := fun W => AddCommGrpCat.ofHom {
      toFun := t W.unop
      map_zero' := funext fun i => by
        change t W.unop 0 i = 0
        simp only [t, map_zero]
      map_add' := fun s s' => funext fun i => by
        change t W.unop (s + s') i = t W.unop s i + t W.unop s' i
        simp only [t, map_add] }
    naturality := ?_ }⟩, ?_⟩
  · intro V W k
    apply AddCommGrpCat.ext
    intro s
    funext i
    let h := leOfHom k.unop
    let h' : cut i W.unop ≤ cut i V.unop := (j i).image_mono ((j i).preimage_mono h)
    have hn (b : B.obj.obj (op (cut i V.unop))) :
        m i W.unop (res h' b) = restrictSection h' (m i V.unop b) :=
      (r i).hom.naturality_apply (homOfLE ((j i).preimage_mono h)).op b
    change t W.unop (res h s) i = restrictSection (inf_le_inf_right (K.U i) h) (t V.unop s i)
    dsimp only [t]
    rw [res_res, ← res_res h' (v i V.unop), hn, restrict_comp, restrict_comp]
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply AddCommGrpCat.ext
    intro s
    funext i
    have hn :
        f.hom.app (op (cut i W.unop)) (restrictSection (v i W.unop) s) =
          res (v i W.unop) (f.hom.app W s) :=
      f.hom.naturality_apply (homOfLE (v i W.unop)).op s
    have hi : m i W.unop (f.hom.app (op (cut i W.unop)) (restrictSection (v i W.unop) s)) =
        restrictSection (v i W.unop) s :=
      congrArg (fun k => k.hom.app (op (j i ⁻¹ᵁ W.unop))
        (restrictSection (v i W.unop) s)) (hr i)
    change t W.unop (f.hom.app W s) i = restrictSection inf_le_left s
    dsimp only [t]
    rw [← hn, hi, restrict_comp]

private theorem affineCover_augmentation_map_zero (X : Scheme.{u}) (K : X.OrderedAffineCover)
    (w : StructureH1 X) : Sheaf.H.map (augmentation K.U) 1 w = 0 := by
  obtain ⟨B, f, g, hzero, hS, rfl⟩ :=
    SheafLocalSystem.ExtOneExtension.exists_shortExact_extClass_eq w
  exact (SheafLocalSystem.ExtOneExtension.extClass_comp_mk₀_eq_zero_iff hS _).2
    (augmentation_extends K hzero hS)

#print axioms chartStructureIso
#print axioms chartExtension_retraction
#print axioms augmentation_extends
#print axioms affineCover_augmentation_map_zero

theorem structureCechH1_affineCover_surjective_aux : StructureCechAffineH1Comparison.{u} := by
  exact affineComparison_of_augmentation_zero affineCover_augmentation_map_zero

theorem structureCechProduct_degreeOne_aux {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) :
    StructureCechProductDegreeOne f g p q K L M left right hleft hright := by
  refine ⟨structureCechProduct_externalCups f g p q sq.w K L M left right hleft hright, ?_⟩
  intro hf hg
  let N := StructureCechProductCover.productCover sq K L
  let index : N.ι ≃ K.ι × L.ι :=
    { toFun := ofLex
      invFun := toLex
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hchart (a : N.ι) :
      N.U a = p ⁻¹ᵁ K.U (index a).1 ⊓ q ⁻¹ᵁ L.U (index a).2 := rfl
  have generationN := structureCechProduct_rectangular_decomposition f g p q sq
    K L N index hchart hf hg
  exact structureCechProjectionGeneration_transfer p q K L N M _ _ _ _ left right hleft hright
    structureCechH1_affineCover_surjective_aux generationN

#print axioms structureCechH1_affineCover_surjective_aux
#print axioms structureCechProduct_degreeOne_aux

end HodgeLean.Foundations.Library.Families.StructureCechProduct
