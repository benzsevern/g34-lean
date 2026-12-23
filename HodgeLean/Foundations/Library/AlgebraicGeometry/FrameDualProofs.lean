module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.Frames
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal

/-! Open form of the dual frame family: frames of a module over a family of opens give frames of
its dual over the same opens, with inverse change of frame.

The body works at any universe `u`. It identifies the dual `M^∨ = ihom M 𝟙` with the sheaf of
natural families of local linear maps `M|_W → O_W` (the sheafification counit), evaluates such a
family at a frame `s` to obtain a linear isomorphism `Γ(M^∨, U) ≃ Γ(X, U)`, and takes the dual
frame to be the preimage of `1`. The same route is taken at `Scheme.{0}` by the G32Native files
`PairedC3DualFrame.lean`, `PairedC3NativeDualFrames.lean`, `PairedC3DualFrameRestrictions.lean`
and `PairedC3DualFrameTransitions.lean`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u v

namespace HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDualProofs

open Scheme.Modules

/-- Frame coordinates: for a frame `s` on `V`, `a ↦ a • s|_W` is a linear isomorphism
`Γ(X, W) ≃ Γ(M, W)` on every `W ≤ U ⊓ V`. -/
private def frameCoordEquiv {X : Scheme.{u}} {M : X.Modules} {U V W : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s V) (hWU : W ≤ U) (hWV : W ≤ V) : Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective
    { toFun := fun a => a • M.presheaf.map (homOfLE hWU).op s
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun _ _ => mul_smul _ _ _ }
    (hs hWU hWV)


/-- Restricting a section restricts its frame coordinate. -/
private theorem frameCoordEquiv_symm_restrict {X : Scheme.{u}} {M : X.Modules}
    {U V W W' : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) (h : W' ≤ W) (x : Γ(M, W)) :
    (frameCoordEquiv hs (h.trans hWU) (h.trans hWV)).symm (M.presheaf.map (homOfLE h).op x) =
      X.presheaf.map (homOfLE h).op ((frameCoordEquiv hs hWU hWV).symm x) := by
  apply (frameCoordEquiv hs (h.trans hWU) (h.trans hWV)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hx := (frameCoordEquiv hs hWU hWV).apply_symm_apply x
  apply (congrArg (M.presheaf.map (homOfLE h).op) hx).symm.trans
  change M.presheaf.map (homOfLE h).op
      (((frameCoordEquiv hs hWU hWV).symm x) • M.presheaf.map (homOfLE hWU).op s) = _
  rw [M.map_smul]
  congr 1
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

/-- The module presheaf of natural families of local linear maps `M|_W → N|_W`. -/
private abbrev homPresheaf {X : Scheme.{u}} (M N : X.Modules) : X.PresheafOfModules :=
  PresheafOfModules.ihomObj
    ((SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property).obj M)
    ((SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property).obj N)

/-- Natural families into a sheaf of modules form a sheaf of modules. -/
private def homSheaf {X : Scheme.{u}} (M N : X.Modules) : X.Modules where
  val := homPresheaf M N
  isSheaf := PresheafOfModules.isSheaf_ihomObj _ _ N.isSheaf

/-- The dual `ihom M 𝟙` is the sheaf of natural families `M|_W → O_W`, through the
sheafification counit. -/
private def dualIsoHomSheaf {X : Scheme.{u}} (M : X.Modules) :
    M.dual ≅ homSheaf M (SheafOfModules.unit X.ringCatSheaf) :=
  SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property
    (homSheaf M (SheafOfModules.unit X.ringCatSheaf))

/-- The natural family with value `r` on the frame `s`: on `W ≤ U` it sends `x = a • s|_W` to
`r|_W * a`. -/
private def frameFunctional {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) (r : Γ(X, U)) :
    Γ(homSheaf M (SheafOfModules.unit X.ringCatSheaf), U) :=
  ⟨fun {Y} f => (LinearMap.mulLeft (Γ(X, Y.unop)) (X.presheaf.map f r)).comp
      (frameCoordEquiv hs f.unop.le f.unop.le).symm.toLinearMap, by
    intro Y Z f g x
    change X.presheaf.map g (X.presheaf.map f r *
        (frameCoordEquiv hs f.unop.le f.unop.le).symm x) =
      X.presheaf.map (f ≫ g) r *
        (frameCoordEquiv hs (f ≫ g).unop.le (f ≫ g).unop.le).symm (M.presheaf.map g x)
    rw [map_mul]
    have hc := frameCoordEquiv_symm_restrict hs f.unop.le f.unop.le g.unop.le x
    change (frameCoordEquiv hs (f ≫ g).unop.le (f ≫ g).unop.le).symm
        (M.presheaf.map g x) = _ at hc
    rw [hc, Functor.map_comp]
    rfl⟩

/-- A natural family of local linear maps is determined by its value on a frame. -/
private theorem frameFunctional_expansion {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) (φ : Γ(homSheaf M (SheafOfModules.unit X.ringCatSheaf), U))
    {W : X.Opens} (f : op U ⟶ op W) (x : Γ(M, W)) :
    φ.1 f x = X.presheaf.map f (φ.1 (𝟙 (op U)) s) *
      (frameCoordEquiv hs f.unop.le f.unop.le).symm x := by
  let c := (frameCoordEquiv hs f.unop.le f.unop.le).symm x
  have hx : c • M.presheaf.map f s = x :=
    (frameCoordEquiv hs f.unop.le f.unop.le).apply_symm_apply x
  have hn := φ.2 (𝟙 (op U)) f s
  change X.presheaf.map f (φ.1 (𝟙 (op U)) s) =
    φ.1 ((𝟙 (op U)) ≫ f) (M.presheaf.map f s) at hn
  rw [Category.id_comp] at hn
  -- `Eq.trans` rather than `calc`: the steps live in `N.obj` and in `Γ(X, W)`, which agree only up
  -- to unfolding, so `calc` finds no `Trans` instance between them.
  refine ((congrArg (φ.1 f) hx.symm).trans (map_smul (φ.1 f) c _)).trans ?_
  rw [← hn]
  exact mul_comm c (X.presheaf.map f (φ.1 (𝟙 (op U)) s))

/-- Evaluation of a natural family at a section, linear over `Γ(X, U)`. -/
private def frameEvaluation {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} (s : Γ(M, U)) :
    Γ(homSheaf M (SheafOfModules.unit X.ringCatSheaf), U) →ₗ[Γ(X, U)] Γ(X, U) where
  toFun φ := φ.1 (𝟙 (op U)) s
  map_add' _ _ := rfl
  map_smul' r φ := by
    let a : Γ(X, U) := φ.1 (𝟙 (op U)) s
    change X.presheaf.map (𝟙 (op U)) r * a = r * a
    exact congrArg (fun z : Γ(X, U) => z * a)
      (ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r)


/-- Evaluation at a frame is injective. -/
private theorem frameEvaluation_injective {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) : Function.Injective (frameEvaluation s) := by
  intro φ ψ h
  apply PresheafOfModules.InternalHom.naturalFamilies_ext
  intro Y f x
  obtain ⟨W⟩ := Y
  rw [frameFunctional_expansion hs φ f x, frameFunctional_expansion hs ψ f x]
  change φ.1 (𝟙 (op U)) s = ψ.1 (𝟙 (op U)) s at h
  rw [h]

/-- The family `frameFunctional hs r` takes the value `r` on the frame. -/
private theorem frameEvaluation_frameFunctional {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {s : Γ(M, U)} (hs : IsFrameOn s U) (r : Γ(X, U)) :
    frameEvaluation s (frameFunctional hs r) = r := by
  have he : (frameCoordEquiv hs le_rfl le_rfl).symm s = 1 := by
    apply (frameCoordEquiv hs le_rfl le_rfl).injective
    rw [LinearEquiv.apply_symm_apply]
    change s = (1 : Γ(X, U)) • M.presheaf.map (𝟙 (op U)) s
    rw [M.presheaf.map_id]
    exact (one_smul _ _).symm
  change X.presheaf.map (𝟙 (op U)) r * (frameCoordEquiv hs le_rfl le_rfl).symm s = r
  rw [he, X.presheaf.map_id]
  exact mul_one _

/-- Evaluation at a frame identifies natural families with functions. -/
private def homFrameEquiv {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) :
    Γ(homSheaf M (SheafOfModules.unit X.ringCatSheaf), U) ≃ₗ[Γ(X, U)] Γ(X, U) :=
  LinearEquiv.ofBijective (frameEvaluation s)
    ⟨frameEvaluation_injective hs,
      fun r => ⟨frameFunctional hs r, frameEvaluation_frameFunctional hs r⟩⟩

/-- Frame coordinates on the dual `ihom M 𝟙`: evaluation at the frame `s`. -/
private def dualFrameEquiv {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) : Γ(M.dual, U) ≃ₗ[Γ(X, U)] Γ(X, U) := by
  let e : Γ(M.dual, U) ≃ₗ[Γ(X, U)]
      Γ(homSheaf M (SheafOfModules.unit X.ringCatSheaf), U) :=
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso (dualIsoHomSheaf M)).toLinearEquiv
  exact e.trans (homFrameEquiv hs)

/-- Evaluation of a natural family commutes with restriction of the family and the section. -/
private theorem frameEvaluation_restrict {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (s : Γ(M, U)) (φ : Γ(homSheaf M (SheafOfModules.unit X.ringCatSheaf), U)) :
    frameEvaluation (M.presheaf.map (homOfLE h).op s)
        ((homSheaf M (SheafOfModules.unit X.ringCatSheaf)).presheaf.map (homOfLE h).op φ) =
      X.presheaf.map (homOfLE h).op (frameEvaluation s φ) := by
  have hn := φ.2 (𝟙 (op U)) (homOfLE h).op s
  change φ.1 ((homOfLE h).op ≫ 𝟙 (op V)) (M.presheaf.map (homOfLE h).op s) = _
  rw [Category.comp_id]
  change X.presheaf.map (homOfLE h).op (φ.1 (𝟙 (op U)) s) =
    φ.1 (𝟙 (op U) ≫ (homOfLE h).op) (M.presheaf.map (homOfLE h).op s) at hn
  rw [Category.id_comp] at hn
  exact hn.symm

/-- Dual frame coordinates commute with restriction. -/
private theorem dualFrameEquiv_restrict {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) (h : V ≤ U) (φ : Γ(M.dual, U)) :
    dualFrameEquiv ((hs.map (homOfLE h)).mono h) (M.dual.presheaf.map (homOfLE h).op φ) =
      X.presheaf.map (homOfLE h).op (dualFrameEquiv hs φ) := by
  change frameEvaluation (M.presheaf.map (homOfLE h).op s)
      ((dualIsoHomSheaf M).hom.val.app (op V) (M.dual.presheaf.map (homOfLE h).op φ)) =
    X.presheaf.map (homOfLE h).op
      (frameEvaluation s ((dualIsoHomSheaf M).hom.val.app (op U) φ))
  have hn := PresheafOfModules.naturality_apply (dualIsoHomSheaf M).hom.val (homOfLE h).op φ
  exact (congrArg (frameEvaluation (M.presheaf.map (homOfLE h).op s)) hn).trans
    (frameEvaluation_restrict h s _)

/-- Scaling the frame by `c` scales the dual frame coordinate by `c`. -/
private theorem dualFrameEquiv_of_eq_smul {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {s t : Γ(M, U)} (hs : IsFrameOn s U) (ht : IsFrameOn t U) (c : Γ(X, U)) (hst : t = c • s)
    (φ : Γ(M.dual, U)) :
    dualFrameEquiv ht φ = c * dualFrameEquiv hs φ := by
  let ψ := (dualIsoHomSheaf M).hom.val.app (op U) φ
  change ψ.1 (𝟙 (op U)) t = c • ψ.1 (𝟙 (op U)) s
  rw [hst]
  exact (ψ.1 (𝟙 (op U))).map_smul c s

/-- The dual frame: the section of `M^∨` with value `1` on the frame `s`. -/
private def dualFrameSection {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) : Γ(M.dual, U) :=
  (dualFrameEquiv hs).symm 1

/-- The dual frame has coordinate `1` after restriction to any `V ≤ U`. -/
private theorem dualFrameEquiv_restrict_dualFrameSection {X : Scheme.{u}} {M : X.Modules}
    {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U) (h : V ≤ U) :
    dualFrameEquiv ((hs.map (homOfLE h)).mono h)
      (M.dual.presheaf.map (homOfLE h).op (dualFrameSection hs)) = 1 := by
  rw [dualFrameEquiv_restrict hs h, dualFrameSection, LinearEquiv.apply_symm_apply]
  exact map_one _

/-- The dual frame is a frame on `U`. -/
private theorem isFrameOn_dualFrameSection {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {s : Γ(M, U)} (hs : IsFrameOn s U) : IsFrameOn (dualFrameSection hs) U := by
  intro W hWU _
  let E : Γ(M.dual, W) ≃ₗ[Γ(X, W)] Γ(X, W) := dualFrameEquiv ((hs.map (homOfLE hWU)).mono hWU)
  let q : Γ(M.dual, W) := M.dual.presheaf.map (homOfLE hWU).op (dualFrameSection hs)
  have he : E q = 1 := dualFrameEquiv_restrict_dualFrameSection hs hWU
  have hr (r : Γ(X, W)) : E (r • q) = r := by
    rw [E.map_smul, he, smul_eq_mul, mul_one]
  refine ⟨fun a b hab => (hr a).symm.trans ((congrArg E hab).trans (hr b)), fun y => ?_⟩
  exact ⟨E y, E.injective (hr (E y))⟩

end HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDualProofs

namespace HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDual

theorem exists_dual_frames_of_frames_aux {X : Scheme.{u}} {M : X.Modules} {ι : Type v}
    {U : ι → X.Opens} {s : ∀ i, Γ(M, U i)} (hs : ∀ i, Scheme.Modules.IsFrameOn (s i) (U i)) :
    ∃ s' : ∀ i, Γ(Scheme.Modules.dual M, U i),
      (∀ i, Scheme.Modules.IsFrameOn (s' i) (U i)) ∧
        ∀ (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (c d : Γ(X, W)), c * d = 1 →
          M.presheaf.map (homOfLE hj).op (s j) = c • M.presheaf.map (homOfLE hi).op (s i) →
          (Scheme.Modules.dual M).presheaf.map (homOfLE hj).op (s' j) =
            d • (Scheme.Modules.dual M).presheaf.map (homOfLE hi).op (s' i) := by
  refine ⟨fun i => FrameDualProofs.dualFrameSection (hs i),
    fun i => FrameDualProofs.isFrameOn_dualFrameSection (hs i), ?_⟩
  intro i j W hi hj c d hcd hst
  let Ei := FrameDualProofs.dualFrameEquiv (((hs i).map (homOfLE hi)).mono hi)
  let x := (Scheme.Modules.dual M).presheaf.map (homOfLE hj).op
    (FrameDualProofs.dualFrameSection (hs j))
  have hEi : Ei ((Scheme.Modules.dual M).presheaf.map (homOfLE hi).op
      (FrameDualProofs.dualFrameSection (hs i))) = 1 :=
    FrameDualProofs.dualFrameEquiv_restrict_dualFrameSection (hs i) hi
  have hEj : FrameDualProofs.dualFrameEquiv (((hs j).map (homOfLE hj)).mono hj) x = 1 :=
    FrameDualProofs.dualFrameEquiv_restrict_dualFrameSection (hs j) hj
  have htr : FrameDualProofs.dualFrameEquiv (((hs j).map (homOfLE hj)).mono hj) x = c * Ei x :=
    FrameDualProofs.dualFrameEquiv_of_eq_smul _ _ c hst x
  rw [hEj] at htr
  apply Ei.injective
  change Ei x = Ei (d • (Scheme.Modules.dual M).presheaf.map (homOfLE hi).op
    (FrameDualProofs.dualFrameSection (hs i)))
  rw [Ei.map_smul, hEi, smul_eq_mul, mul_one]
  calc
    Ei x = (d * c) * Ei x := by rw [mul_comm d c, hcd, one_mul]
    _ = d * (c * Ei x) := mul_assoc _ _ _
    _ = d := by rw [← htr, mul_one]

end HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDual
