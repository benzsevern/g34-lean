module

public import HodgeLean.Foundations.Library.Hilbert.EquationQuotientDefs

@[expose] public section

/-! # Proofs for EquationQuotient -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

theorem hilb_f5_classify_quotient_aux
    {S : Scheme.{0}} {T : Over S} {k N : ℕ} {F : T.left.Modules}
    (s : S ⟶ Spec (CommRingCat.of ℤ))
    (q : f5sheaf_free T.left (Fin N) ⟶ F) [Epi q]
    (hF : f5_IsLocallyFreeOfRank k F) :
    ∃ f : T ⟶ f5_grassmannianOver k N S s,
      f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q := by
  obtain ⟨g, hg⟩ := f5sheaf_exists_hom_quotIso q hF
  have h : T.hom ≫ s = g ≫ (f5_grassmannian k N).hom :=
    specZIsTerminal.hom_ext _ _
  let f : T ⟶ f5_grassmannianOver k N S s :=
    Over.homMk (pullback.lift T.hom g h) (pullback.lift_fst _ _ _)
  refine ⟨f, ?_⟩
  change f5sheaf_QuotIso
    (f5sheaf_pb (pullback.lift T.hom g h ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q
  rw [pullback.lift_snd]
  exact hg

private theorem fibreKernel_matrix {T : Over (Spec ↧ℂ)} {k N : ℕ} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin N) ⟶ F) (t : ComplexPoint T)
    (Y : Matrix (Fin k) (Fin N) ℂ)
    (hY : f5sheaf_QuotIso (f5sheaf_pb t.left q)
      (f5sheaf_matHom (Y.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)))
    (v : Fin N → ℂ) :
    v ∈ hilb_fibreKernel q t ↔ ∀ a, ∑ j, v j * Y a j = 0 := by
  let X := Spec ↧ℂ
  let φ : ℂ →+* ↥Γ(X, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let G := (Scheme.Modules.pullback t.left).obj F
  let U := Opposite.op (⊤ : X.Opens)
  letI := Module.compHom (G.val.obj U) φ
  let fibre := f5sheaf_pb t.left q
  let gen (j : Fin N) : G.val.obj U := (G.freeHomEquiv fibre j).val U
  obtain ⟨iso, hiso⟩ := hY
  let ev := SheafOfModules.evaluation X.ringCatSheaf U
  let proj (a : Fin k) := f5sheaf_freeProj (X := X) a
  let coord (a : Fin k) : G.val.obj U →ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
    (ev.map (iso.hom ≫ proj a)).hom
  have hgen (a : Fin k) (j : Fin N) : coord a (gen j) = φ (Y a j) := by
    have hm := congrArg (fun M : Matrix (Fin k) (Fin N) Γ(X, ⊤) => M a j)
      (f5sheaf_matOf_matHom (X := X) (Y.map φ))
    change f5sheaf_scalOf
      (f5sheaf_ιFree j ≫ f5sheaf_matHom (Y.map φ) ≫ proj a) = φ (Y a j) at hm
    rw [← hiso, Category.assoc] at hm
    exact hm
  have hdetect (w : G.val.obj U) : w = 0 ↔ ∀ a, coord a w = 0 := by
    constructor
    · rintro rfl a
      exact map_zero _
    · intro hw
      apply (ev.mapIso iso).toLinearEquiv.injective
      change (ev.map iso.hom).hom w = (ev.map iso.hom).hom 0
      let component (a : Fin k) : G ⟶ f5sheaf_free X (Fin k) :=
        (iso.hom ≫ proj a) ≫ f5sheaf_ιFree a
      have hid : ∑ a, component a = iso.hom := by
        simp only [component, Category.assoc, ← Preadditive.comp_sum, proj,
          f5sheaf_sum_freeProj, Category.comp_id]
      let sections : (G ⟶ f5sheaf_free X (Fin k)) →+
          (G.val.obj U →ₗ[Γ(X, ⊤)] (f5sheaf_free X (Fin k)).val.obj U) :=
        { toFun := fun g => (ev.map g).hom
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have heq : (∑ a, sections (component a) w) = (ev.map iso.hom).hom w := by
        calc
          _ = (∑ a, sections (component a)) w := (LinearMap.sum_apply _ _ _).symm
          _ = sections (∑ a, component a) w :=
            congrArg (fun l : G.val.obj U →ₗ[Γ(X, ⊤)] _ => l w)
              (map_sum sections component Finset.univ).symm
          _ = _ := congrArg (fun g => sections g w) hid
      rw [← heq, map_zero]
      apply Finset.sum_eq_zero
      intro a _
      change (ev.map (f5sheaf_ιFree a)).hom (coord a w) = 0
      exact (congrArg (ev.map (f5sheaf_ιFree a)).hom (hw a)).trans (map_zero _)
  change Fintype.linearCombination ℂ gen v = 0 ↔ _
  rw [hdetect, Fintype.linearCombination_apply]
  refine forall_congr' fun a => ?_
  change coord a (∑ j, v j • gen j) = 0 ↔ _
  have hterm (j : Fin N) : coord a (v j • gen j) = φ (v j * Y a j) := by
    change coord a (φ (v j) • gen j) = _
    calc
      _ = φ (v j) • coord a (gen j) := (coord a).map_smul (φ (v j)) (gen j)
      _ = φ (v j) * φ (Y a j) := congrArg (fun x : Γ(X, ⊤) => φ (v j) * x) (hgen a j)
      _ = _ := (φ.map_mul (v j) (Y a j)).symm
  have hsum : coord a (∑ j, v j • gen j) = φ (∑ j, v j * Y a j) := by
    calc
      _ = ∑ j, coord a (v j • gen j) :=
        map_sum (coord a) (fun j => v j • gen j) Finset.univ
      _ = ∑ j, φ (v j * Y a j) := Finset.sum_congr rfl (fun j _ => hterm j)
      _ = _ := (map_sum φ (fun j => v j * Y a j) Finset.univ).symm
  rw [hsum]
  constructor
  · intro h
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.injective
      (h.trans (φ.map_zero).symm)
  · intro h
    exact (congrArg φ h).trans φ.map_zero

theorem hilb_f5_point_kernel_aux {T : Over (Spec ↧ℂ)} {k N : ℕ} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin N) ⟶ F)
    (f : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure))
    (hf : f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q)
    (t : ComplexPoint T) :
    (f5rep_complexEquiv (Point.map f t) : Submodule ℂ (Fin N → ℂ)) =
      hilb_fibreKernel q t := by
  let z := Point.map f t
  let X := Spec ↧ℂ
  let w := z.left ≫ pullback.snd _ _
  have hcover : w (IsLocalRing.closedPoint ℂ) ∈ (⨆ I, f5_chart k N I) := by
    rw [f5rep_charts_cover]
    trivial
  obtain ⟨I, hI⟩ := TopologicalSpace.Opens.mem_iSup.mp hcover
  have htop := Scheme.preimage_eq_top_of_closedPoint_mem w (U := f5_chart k N I) hI
  have hr : Set.range w ⊆ (f5_chart k N I : Set _) := by
    rintro _ ⟨x, rfl⟩
    change x ∈ w ⁻¹ᵁ f5_chart k N I
    rw [htop]
    trivial
  obtain ⟨y, hy⟩ := f5rep_exists_chartMor I w hr
  let φ : ℂ →+* ↥Γ(X, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hwΓ : X.toSpecΓ ≫ f5rep_chartMor (B := ↥Γ(X, ⊤)) I (φ ∘ y) = w := by
    rw [← hy, ← f5rep_SpecMap_chartMor (B := ℂ) (C := ↥Γ(X, ⊤)) φ I y, ← Category.assoc]
    change (X.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv) ≫
      f5rep_chartMor I y = f5rep_chartMor I y
    rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]
  have hmatrix := f5sheaf_pb_univπ X I (φ ∘ y)
  rw [hwΓ, f5rep_normMat_map] at hmatrix
  have hw : t.left ≫ (f.left ≫ pullback.snd _ _) = w := Category.assoc _ _ _ |>.symm
  have hpb := f5sheaf_pb_comp t.left (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)
  rw [hw] at hpb
  have hY := (hf.pb t.left).symm.trans (hpb.symm.trans hmatrix)
  change (f5rep_complexEquiv z : Submodule ℂ (Fin N → ℂ)) = _
  rw [f5rep_complexEquiv_apply]
  change (f5rep_grassmannianCongr (f5rep_coordEquiv ℂ N)
    (f5rep_toGr k N ℂ w) : Submodule ℂ (Fin N → ℂ)) = _
  rw [← hy, f5rep_toGr_chartMor, f5rep_grassmannianCongr_toSubmodule]
  ext v
  change v ∈ (LinearMap.ker (f5rep_matMap (f5rep_normMat I y))).map
    (f5rep_coordEquiv ℂ N).toLinearMap ↔ _
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, fibreKernel_matrix q t _ hY v]
  let u := (f5rep_coordEquiv ℂ N).symm v
  have hrepr (j : Fin N) : (f5rep_basis ℂ N).repr u j = v j := by
    simp only [u, f5rep_coordEquiv, Module.Basis.equiv, Equiv.refl_symm,
      Module.Basis.reindex_refl, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Pi.basisFun_repr]
  change f5rep_matMap (f5rep_normMat I y) u = 0 ↔ _
  have hcoord (a : Fin k) :
      f5rep_matMap (f5rep_normMat I y) u a = ∑ j, v j * f5rep_normMat I y a j := by
    simp only [f5rep_matMap_apply, hrepr]
  constructor
  · intro h a
    rw [← hcoord a, h]
    rfl
  · intro h
    funext a
    exact (hcoord a).trans (h a)

theorem hilb_f5_equation_point_range_aux {T : Over (Spec ↧ℂ)} {n m k N : ℕ}
    {F : T.left.Modules} (q : f5sheaf_free T.left (Fin N) ⟶ F)
    (f : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure))
    (hf : f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q)
    (P : Polynomial ℚ)
    (e : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ m ≃ₗ[ℂ] (Fin N → ℂ))
    (hpoints : ∀ t : ComplexPoint T, ∃ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
      hilb_fibreKernel q t = (equationSpace n I.ideal m).map e.toLinearMap)
    (hrealize : ∀ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∃ t : ComplexPoint T,
        hilb_fibreKernel q t = (equationSpace n I.ideal m).map e.toLinearMap)
    (g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure)) :
    (∃ t : ComplexPoint T, Point.map f t = g) ↔
      ∃ I : SaturatedIdeal n,
        (∃ d₀ : ℕ, ∀ d ≥ d₀,
          (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
        (f5rep_complexEquiv g : Submodule ℂ (Fin N → ℂ)) =
          (equationSpace n I.ideal m).map e.toLinearMap := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨I, hI, ht⟩ := hpoints t
    exact ⟨I, hI, (hilb_f5_point_kernel_aux q f hf t).trans ht⟩
  · rintro ⟨I, hI, hg⟩
    obtain ⟨t, ht⟩ := hrealize I hI
    refine ⟨t, f5rep_complexEquiv.injective (Module.Grassmannian.ext ?_)⟩
    exact (hilb_f5_point_kernel_aux q f hf t).trans (ht.trans hg.symm)

#print axioms hilb_f5_classify_quotient_aux
#print axioms hilb_f5_point_kernel_aux
#print axioms hilb_f5_equation_point_range_aux


end HodgeLean.Foundations.Library.Hilbert
