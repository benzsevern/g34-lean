module

public import HodgeLean.Foundations.Library.Hilbert.GeometricFibrePointIndependence
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelEffCartierDiv

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

/-- On the comapped fibre ideal, finiteness and rank of the twisted sections
are preserved by scalar extension.
Source: Stacks Project (2026), Lemma 30.5.2 (Tag 02KH), degree zero, and the
ideal comap pullback square `AlgebraicGeometry.isPullback_comap_snd_over`. -/
theorem fibreComap_sections_fieldExtension {S X : Scheme.{0}} {k K : Type}
    [Field k] [Field K] [Algebra k K] (f : X ⟶ S) (t : Spec (.of k) ⟶ S)
    (J : (pullback f t).IdealSheafData)
    [QuasiCompact (J.subschemeι ≫ pullback.snd f t)]
    [QuasiSeparated (J.subschemeι ≫ pullback.snd f t)]
    (M : X.Modules)
    [((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst f t)).obj M).IsQuasicoherent] :
    let z := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let a := pullback.map f (z ≫ t) f t (𝟙 X) z (𝟙 S) (by simp) (by simp)
    let I := J.comap a
    let V := (Scheme.Modules.pushforward (J.subschemeι ≫ pullback.snd f t)).obj
      ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst f t)).obj M)
    let W := (Scheme.Modules.pushforward (I.subschemeι ≫ pullback.snd f (z ≫ t))).obj
      ((Scheme.Modules.pullback (I.subschemeι ≫ pullback.fst f (z ≫ t))).obj M)
    (Module.Finite Γ(Spec (.of K), ⊤) Γ(W, ⊤) ↔ Module.Finite Γ(Spec (.of k), ⊤) Γ(V, ⊤)) ∧
      Module.finrank Γ(Spec (.of K), ⊤) Γ(W, ⊤) = Module.finrank Γ(Spec (.of k), ⊤) Γ(V, ⊤) := by
  intro z a I V W
  let h : I.subscheme ⟶ J.subscheme := comapSubschemeMapOver J z rfl
  let p := J.subschemeι ≫ pullback.snd f t
  let pK := I.subschemeι ≫ pullback.snd f (z ≫ t)
  let q := J.subschemeι ≫ pullback.fst f t
  let qK := I.subschemeι ≫ pullback.fst f (z ≫ t)
  have H : IsPullback h pK p z := isPullback_comap_snd_over J z rfl
  have hι : IsPullback h I.subschemeι J.subschemeι a :=
    isPullback_comapSubschemeMapOver J z rfl
  have ha : a ≫ pullback.fst f t = pullback.fst f (z ≫ t) := mapOnProdOver_fst f z rfl
  have hq : h ≫ q = qK := by
    change h ≫ (J.subschemeι ≫ pullback.fst f t) = I.subschemeι ≫ pullback.fst f (z ≫ t)
    exact (hι.w_assoc (pullback.fst f t)).trans
      (congrArg (fun r : pullback f (z ≫ t) ⟶ X => I.subschemeι ≫ r) ha)
  let F := (Scheme.Modules.pullback q).obj M
  let G := (Scheme.Modules.pullback qK).obj M
  let e : (Scheme.Modules.pullback h).obj F ≅ G :=
    (Scheme.Modules.pullbackComp h q).app M ≪≫ (Scheme.Modules.pullbackCongr hq).app M
  exact ⟨(GeometricFibrePointIndependence.globalSectionFinite_fieldExtension p pK h H F G e).symm,
    (globalSectionRank_fieldExtension p pK h H F G e).symm⟩

#print axioms fibreComap_sections_fieldExtension

end HodgeLean.Foundations.Library.Hilbert
