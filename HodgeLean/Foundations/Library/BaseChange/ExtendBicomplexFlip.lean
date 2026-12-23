module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechFirstQuadrant

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]

/-- Extend a natural-degree bicomplex by zero in both directions. -/
def extendNatBicomplex
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj B).extend ComplexShape.embeddingUpNat

/-- Identify a supported term through the two original extension isomorphisms. -/
def extendedBicomplexXNatIso
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (a b : ℕ) : ((extendNatBicomplex B).X (a : ℤ)).X (b : ℤ) ≅ (B.X a).X b :=
  (HomologicalComplex.eval _ _ (b : ℤ)).mapIso
    ((((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj B).extendXIso ComplexShape.embeddingUpNat rfl) ≪≫
    (B.X a).extendXIso ComplexShape.embeddingUpNat rfl

/-- Transport the horizontal differential through the supported-term identifications. -/
theorem extendedBicomplex_horizontal_d
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (a c b : ℕ) :
    ((extendNatBicomplex B).d (a : ℤ) (c : ℤ)).f (b : ℤ) =
      (extendedBicomplexXNatIso B a b).hom ≫ (B.d a c).f b ≫
        (extendedBicomplexXNatIso B c b).inv := by
  dsimp +instances only [extendNatBicomplex, extendedBicomplexXNatIso]
  let T := ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj B
  change ((T.extend ComplexShape.embeddingUpNat).d (a : ℤ) (c : ℤ)).f (b : ℤ) = _
  rw [HomologicalComplex.extend_d_eq T ComplexShape.embeddingUpNat
    (i := a) (j := c) (i' := (a : ℤ)) (j' := (c : ℤ)) rfl rfl]
  simp only [HomologicalComplex.comp_f]
  change _ ≫ (HomologicalComplex.extendMap (B.d a c) ComplexShape.embeddingUpNat).f (b : ℤ) ≫ _ = _
  rw [HomologicalComplex.extendMap_f (B.d a c) ComplexShape.embeddingUpNat (i := b) (i' := (b : ℤ)) rfl]
  simp only [extendedBicomplexXNatIso, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] <;> rfl

/-- Transport the vertical differential through the supported-term identifications. -/
theorem extendedBicomplex_vertical_d
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (a b c : ℕ) :
    ((extendNatBicomplex B).X (a : ℤ)).d (b : ℤ) (c : ℤ) =
      (extendedBicomplexXNatIso B a b).hom ≫ (B.X a).d b c ≫
        (extendedBicomplexXNatIso B a c).inv := by
  dsimp +instances only [extendNatBicomplex, extendedBicomplexXNatIso]
  let T := ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj B
  let J := T.extendXIso ComplexShape.embeddingUpNat (i := a) (i' := (a : ℤ)) rfl
  calc
    _ = J.hom.f (b : ℤ) ≫ ((B.X a).extend ComplexShape.embeddingUpNat).d (b : ℤ) (c : ℤ) ≫
        J.inv.f (c : ℤ) := by
      erw [J.hom.comm_assoc, ← HomologicalComplex.comp_f, J.hom_inv_id]
      simp <;> rfl
    _ = _ := by
      rw [HomologicalComplex.extend_d_eq (B.X a) ComplexShape.embeddingUpNat
        (i := b) (j := c) (i' := (b : ℤ)) (j' := (c : ℤ)) rfl rfl]
      simp only [extendedBicomplexXNatIso, Iso.trans_hom, Iso.trans_inv,
        Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] <;> rfl

/-- Exchange the two supported component indices, using zero-object uniqueness elsewhere. -/
def extendNatBicomplexFlipXIso
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (a b : ℤ) :
    (((extendNatBicomplex B).flip).X a).X b ≅
      ((extendNatBicomplex B.flip).X a).X b :=
  match a, b with
  | .ofNat a, .ofNat b =>
      extendedBicomplexXNatIso B b a ≪≫ (extendedBicomplexXNatIso B.flip a b).symm
  | .negSucc a, b =>
      (extend_bicomplex_firstQuadrant B b (Int.negSucc a) (Or.inr (by omega))).iso
        (extend_bicomplex_firstQuadrant B.flip (Int.negSucc a) b (Or.inl (by omega)))
  | .ofNat a, .negSucc b =>
      (extend_bicomplex_firstQuadrant B (Int.negSucc b) (a : ℤ) (Or.inl (by omega))).iso
        (extend_bicomplex_firstQuadrant B.flip (a : ℤ) (Int.negSucc b) (Or.inr (by omega)))

/-- Extension by zero commutes with exchanging the two differential directions. -/
def extendNatBicomplexFlipIso
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (extendNatBicomplex B).flip ≅ extendNatBicomplex B.flip :=
  HomologicalComplex.Hom.isoOfComponents (fun a =>
    HomologicalComplex.Hom.isoOfComponents (extendNatBicomplexFlipXIso B a) (by
      intro b c _
      by_cases ha : a < 0
      · exact (extend_bicomplex_firstQuadrant B b a (Or.inr ha)).eq_of_src _ _
      by_cases hb : b < 0
      · exact (extend_bicomplex_firstQuadrant B b a (Or.inl hb)).eq_of_src _ _
      by_cases hc : c < 0
      · exact (extend_bicomplex_firstQuadrant B.flip a c (Or.inr hc)).eq_of_tgt _ _
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
      obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
      change (extendNatBicomplexFlipXIso B (a : ℤ) (b : ℤ)).hom ≫
          ((extendNatBicomplex B.flip).X (a : ℤ)).d (b : ℤ) (c : ℤ) =
        ((extendNatBicomplex B).d (b : ℤ) (c : ℤ)).f (a : ℤ) ≫
          (extendNatBicomplexFlipXIso B (a : ℤ) (c : ℤ)).hom
      rw [extendedBicomplex_vertical_d, extendedBicomplex_horizontal_d]
      simp [extendNatBicomplexFlipXIso, Category.assoc])) (by
    intro a c _
    apply HomologicalComplex.Hom.ext
    funext b
    by_cases ha : a < 0
    · exact (extend_bicomplex_firstQuadrant B b a (Or.inr ha)).eq_of_src _ _
    by_cases hb : b < 0
    · exact (extend_bicomplex_firstQuadrant B b a (Or.inl hb)).eq_of_src _ _
    by_cases hc : c < 0
    · exact (extend_bicomplex_firstQuadrant B.flip c b (Or.inl hc)).eq_of_tgt _ _
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
    obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents]
    change (extendNatBicomplexFlipXIso B (a : ℤ) (b : ℤ)).hom ≫
        ((extendNatBicomplex B.flip).d (a : ℤ) (c : ℤ)).f (b : ℤ) =
      ((extendNatBicomplex B).X (b : ℤ)).d (a : ℤ) (c : ℤ) ≫
        (extendNatBicomplexFlipXIso B (c : ℤ) (b : ℤ)).hom
    rw [extendedBicomplex_horizontal_d, extendedBicomplex_vertical_d]
    simp [extendNatBicomplexFlipXIso, Category.assoc])

#print axioms extendedBicomplex_horizontal_d
#print axioms extendedBicomplex_vertical_d
#print axioms extendNatBicomplexFlipIso
end HodgeLean.Foundations.Library.BaseChange
