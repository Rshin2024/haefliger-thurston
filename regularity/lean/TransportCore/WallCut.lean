import TransportCore.WallInterchange

/-! The Alexander–Whitney map in a form universal for biadditive
operations on normalized integral chains. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {A : Type} [AddCommGroup A]
abbrev Bil (X Y A : Type) [AddCommGroup A] := Normal X →+ Normal Y →+ A

def liftX (φ : Bil X Y A) (x : X) : Bil X Y A := φ.comp (cone x)

def cut : Bil X Y A → List (X × Y) → A
  | _, [] => 0
  | φ, p::ps =>
    φ (simplex [p.1]) (simplex ((p::ps).map Prod.snd)) + cut (liftX φ p.1) ps

@[simp] lemma liftX_apply (φ : Bil X Y A) (x : X) (u : Normal X) :
    liftX φ x u = φ (cone x u) := rfl

lemma liftX_double (φ : Bil X Y A) (x : X) : liftX (liftX φ x) x = 0 := by
  apply AddMonoidHom.ext
  intro z
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init y ys =>
    simp only [liftX_apply,cone_simplex,simplex_degenerate (Degenerate.repeated x _),
      map_zero,AddMonoidHom.zero_apply]

@[simp] lemma cut_zero (l : List (X × Y)) : cut (0 : Bil X Y A) l = 0 := by
  have e (x : X) : liftX (0 : Bil X Y A) x = 0 := by ext; simp
  induction l with
  | nil => rfl
  | cons p ps ih => rw [cut,e,ih];simp

lemma cut_degenerate (φ : Bil X Y A) {l : List (X × Y)} (h : Degenerate l) :
    cut φ l = 0 := by
  induction h generalizing φ with
  | repeated p ps =>
    rw [cut,cut,liftX_double,cut_zero,liftX_apply,cone_simplex]
    simp only [List.map_cons,simplex_degenerate (Degenerate.repeated p.1 _),
      simplex_degenerate (Degenerate.repeated p.2 _),map_zero,AddMonoidHom.zero_apply,add_zero]
  | extend p h ih =>
    rw [cut,ih,simplex_degenerate ((h.extend p).map Prod.snd),map_zero,zero_add]

def cutRaw (φ : Bil X Y A) : Raw (X × Y) →+ A := FreeAbelianGroup.lift (cut φ)

@[simp] lemma cut_raw (φ : Bil X Y A) (l : List (X × Y)) :
    cutRaw φ (word l) = cut φ l := FreeAbelianGroup.lift_apply_of _ _

def aw (φ : Bil X Y A) : Normal (X × Y) →+ A :=
  QuotientAddGroup.lift _ (cutRaw φ) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro z (rfl|hz)
    · exact AddMonoidHom.mem_ker.mpr ((cut_raw φ []).trans rfl)
    · have le : degenerateChains (X × Y) ≤ (cutRaw φ).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨l,h,rfl⟩
        exact AddMonoidHom.mem_ker.mpr ((cut_raw φ l).trans (cut_degenerate φ h))
      exact le hz)

lemma aw_simplex (φ : Bil X Y A) (l : List (X × Y)) : aw φ (simplex l) = cut φ l :=
  cut_raw _ _

lemma aw_point (φ : Bil X Y A) (x : X) (y : Y) :
    aw φ (simplex [(x,y)]) = φ (simplex [x]) (simplex [y]) := by
  rw [aw_simplex,cut,cut,add_zero]
  rfl

end FiniteOrderTools.Refinement.Tuples
