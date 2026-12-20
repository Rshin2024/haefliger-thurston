import TransportCore.WallCount

/-! Multiplying controlled normalized chain projections. The image of the
product is spanned by shuffles from the two images. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


structure Projector (X : Type) where
  p : Normal X →+ Normal X
  chain : ∀ z, d _ (p z) = p (d _ z)
  point : ∀ x : X, p (simplex [x]) = simplex [x]
  deg : ∀ {n : ℕ} {z}, z ∈ level X n → p z ∈ level X n
  square : ∀ z, p (p z) = p z

namespace Projector

def unit (X : Type) : Projector X where
  p := AddMonoidHom.id _
  chain _ := rfl
  point _ := rfl
  deg h := h
  square _ := rfl

variable (F : Projector X) (G : Projector Y)

lemma augment (z : Normal X) : eps _ (F.p z) = eps _ z := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init x xs =>
    cases xs with
    | nil => rw [F.point]
    | cons y ys =>
      exact (level_eps (F.deg (gen_degree x (y::ys))) (Nat.succ_pos _)).trans
        (eps_higher _ _ _).symm

def weave : Bil X Y (Normal (X × Y)) where
  toFun x := (pair (F.p x)).comp G.p
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

lemma weave_val (a : Normal X) (b : Normal Y) :
    weave F G a b = pair (F.p a) (G.p b) := rfl

lemma weave_d : Defect (d _) (weave F G) 0 := by
  intro n a ha b
  rw [weave_val,weave_val,weave_val,pair_leibniz (F.deg ha),F.chain,G.chain]
  simp

lemma weave_point (x : X) (y : Y) :
    aw (weave F G) (simplex [(x,y)]) = simplex [(x,y)] := by
  rw [aw_point,weave_val,F.point,G.point,pair_point,induced_simplex]
  rfl

lemma weave_degree {z : Normal (X × Y)} (h : z ∈ level (X × Y) n) :
    aw (weave F G) z ∈ level (X × Y) n := by
  apply map_of_span _ h
  rintro _ ⟨l,e,_,rfl⟩
  rw [aw_simplex]
  apply cut_control _ _ e (S:=Set.univ) (T:=Set.univ) (fun _ _ => ⟨trivial,trivial⟩)
  intro i j k a u b v
  rw [←k]
  exact pair_level (F.deg u) (G.deg v)

lemma weave_generates (L : AddSubgroup (Normal (X × Y)))
    (h : ∀ a b, pair (F.p a) (G.p b) ∈ L) (z : Normal (X × Y)) :
    aw (weave F G) z ∈ L := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg];exact L.neg_mem ih
  | add _ _ ih ik => rw [map_add];exact L.add_mem ih ik
  | init p ps =>
    rw [aw_simplex]
    exact cut_control _ _ (S:=Set.univ) (T:=Set.univ) (n:=ps.length)
      rfl (fun _ _ => ⟨trivial,trivial⟩) (fun _ _ _ a _ b _ => h a b)

lemma weave_square (z : Normal (X × Y)) :
    aw (weave F G) (aw (weave F G) z) = aw (weave F G) z := by
  let L := (aw (weave F G) - AddMonoidHom.id _).ker
  suffices h : aw (weave F G) z ∈ L from sub_eq_zero.mp h
  refine weave_generates F G L (fun a b => ?_) z
  exact sub_eq_zero.mpr (by
    change aw (weave F G) (pair (F.p a) (G.p b)) = pair (F.p a) (G.p b)
    rw [retract,weave_val,F.square,G.square])

def join : Projector (X × Y) where
  p := aw (weave F G)
  chain z := (Defect.aw_chain (f:=weave F G) (g:=0) (D:=d _) (weave_d F G) z).trans (by rw [aw_zero,add_zero])
  point p := weave_point F G p.1 p.2
  deg h := weave_degree F G h
  square := weave_square F G

lemma join_pair (a : Normal X) (b : Normal Y) :
    (join F G).p (pair a b) = pair (F.p a) (G.p b) := retract (weave F G) a b

end Projector
end FiniteOrderTools.Refinement.Tuples
