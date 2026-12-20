import TransportCore.WallUnit

/-! Functorial differential identity for the Alexander–Whitney map.
The same induction works for maps with a prescribed chain defect. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {A : Type} [AddCommGroup A] {f g : Bil X Y A} {D : A →+ A}

def Defect (D : A →+ A) (f g : Bil X Y A) :=
  ∀ {i : ℕ} {a : Normal X}, a ∈ level X i → ∀ b : Normal Y,
    D (f a b) = f (d X a) b + sign _ i (f a (d Y b)) + g a b

lemma Defect.down (h : Defect D f g) (x : X) :
    Defect (-D) (liftX f x) (atUnit f x - f - liftX g x) := by
  intro i a ha b
  have u := cone_supported (Set.mem_univ x) ha
  simp only [liftX_apply,AddMonoidHom.neg_apply,AddMonoidHom.sub_apply,atUnit_apply]
  rw [h u,d_cone,sign_succ]
  simp only [map_sub,AddMonoidHom.sub_apply]
  abel

lemma Defect.coned (h : Defect D f g) (x : X) (y : Y) (z : Normal (X × Y))
    (ih : (-D) (aw (liftX f x) z) = aw (liftX f x) (d _ z) +
      aw (atUnit f x - f - liftX g x) z) :
    D (aw f (cone (x,y) z)) = aw f (d _ (cone (x,y) z)) + aw g (cone (x,y) z) := by
  rw [AddMonoidHom.neg_apply,aw_minus,aw_minus,aw_unit] at ih
  have B := h (gen_degree x []) (cone y (induced Prod.snd z))
  rw [d_point,map_zero,AddMonoidHom.zero_apply,List.length_nil,sign_zero,zero_add,
    d_cone,eps_map,induced_chain,unit_value,map_sub,map_sub,map_zsmul] at B
  rw [aw_cone,aw_cone,d_cone,unit_value,map_sub,map_sub,map_zsmul,aw_point,
    aw_cone,map_add,B]
  rw [show D (aw (liftX f x) z) =
      -(aw (liftX f x) (d _ z) +
        (f (simplex [x]) (induced Prod.snd z) - aw f z - aw (liftX g x) z))
      by rw [←ih,neg_neg]]
  abel

lemma Defect.words (l : List (X × Y)) (h : Defect D f g) :
    D (aw f (simplex l)) =
      aw f (d _ (simplex l)) + aw g (simplex l) := by
  induction l generalizing f g D with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    cases ps with
    | nil =>
      rw [aw_point,aw_point,d_point,map_zero,zero_add]
      simpa only [d_point,map_zero,AddMonoidHom.zero_apply,sign_zero,zero_add,List.length_nil]
        using h (gen_degree x []) (simplex [y])
    | cons a u =>
      rw [←cone_simplex]
      exact h.coned x y _ (ih (h.down x))

theorem Defect.aw_chain (h : Defect D f g) (z : Normal (X × Y)) :
    D (aw f z) = aw f (d _ z) + aw g z := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih];abel
  | add _ _ ih ik => simp only [map_add,ih,ik];abel
  | init p ps => exact h.words _

def staircase (X Y : Type) := aw (pair (X:=X) (Y:=Y))

theorem staircase_boundary (z : Normal (X × Y)) :
    d _ (staircase X Y z) = staircase X Y (d _ z) := by
  have h : Defect (d (X × Y)) pair 0 :=
    fun ha b => by rw [pair_leibniz ha,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,add_zero]
  exact (h.aw_chain z).trans (by rw [aw_zero,add_zero];rfl)

end FiniteOrderTools.Refinement.Tuples
