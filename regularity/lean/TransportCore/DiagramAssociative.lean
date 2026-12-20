import TransportCore.DiagramShuffle

/-! Strict associativity and units before restricting the operations
to smooth controlled occurrences. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


lemma reassociate (x : Normal X) (y : Normal Y) (z : Normal Z) :
    induced (fun t : (X × Y) × Z => (t.1.1,t.1.2,t.2)) (pair (pair x y) z) =
      pair x (pair y z) := by
  have t := associative Prod.mk (fun p : X × Y => fun z : Z => (p.1,p.2,z))
    Prod.mk Prod.mk (fun _ _ _ => rfl) x y z
  rw [pair_as_mix,pair_as_mix,pair_as_mix] at t
  exact t

def rightMul (π : G →* A) (x : Chains π) : Chains π →+ Chains π :=
  (AddMonoidHom.eval x).comp (shuffle π)

lemma prod_assoc (x y z : Chains π) :
    shuffle π (shuffle π x y) z = shuffle π x (shuffle π y z) := by
  induction x using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | init n F =>
    induction y using Diagram.induction with
    | zero => simp
    | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
    | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
    | init m H =>
      induction z using Diagram.induction with
      | zero => simp
      | add _ _ ih ik => simp only [map_add,ih,ik]
      | neg _ ih => simp only [map_neg,ih]
      | init k K =>
        rw [shuffle_draw,shuffle_draw,shuffle_draw,shuffle_draw,Family.join_assoc,
          draw_pull,reassociate]

def vertex (π : G → A) (g : G) :=
  draw (Family.point π Unit g) (simplex [()])

lemma one_left (x : Chains π) : shuffle π (vertex π 1) x = x := by
  induction x using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => rw [map_add,ih,ik]
  | neg _ ih => rw [map_neg,ih]
  | init k F =>
    rw [vertex,shuffle_draw,single_pair,Family.one_left,draw_pull,induced_comp]
    exact congrArg (draw F) (induced_id _)

lemma one_right (x : Chains π) : shuffle π x (vertex π 1) = x := by
  induction x using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => rw [map_add,AddMonoidHom.add_apply,ih,ik]
  | neg _ ih => rw [map_neg,AddMonoidHom.neg_apply,ih]
  | init k F =>
    rw [vertex,shuffle_draw,pair_point,Family.one_right,draw_pull,induced_comp]
    exact congrArg (draw F) (induced_id _)

end FiniteOrderTools.Diagram
