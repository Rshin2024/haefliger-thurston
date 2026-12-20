import TransportCore.WallCone

/-! Every normalized biadditive operation is recovered by applying
Alexander–Whitney to a shuffle. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {A : Type} [AddCommGroup A]

lemma proj_head (xs : List X) (y : Y) (ys : List Y) :
    cone y (induced Prod.snd (pair (simplex xs) (simplex (y::ys)))) = 0 := by
  match xs with
  | [] => simp
  | [x] => rw [proj_point,cone_simplex,simplex_degenerate (.repeated ..)]
  | x::x'::zs => rw [proj_snd,map_zero]

theorem cut_shuffle (φ : Bil X Y A) (xs : List X) (ys : List Y) :
    aw φ (pair (simplex xs) (simplex ys)) = φ (simplex xs) (simplex ys) := by
  match xs,ys with
  | [],_ => simp
  | _::_,[] => simp
  | [x],[y] =>
    rw [pair_point,induced_simplex,List.map_singleton,aw_point]
  | [x], y::z::zs =>
    rw [pair_rec x y [] (z::zs) (by simp),List.length_nil,sign_zero,simplex_nil,map_zero,
      AddMonoidHom.zero_apply,zero_add,aw_cone,proj_point,cone_simplex,
      cut_shuffle (liftX φ x) [x] (z::zs),liftX_apply,cone_simplex,
      simplex_degenerate (.repeated ..),map_zero,AddMonoidHom.zero_apply,add_zero]
  | x::x'::zs,y::ys =>
    rw [pair_rec x y (x'::zs) ys (by rw [List.length_cons];omega),aw_cone,
      map_add (induced _),sign_natural,proj_snd,map_zero,add_zero,proj_head,map_zero,zero_add,
      map_add,sign_natural,cut_shuffle (liftX φ x) (x'::zs) (y::ys),
      cut_shuffle (liftX φ x) (x::x'::zs) ys,liftX_apply,liftX_apply,cone_simplex,
      cone_simplex,simplex_degenerate (.repeated ..),map_zero,AddMonoidHom.zero_apply,map_zero,
      add_zero]
termination_by xs.length + ys.length

theorem retract (φ : Bil X Y A) (a : Normal X) (b : Normal Y) :
    aw φ (pair a b) = φ a b := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | init x xs =>
    induction b using normal_induction with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]
    | add _ _ ih ik => simp only [map_add,ih,ik]
    | init y ys => exact cut_shuffle φ _ _

end FiniteOrderTools.Refinement.Tuples
