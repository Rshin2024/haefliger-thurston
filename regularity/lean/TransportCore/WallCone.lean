import TransportCore.WallCut

/-! Cone recursion for the splitting and shuffle operations. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {A : Type} [AddCommGroup A]

lemma aw_cone (φ : Bil X Y A) (x : X) (y : Y) (z : Normal (X × Y)) :
    aw φ (cone (x,y) z) =
      φ (simplex [x]) (cone y (induced Prod.snd z)) + aw (liftX φ x) z := by
  induction z using normal_induction with
  | zero => simp
  | init p ps =>
    rw [cone_simplex,aw_simplex,cut,induced_simplex,List.map_cons,List.map_cons,cone_simplex,aw_simplex]
  | neg _ ih => simp only [map_neg,ih];abel
  | add _ _ ih ik => simp only [map_add,ih,ik];abel

lemma shuffle_empty (xs : List X) (ys : List Y) :
    emptyWeight _ (shuffle xs ys) = 0 := by
  cases xs <;> cases ys <;> simp [shuffle_cons]

lemma cone_shuffle (x : X) (y : Y) (a : List X) (b : List Y) :
    cone (x,y) (pair (simplex a) (simplex b)) = q _ (prepend (x,y) (shuffle a b)) := by
  rw [pair_simplex,cone_q,coneRaw_apply,shuffle_empty,map_zero,sub_zero]

lemma pair_rec (x : X) (y : Y) (xs : List X) (ys : List Y)
    (h : 0 < xs.length + ys.length) :
    pair (simplex (x::xs)) (simplex (y::ys)) =
    cone (x,y) (pair (simplex xs) (simplex (y::ys)) +
      sign _ xs.length (pair (simplex (x::xs)) (simplex ys))) := by
  have u : terminal (Z:=X × Y) xs ys = 0 := by
    cases xs <;> cases ys <;> simp_all [terminal]
  rw [map_add,sign_natural,cone_shuffle,cone_shuffle,pair_simplex,shuffle_cons,u,
    add_zero,map_add,sign_natural,map_add,sign_natural]

lemma proj_snd (x x' : X) (xs : List X) (b : Normal Y) :
    induced Prod.snd (pair (simplex (x::x'::xs)) b) = 0 := by
  let f := fun _ : X => ()
  have t := pair_natural f (id : Y → Y) (simplex (x::x'::xs)) b
  rw [induced_simplex,List.map_cons,List.map_cons,show f x' = f x from rfl,
    simplex_degenerate (.repeated _ _),map_zero,AddMonoidHom.zero_apply] at t
  have p := congrArg (induced (Prod.snd : Unit × Y → Y)) t.symm
  rw [induced_comp,map_zero] at p
  exact p

lemma single_pair (x : X) (b : Normal Y) :
    pair (simplex [x]) b = induced (fun y => (x,y)) b := by
  induction b using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [ih,ik]
  | init y ys =>
    rw [←pair_as_mix,symmetry Prod.mk (gen_degree x []) (gen_degree y ys),List.length_nil,
      zero_mul,sign_zero,mix,pair_point,induced_comp]
    rfl

lemma proj_point (x : X) (b : Normal Y) :
    induced Prod.snd (pair (simplex [x]) b) = b := by
  rw [single_pair,induced_comp];exact induced_id b

end FiniteOrderTools.Refinement.Tuples
