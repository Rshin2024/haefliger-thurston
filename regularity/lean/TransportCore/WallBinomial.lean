import TransportCore.WallTerms

/-! Exact binomial occurrence estimate for the shuffle in two factors. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {S : Set X} {T : Set Y} {x : X} {y : Y} {a : Normal X}

lemma limited_cone (hx : x ∈ S) (h : Limited S n k a) :
    Limited S (n+1) k (cone x a) := by
  apply h.change
  rintro _ ⟨l,e,v,rfl⟩
  cases l with
  | nil => simp at e
  | cons z zs =>
    rw [cone_simplex]
    refine ⟨x::z::zs,by rw [List.length_cons,e],fun u hu => ?_,rfl⟩
    exact (List.mem_cons.mp hu).elim (fun eq => eq.symm ▸ hx) (v u)

lemma limited_right {xs : List X} (hy : y ∈ T) (e : xs.length = n+1)
    (h : ∀ u ∈ xs, u ∈ S) :
    Limited (S ×ˢ T) n 1 (pair (simplex xs) (simplex [y])) := by
  rw [pair_point,induced_simplex]
  refine .single ⟨_,by rw [List.length_map,e],?_,rfl⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact ⟨h _ hx,hy⟩

lemma limited_left {ys : List Y} (hx : x ∈ S) (e : ys.length = n+1)
    (h : ∀ v ∈ ys, v ∈ T) :
    Limited (S ×ˢ T) n 1 (pair (simplex [x]) (simplex ys)) := by
  rw [single_pair,induced_simplex]
  refine .single ⟨_,by rw [List.length_map,e],?_,rfl⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact ⟨hx,h _ hy⟩

theorem pair_count (xs : List X) (ys : List Y) (i j : ℕ)
    (u : xs.length = i+1) (v : ys.length = j+1)
    (h : ∀ x ∈ xs, x ∈ S) (p : ∀ y ∈ ys, y ∈ T) :
    Limited (S ×ˢ T) (i+j) ((i+j).choose i) (pair (simplex xs) (simplex ys)) := by
  match i,j with
  | 0,j =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp u
    rw [zero_add,Nat.choose_zero_right]
    exact limited_left (h x (List.mem_cons_self ..)) v p
  | i+1,0 =>
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp v
    rw [Nat.add_zero,Nat.choose_self]
    exact limited_right (p y (List.mem_cons_self ..)) u h
  | i+1,j+1 =>
    cases xs with
    | nil => simp at u
    | cons x xs =>
      cases ys with
      | nil => simp at v
      | cons y ys =>
        have a := pair_count xs (y::ys) i (j+1) (Nat.succ.inj u) v
          (fun z hz => h _ (List.mem_cons_of_mem x hz)) p
        have b := pair_count (x::xs) ys (i+1) j u (Nat.succ.inj v)
          h (fun z hz => p _ (List.mem_cons_of_mem y hz))
        rw [show i+1+j = i+(j+1) by omega] at b
        rw [pair_rec x y xs ys (by have := Nat.succ.inj u;omega),
          show i+1+(j+1) = (i+(j+1))+1 by omega,Nat.choose_succ_succ']
        exact limited_cone (show (x,y) ∈ S ×ˢ T from
          ⟨h _ (List.mem_cons_self ..),p _ (List.mem_cons_self ..)⟩)
          (a.add (b.signed _))
termination_by i+j
decreasing_by all_goals omega

theorem limited_pair {i j : ℕ} {b : Normal Y}
    (h : Limited S n i a) (p : Limited T m j b) :
    Limited (S ×ˢ T) (n+m) (i * (j * (n+m).choose n)) (pair a b) := by
  apply h.binary p
  rintro _ ⟨xs,u,hx,rfl⟩ _ ⟨ys,v,hy,rfl⟩
  exact pair_count xs ys n m u v hx hy

end FiniteOrderTools.Refinement.Tuples
