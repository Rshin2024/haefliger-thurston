import TransportCore.PathsCubeLast

/-! Simultaneous bounds for the mixed cube and residual simplex model. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {X : Type} {n M w d : ℕ} {g : List ℕ} {c : Cell n}

abbrev Piece (n : ℕ) (X : Type) := Cell n × List X

def piece (q : Piece n X) : Grid n (Raw X) := single q.1 (word q.2)

def toll (q : Piece n X) := ticket q.1.uses

abbrev Pieces (P : Piece n X → Prop) := Paid piece P toll

def extendCost (w d : ℕ) (c : Cell n) : Budget (List ℕ) :=
  rate w d (fun g : List ℕ => {g.dropLast}) (ticket c.uses)

@[simp] lemma extend_width (w d : ℕ) (c : Cell n) : extendCost w d c none = w := by
  rw [extendCost,rate_width,ticket_width,mul_one]

lemma extend_fee (w d : ℕ) (c : Cell n) (g : List ℕ) :
    extendCost w d c (some g) = if c.uses g.dropLast then d else 0 := by
  rw [extendCost,rate_one,ticket_fee];split <;> simp

lemma extend_le {w' d' : ℕ} (a : w ≤ w') (b : d ≤ d') (c : Cell n) :
    extendCost w d c ≤ extendCost w' d' c := by
  intro y
  cases y with
  | none => rwa [extend_width,extend_width]
  | some g => rw [extend_fee,extend_fee];split <;> first | assumption | exact le_rfl

lemma extend_add (w d w' d' : ℕ) (c : Cell n) :
    extendCost w d c + extendCost w' d' c = extendCost (w+w') (d+d') c := by
  funext y
  cases y with
  | none => rw [Pi.add_apply,extend_width,extend_width,extend_width]
  | some g => rw [Pi.add_apply,extend_fee,extend_fee,extend_fee];split <;> simp

lemma extension_one {P : Piece (n+1) X → Prop} {l : List X} {t : Cell 1}
    (a : P (c.put t,l)) : Pieces P (extendCost 1 1 c) (single (c.put t) (word l)) := by
  refine Paid.single (t:=(c.put t,l)) a ?_
  intro y
  cases y with
  | none => rw [extend_width]; exact le_rfl
  | some g =>
    change ticket (c.put t).uses (some g) ≤ _
    rw [ticket_fee,extend_fee]
    split
    · rename_i h;rw [ite_eq_left (Cell.put_old h)]
    · exact Nat.zero_le _

lemma extension_segment {P : Piece (n+1) X → Prop} {l : List X} {i : ℕ}
    (a : i ≤ M) (b : ∀ j < i, P (c.put (.edge j .unit),l)) :
    Pieces P (extendCost M 2 c) (tile c (segment i (word l))) := by
  rw [segment_sum,map_sum]
  let cost := fun j => ticket (c.put (.edge j .unit)).uses
  refine (Paid.sum (Finset.range i) (c:=cost) ?_).raise ?_
  · intro j hj
    rw [tile_edge]
    exact Paid.one (b j (Finset.mem_range.mp hj))
  intro y
  rw [Finset.sum_apply]
  cases y with
  | none => simpa [cost] using a
  | some g =>
    rw [extend_fee]
    split
    · let S : Finset ℕ := {g.getLastD 0,g.getLastD 0-1}
      have w : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      calc
        _ = ∑ j ∈ Finset.range i ∩ S, cost j (some g) := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro j hj hu
          rw [show cost j (some g) = _ from ticket_fee _ g,ite_eq_right]
          exact fun e => hu (Finset.mem_inter.mpr ⟨hj,Cell.edge_end e⟩)
        _ ≤ ∑ _ ∈ Finset.range i ∩ S, 1 :=
          Finset.sum_le_sum fun j _ => ticket_bounded _ (some g)
        _ ≤ 2 := by
          simp only [Finset.sum_const,smul_eq_mul,mul_one]
          exact (Finset.card_le_card Finset.inter_subset_right).trans w
    · rename_i h
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (mt (Cell.put_old (c:=c) (t:=.edge j .unit) (g:=g)) h)

structure Located (l : List X) (d : ℕ) (q : Piece n X) : Prop where
  inherited : q.2 ⊆ l
  present : q.2 ≠ []
  degree : q.1.dim+q.2.length=d

structure Represents (p : X → ℕ) (l : List X) (M : ℕ) (q : Piece n X) : Prop
    extends Located l l.length q where
  bounded : q.1.fits M
  retained : q.1.dim < n → ∀ g, q.1.uses g → ∃ x ∈ l, p x ∈ g

variable {p : X → ℕ} {l r : List X}

lemma Represents.stationary (e : Represents p l M (c,r)) {x : X} (a : x ∈ l) (b : p x ≤ M) :
    Represents p l M (c.put (.point (p x) .unit),r) := by
  refine ⟨⟨e.inherited,e.present,?_⟩,Cell.put_fits e.bounded ⟨b,trivial⟩,?_⟩
  · change (c.put _).dim+r.length=_
    rw [Cell.put_dim,dim_point,dim_unit,add_zero];exact e.degree
  intro _ g h
  obtain ⟨u,j,rfl,_,v⟩ := Cell.put_uses h
  obtain ⟨_,t,_⟩ := v
  exact ⟨x,a,List.mem_append.mpr (.inr (List.mem_singleton.mpr (List.cons.inj t).1.symm))⟩

lemma Represents.moving {x y : X} (e : Represents p l M (c,x::y::r)) {i : ℕ} (b : i < M) :
    Represents p l M (c.put (.edge i .unit),y::r) := by
  refine ⟨⟨fun _ h => e.inherited (List.mem_cons_of_mem _ h),List.cons_ne_nil _ _,?_⟩,
    Cell.put_fits e.bounded ⟨b,trivial⟩,?_⟩
  · have t : c.dim+(x::y::r).length=l.length := e.degree
    change (c.put _).dim+(y::r).length=_
    rw [Cell.put_dim,dim_edge,dim_unit]
    rw [List.length_cons] at t
    omega
  intro u g h
  change (c.put (.edge i .unit)).dim < _ at u
  rw [Cell.put_dim,dim_edge,dim_unit] at u
  obtain ⟨v,j,rfl,s,_⟩ := Cell.put_uses h
  obtain ⟨a,ha,w⟩ := e.retained (by change c.dim<n;omega) v s
  exact ⟨a,ha,List.mem_append.mpr (.inl w)⟩

lemma Located.sweep {d : ℕ} (e : Located l d (c,r)) (i : ℕ) :
    Located l (d+1) (c.put (.edge i .unit),r) := by
  refine ⟨e.inherited,e.present,?_⟩
  have t : c.dim+r.length=d := e.degree
  change (c.put _).dim+r.length=_
  rw [Cell.put_dim,dim_edge,dim_unit];omega

end FiniteOrderTools.Paths.Cube
