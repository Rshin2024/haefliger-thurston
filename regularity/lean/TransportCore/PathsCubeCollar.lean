import TransportCore.PathsCubeDrawCost

/-!
# A bounded-incidence collar

The old vertex labels remain present during each axis homotopy.
At the final residual cone the fresh apex is protected by a static
grid coordinate. All incidence factors are independent of M.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {X Y : Type} {w d : ℕ}

lemma reindex_price {P : List X → Prop} {Q : List Y → Prop} {z : Raw X}
    (e : ListCost P (allot w d) z) {f : X → Y} (g : Y → X) (b : Function.LeftInverse g f)
    (a : ∀ l, P l → Q (l.map f)) : ListCost Q (allot w d) (reindex f z) := by
  have h : ListCost Q (allot (1*w) (1*d)) (reindex f z) := by
    apply e.shift _ 1 1 g
    intro l u
    rw [reindex_word]
    refine Paid.single (a l u) ?_
    intro i
    cases i with
    | none => exact le_rfl
    | some y =>
      rw [rate_one,one_mul,charge,charge,ticket_fee,ticket_fee]
      by_cases r : y ∈ l.map f
      · rw [ite_eq_left r]
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp r
        rw [b x,ite_eq_left hx]
      rw [ite_eq_right r];exact Nat.zero_le _
  rwa [one_mul,one_mul] at h

namespace Cube
variable {n M : ℕ} {p : X → ℕ} {l : List X}

def collarW (d M : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => priceDraw (n+1) d * (M*(growth M)^n) + collarW d M n

def collarD (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => priceDraw (n+1) d * (2*5^n) + collarD d n

def pop (x : Node X) : Node X := (x.1.dropLast,x.2)
lemma pop_pad : Function.LeftInverse (pop (X:=X)) pad := by intro x;simp [pop,pad]

lemma bridge_price (a : ∀ x ∈ l, p x ≤ M) (h : l ≠ []) (n : ℕ) :
    ListCost (Family l n (l.length+1))
      (allot (collarW (l.length+1) M n) (collarD (l.length+1) n)) (bridge p n (word l)) := by
  induction n with
  | zero =>
    rw [bridge,AddMonoidHom.zero_apply];exact Paid.empty
  | succ n ih =>
    rw [bridge_next,collarW,collarD,← ticket_add]
    refine (realize_cost (homotopy_price a h n)).add (reindex_price ih pop pop_pad ?_)
    intro u e
    refine ⟨by rw [List.length_map,e.1],?_⟩
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    exact ⟨by simp [pad,(e.2 t ht).1],(e.2 t ht).2⟩

abbrev Label := ℕ ⊕ Option ℤ
def old : ℕ → Label := Sum.inl
def center : Label := Sum.inr none
def tag (t : ℤ) : Label := Sum.inr (some t)
def recover : Label → ℕ
  | .inl x => x
  | .inr _ => 0

def see (d : ℕ) (v : Node Label) : Finset ℕ :=
  match v.2 with
  | .inl x => {x}
  | .inr _ => scan d v.1

lemma see_size (n : ℕ) (v : Node Label) : (see (n+1) v).card ≤ n+1 := by
  rcases v with ⟨g,x|t⟩
  · simp [see]
  exact scan_size _ _

def Related (l : List ℕ) (u : List (Node Label)) :=
  u.length=l.length+1 ∧ ∀ v ∈ u, ∃ x ∈ see l.length v, x ∈ l

lemma bridge_related {l : List ℕ} (a : ∀ x ∈ l, x ≤ M) (h : l ≠ []) :
    ListCost (Related l) (allot (collarW (l.length+1) M l.length)
      (collarD (l.length+1) l.length)) (reindex (send old) (bridge id l.length (word l))) := by
  refine reindex_price (bridge_price (p:=id) a h l.length) (send recover) (fun _ => rfl) ?_
  intro u e
  refine ⟨by rw [List.length_map,e.1],?_⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  exact ⟨t.2,Finset.mem_singleton_self _,(e.2 t ht).2⟩

lemma gather_related {l : List ℕ} {q : Piece l.length ℕ} (e : Represents id l M q) :
    ListCost (Related l) (rate (priceDraw l.length (l.length+1)) (priceDraw l.length (l.length+1))
      (fun v : Node Label => {v.1}) (toll q))
      (render _ (odd (gather center old) _ (piece q))) := by
  rcases q with ⟨c,_|⟨x,xs⟩⟩
  · exact False.elim (e.present rfl)
  rw [piece,odd_single,sign_natural,gather,AddMonoidHom.comp_apply,reindex_word,List.map_cons,
    coneRaw_cons]
  apply Paid.signed
  have b : c.dim+(x::xs).length=l.length := e.degree
  have u : c.dim<l.length := by rw [List.length_cons] at b;omega
  refine draw_emit (d:=l.length+1) ?_ ?_
  · simp only [List.length_cons,List.length_map] at *
    omega
  intro r hr
  refine ⟨?_,?_⟩
  · rw [hr.1,List.length_cons,List.length_cons,List.length_map]
    change c.dim + (xs.length+1+1) = l.length+1
    rw [List.length_cons] at b;omega
  intro v hv
  obtain ⟨corner,t⟩ := hr.2 v hv
  rcases List.mem_cons.mp t with a|t
  · have eq : see l.length v = scan l.length v.1 := by rw [see,a];rfl
    rw [eq]
    obtain ⟨z,hz,w⟩ := e.retained u _ corner
    exact ⟨_,scan_hit corner.length w,hz⟩
  have q : v.2 ∈ (x::xs).map old := t
  obtain ⟨z,hz,p⟩ := List.mem_map.mp q
  have eq : see l.length v = {z} := by rw [see,← p];rfl
  exact ⟨z,by rw [eq];simp,e.inherited hz⟩

def dropW (n M : ℕ) := priceDraw n (n+1)*(growth M)^n
def dropD (n : ℕ) := priceDraw n (n+1)*5^n

lemma drop_price {l : List ℕ} (a : ∀ x ∈ l, x ≤ M) (h : l ≠ []) :
    ListCost (Related l) (allot (dropW l.length M) (dropD l.length))
      (drop id center old l.length (word l)) := by
  rw [drop_val]
  exact (project_price (p:=id) a h l.length).shift
    ((render _).comp (odd (gather center old) _)) _ _ Prod.fst (fun _ e => gather_related e)

end Cube
end FiniteOrderTools.Paths
