import TransportCore.WallPrimitive

/-! Clusters are admissible sets of entries of a tuple. They only
need to be closed under products after one increase of the index. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

structure Menu (P : Price) where
  depth : ℕ → ℕ
  plus : ∀ k, depth k + 1 ≤ depth (k+1)
  times : ∀ k, depth k + depth k ≤ depth (k+1)
  faces : ∀ k, depth k + 1 ≤ P.w k
  shuffles : ∀ k i j, i ≤ depth k → j ≤ depth k → (i+j).choose i ≤ P.w k

lemma Menu.mono (Q : Menu P) : Monotone Q.depth :=
  monotone_nat_of_le_succ fun i => (Nat.le_succ _).trans (Q.plus i)

structure Cluster (G : Type) [Monoid G] where
  good : ℕ → Set G → Prop
  unit : ∀ k, ∃ S, good k S ∧ 1 ∈ S
  weaken : ∀ {k r S}, k ≤ r → good k S → good r S
  mult : ∀ {k S T}, good k S → good k T →
    ∃ W, good (k+1) W ∧ ∀ a ∈ S, ∀ b ∈ T, a*b ∈ W

namespace Cluster
variable (C : Cluster G) (Q : Menu P)

def point (k : ℕ) (a : Normal G) :=
  ∃ S n, C.good k S ∧ n ≤ Q.depth k ∧ atom S n a

lemma point_weaken {a : Normal G} (e : k ≤ j) (h : C.point Q k a) :
    C.point Q j a := by
  obtain ⟨_,_,u,v,w⟩ := h
  exact ⟨_,_,C.weaken e u,v.trans (Q.mono e),w⟩

lemma point_unit (k : ℕ) : C.point Q k 1 := by
  obtain ⟨S,c,e⟩ := C.unit k
  exact ⟨S,0,c,Nat.zero_le _,[1],rfl,fun _ h => (List.mem_singleton.mp h).symm ▸ e,rfl⟩

lemma point_d {a : Normal G} (h : C.point Q k a) :
    Terms (C.point Q (k+1)) (P.w k) (d G a) := by
  obtain ⟨S,n,u,v,w⟩ := h
  cases n with
  | zero =>
    obtain ⟨l,e,_,rfl⟩ := w
    rw [d_bottom (simplex_grade e)]
    exact Terms.empty
  | succ n =>
    apply (d_limited w).enlarge ((Nat.succ_le_succ v).trans (Q.faces k)) |>.relax
    exact fun _ b => ⟨_,_,C.weaken (Nat.le_succ _) u,
      (Nat.le_of_succ_le v).trans (Q.mono (Nat.le_succ _)),b⟩

lemma point_product {a b : Normal G} (h : C.point Q k a) (e : C.point Q k b) :
    Terms (C.point Q (k+1)) (P.w k) (a*b) := by
  obtain ⟨S,i,u,hi,xs,hx,ux,rfl⟩ := h
  obtain ⟨T,j,v,hj,ys,hy,uy,rfl⟩ := e
  obtain ⟨W,bw,hw⟩ := C.mult u v
  have f := (pair_count xs ys i j hx hy ux uy).enlarge (Q.shuffles k i j hi hj)
  apply f.change (induced (fun p : G × G => p.1 * p.2))
  rintro _ ⟨l,hl,bl,rfl⟩
  rw [induced_simplex]
  refine ⟨W,i+j,bw,(Nat.add_le_add hi hj).trans (Q.times _),_,
    by rw [List.length_map,hl],?_,rfl⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact hw _ (bl a ha).1 _ (bl a ha).2

def pool : Pool P (ringData G) where
  atom := C.point Q
  weaken := C.point_weaken Q
  unit := C.point_unit Q
  d _ _ := C.point_d Q
  mul _ _ _ := C.point_product Q

end Cluster
end FiniteOrderTools.Wall.Tuples
