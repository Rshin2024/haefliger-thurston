import TransportCore.AssemblyArrays
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Pi

/-!
# Bounded incidence and the finite matching argument

The labels of a diagram need not have globally bounded fibers over an
endpoint. All estimates below are on the current admissible support.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

variable {I P E J K : Type}

/-- At each position, at most N active labels use it. -/
def Incidence (touch : I → P → Prop) (S : Set I) (N : ℕ) : Prop :=
  ∀ p, ∃ t : Finset I, t.card ≤ N ∧ ∀ i ∈ S, touch i p → i ∈ t

def Bounded (touch : I → P → Prop) (S : Set I) := ∃ N, Incidence touch S N

namespace Incidence

variable {S T : Set I} {touch : I → P → Prop} {n m : ℕ}

lemma smaller (h : Incidence touch S n) (a : T ⊆ S) : Incidence touch T n := by
  intro p
  obtain ⟨t,b,e⟩ := h p
  exact ⟨t,b,fun i hi => e i (a hi)⟩

lemma union (h : Incidence touch S n) (k : Incidence touch T m) :
    Incidence touch (S ∪ T) (n+m) := by
  classical
  intro p
  obtain ⟨s,b,e⟩ := h p
  obtain ⟨t,c,f⟩ := k p
  refine ⟨s ∪ t,(Finset.card_union_le s t).trans (Nat.add_le_add b c),?_⟩
  intro i hi ti
  exact Finset.mem_union.mpr (hi.imp (fun u => e i u ti) (fun u => f i u ti))

/-- An expansion with at most m terms per input label and no new
positions costs a factor m, even for a countably infinite diagram. -/
lemma expand (h : Incidence touch S n) (src : E → I) {A : Set E}
    (orig : ∀ e ∈ A, src e ∈ S)
    (width : ∀ i, ∃ t : Finset E, t.card ≤ m ∧ ∀ e ∈ A, src e = i → e ∈ t)
    {use : E → P → Prop} (old : ∀ e ∈ A, ∀ p, use e p → touch (src e) p) :
    Incidence use A (n*m) := by
  classical
  choose w hw ow using width
  intro p
  obtain ⟨t,ht,et⟩ := h p
  refine ⟨t.biUnion w,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ t, (w i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ t, m := Finset.sum_le_sum (fun i _ => hw i)
      _ = t.card * m := by simp
      _ ≤ _ := Nat.mul_le_mul_right m ht
  · intro e he te
    exact Finset.mem_biUnion.mpr ⟨src e,et _ (orig e he) (old e he p te),ow _ e he rfl⟩

lemma image (h : Incidence touch S n) (f : I → J) {use : J → P → Prop}
    (old : ∀ i ∈ S, ∀ p, use (f i) p → touch i p) : Incidence use (f '' S) n := by
  classical
  intro p
  obtain ⟨t,ht,et⟩ := h p
  refine ⟨t.image f, Finset.card_image_le.trans ht,?_⟩
  rintro _ ⟨i,hi,rfl⟩ e
  exact Finset.mem_image.mpr ⟨i,et _ hi (old i hi _ e),rfl⟩

lemma finite_at (h : Incidence touch S n) (f : I → J) (anchor : J → P)
    (used : ∀ i ∈ S, touch i (anchor (f i))) (j : J) :
    {i | i ∈ S ∧ f i = j}.Finite := by
  obtain ⟨t,_,ht⟩ := h (anchor j)
  refine t.finite_toSet.subset ?_
  rintro i ⟨hi,rfl⟩
  exact ht _ hi (used _ hi)

/-- Rank within a bounded fiber, extended by zero off the fiber. -/
lemma rank (h : Incidence touch S n) :
    ∃ r : P → I → Fin (n+1), ∀ p, Set.InjOn (r p) {i | i ∈ S ∧ touch i p} := by
  classical
  choose t b et using h
  have hb (p : P) : Fintype.card (t p) ≤ n+1 := by
    rw [Fintype.card_coe]
    exact (b p).trans (Nat.le_succ _)
  let r (p : P) (i : I) : Fin (n+1) :=
    if hi : i ∈ t p then Fin.castLE (hb p) (Fintype.equivFin (t p) ⟨i,hi⟩) else 0
  refine ⟨r,?_⟩
  rintro p i ⟨hi,ti⟩ j ⟨hj,tj⟩ e
  dsimp only [r] at e
  rw [dite_eq_left (et p _ hi ti),dite_eq_left (et p _ hj tj)] at e
  exact congrArg Subtype.val ((Fintype.equivFin (t p)).injective ((Fin.castLE_injective _ ) e))

/-- Two endpoint ranks suffice. The third factor is any finite type
of signs, shuffles, or geometric operations required on the pieces. -/
theorem matchings (h : Incidence touch S n) (s : I → J) (t : I → E)
    (p : J → P) (q : E → P)
    (a : ∀ i ∈ S, touch i (p (s i))) (b : ∀ i ∈ S, touch i (q (t i)))
    (kind : I → K) :
    ∃ c : I → (Fin (n+1) × Fin (n+1) × K), ∀ k,
      Set.InjOn s (S ∩ fiber c k) ∧ Set.InjOn t (S ∩ fiber c k) ∧
      ∀ i ∈ S ∩ fiber c k, kind i = k.2.2 := by
  obtain ⟨r,hr⟩ := h.rank
  let c (i : I) := (r (p (s i)) i,r (q (t i)) i,kind i)
  refine ⟨c,fun k => ⟨?_,?_,?_⟩⟩
  · rintro i ⟨hi,ci⟩ j ⟨hj,cj⟩ e
    have v : r (p (s i)) i = r (p (s j)) j := congrArg Prod.fst (Eq.trans ci (Eq.symm cj))
    rw [e] at v
    exact hr _ ⟨hi,by rw [← e]; exact a i hi⟩ ⟨hj,a j hj⟩ v
  · rintro i ⟨hi,ci⟩ j ⟨hj,cj⟩ e
    have v : r (q (t i)) i = r (q (t j)) j :=
      congrArg (fun k => k.2.1) (Eq.trans ci (Eq.symm cj))
    rw [e] at v
    exact hr _ ⟨hi,by rw [← e]; exact b i hi⟩ ⟨hj,b j hj⟩ v
  · exact fun _ h => congrArg (fun k => k.2.2) h.2

end Incidence

variable {G H V W : Type} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup V] [AddCommGroup W]

/-- One endpoint of an edge. A missing endpoint uses the zero action. -/
structure Leg (I J G H : Type) [AddCommGroup G] [AddCommGroup H] where
  endpoint : I → J
  act : I → G →+ H

namespace Leg

variable (F : Leg I J G H)

def FiniteAt (S : Set I) : Prop := ∀ j, {i | i ∈ S ∧ F.endpoint i = j}.Finite

/-- The infinite-fiber branch is irrelevant on admissible supports. -/
def inputs (S : Set I) (j : J) : Finset I := by
  classical
  exact if h : {i | i ∈ S ∧ F.endpoint i = j}.Finite then h.toFinset else ∅

lemma mem_inputs {S : Set I} (h : F.FiniteAt S) (i : I) (j : J) :
    i ∈ F.inputs S j ↔ i ∈ S ∧ F.endpoint i = j := by
  classical
  unfold inputs
  rw [dite_eq_left (h j)]
  exact Set.Finite.mem_toFinset _

lemma FiniteAt.mono {F : Leg I J G H} {S T : Set I} (h : F.FiniteAt S)
    (e : T ⊆ S) : F.FiniteAt T :=
  fun j => (h j).subset (fun _ a => ⟨e a.1,a.2⟩)

def gather (S : Set I) : (I → G) →+ (J → H) where
  toFun x j := ∑ i ∈ F.inputs S j, F.act i (x i)
  map_zero' := by ext j; simp
  map_add' _ _ := by ext j; simp [Finset.sum_add_distrib]

lemma gather_apply (S : Set I) (x : I → G) (j : J) :
    F.gather S x j = ∑ i ∈ F.inputs S j, F.act i (x i) := rfl

lemma partition {S : Set I} (h : F.FiniteAt S) [Fintype K] (c : I → K) (x : I → G) :
    F.gather S x = ∑ k, F.gather (S ∩ fiber c k) x := by
  classical
  funext j
  rw [Finset.sum_apply,F.gather_apply,← Finset.sum_fiberwise _ c]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F.gather_apply]
  congr 1
  ext i
  rw [Finset.mem_filter,F.mem_inputs h,F.mem_inputs (h.mono Set.inter_subset_left)]
  simp only [Set.mem_inter_iff,fiber,Set.mem_ofPred_eq]
  tauto

lemma reindex {S : Set I} (h : F.FiniteAt S) (inj : Set.InjOn F.endpoint S)
    {i : I} (hi : i ∈ S) (x : I → G) :
    F.gather S x (F.endpoint i) = F.act i (x i) := by
  have eq : F.inputs S (F.endpoint i) = {i} := by
    ext j
    rw [F.mem_inputs h,Finset.mem_singleton]
    exact ⟨fun a => inj a.1 hi a.2,by rintro rfl; exact ⟨hi,rfl⟩⟩
  rw [gather_apply,eq,Finset.sum_singleton]

/-- Qualitative local hypotheses on a matching. The first assertion
is made before projection, so it keeps the simultaneous witnesses.
The second is the ordinary vertical face identity at each slot. -/
structure Allowed (L : Slots I G V) (R : Slots J H W) (S : Set I) : Prop where
  finite : F.FiniteAt S
  preserves : ∀ n, ∀ z ∈ L.X.chain n, ∃ w ∈ R.X.chain n,
    R.eval w = F.gather S (L.eval z)
  commutes : ∀ n, ∀ z ∈ L.X.chain n, ∀ i ∈ S,
    R.d (F.endpoint i) (F.act i (L.eval z i)) = F.act i (L.d i (L.eval z i))

variable {F : Leg I J G H} {L : Slots I G V} {R : Slots J H W} {S : Set I}

def Allowed.face (h : F.Allowed L R S) : ChainMap L.Q R.Q where
  f := F.gather S
  grade n := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.preserves n _ hz
  commute n := by
    rintro _ ⟨z,hz,rfl⟩
    funext j
    change R.d j (F.gather S (L.eval z) j) = F.gather S (coord L.d (L.eval z)) j
    rw [gather_apply,map_sum,gather_apply]
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨a,rfl⟩ := (F.mem_inputs h.finite i j).mp hi
    exact h.commutes n z hz i a

end Leg

end
end FiniteOrderTools.Assembly
