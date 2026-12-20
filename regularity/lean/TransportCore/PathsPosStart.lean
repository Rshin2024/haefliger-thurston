import TransportCore.PathsPosStep

/-!
# Distinct initial positions and the prescribed boundary

Put each signed old occurrence at a fresh serial in its own stage.
Serial zero is reserved for the input cycle at stage zero.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {A : Type} [AddCommGroup A] {P : A → Prop} {i r k d w m : ℕ} {x : A}

def oldBill (k m w : ℕ) : Budget Address
  | none => w
  | some p => if p.1=k ∧ m<p.2 ∧ p.2 ≤ m+w then 1 else 0

lemma oldBill_add (k m w d : ℕ) :
    oldBill k m w + oldBill k (m+w) d ≤ oldBill k m (w+d) := by
  intro i
  cases i with
  | none => exact le_rfl
  | some p =>
    rw [Pi.add_apply,oldBill,oldBill,oldBill]
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega

lemma oldBill_le {v : ℕ} (h : w ≤ v) : oldBill k m w ≤ oldBill k m v := by
  intro i
  cases i with
  | none => exact h
  | some p => rw [oldBill,oldBill];split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega

lemma oldBill_all (k w : ℕ) : oldBill k 0 w ≤ allot w 1 := by
  intro i
  cases i with
  | none => exact le_rfl
  | some p =>
    rw [oldBill,allot_fee]
    split
    · exact le_rfl
    exact Nat.zero_le _

lemma distribute (e : Terms P w x) (k m : ℕ) :
    ∃ u : Row Address A, pos Address A u = single [] x ∧
      Cost (Located k 0 (m+w) 0) P (oldBill k m w) u := by
  induction e generalizing m with
  | zero => exact ⟨0,by simp,Paid.empty⟩
  | @single a h =>
    let p := (k,m+1)
    refine ⟨single [p] a,pos_point p _,Paid.single (t:=([p],a)) ⟨?_,h⟩ ?_⟩
    · exact ⟨rfl,fun y hy => by
        have b : y=p := List.mem_singleton.mp hy
        subst y;exact ⟨Near.self _ _,le_rfl⟩⟩
    intro t
    cases t with
    | none => exact le_rfl
    | some y =>
      change charge [p] (some y) ≤ oldBill k m 1 (some y)
      rw [charge,ticket_fee,oldBill]
      split
      · rename_i t
        have b := List.mem_singleton.mp t
        subst y;rw [ite_eq_left (show p.1=k ∧ m<p.2 ∧ p.2≤m+1 from
          ⟨rfl,Nat.lt_succ_self _,le_rfl⟩)]
      exact Nat.zero_le _
  | neg _ ih =>
    obtain ⟨u,b,f⟩ := ih m
    exact ⟨-u,by rw [map_neg,b,Finsupp.single_neg],f.neg⟩
  | @add w d a b _ _ ih ik =>
    obtain ⟨u,e,t⟩ := ih m
    obtain ⟨v,g,h⟩ := ik (m+w)
    rw [add_assoc] at h
    exact ⟨u+v,by rw [map_add,e,g,Finsupp.single_add],
      ((t.relax fun _ a => ⟨cap_mono _ (by omega) a.1,a.2⟩).add h).raise (oldBill_add _ _ _ _)⟩
  | enlarge _ a ih =>
    obtain ⟨u,b,h⟩ := ih m
    exact ⟨u,b,(h.relax fun _ p => ⟨cap_mono _ (Nat.add_le_add_left a m) p.1,p.2⟩).raise
      (oldBill_le a)⟩

namespace Stage
variable (S : Stage A) {M : ℕ → ℕ} {u : ℕ → A}

def initial (x : A) : ℕ → A := fun i => if i = 0 then x else 0
def seed (x : A) := place [((0,0):Address)] (initial x)
def given (d : ℕ) : ℕ → ℕ := fun _ => d

lemma seed_cost (e : Terms (S.face 0 r) d x) :
    S.Next r 0 0 d (given d) (seed x) := by
  intro i
  change Bound i 0 d 0 d _ (single [(0,0)] (if i=0 then x else 0))
  by_cases h : i=0
  · subst i
    rw [ite_eq_left rfl]
    have a : (d • (allot 1 1 : Budget Address)) = allot d d := by
      funext t;rw [Pi.smul_apply,smul_eq_mul];cases t <;> simp
    rw [Bound,← a]
    apply priced_terms e (singleAddHom [(0,0)])
    intro y g
    refine Paid.single (t:=([(0,0)],y)) ⟨?_,g⟩ (ticket_bounded _)
    exact ⟨rfl,fun p hp => by
      have w : p=((0,0):Address) := List.mem_singleton.mp hp
      subst p;exact ⟨Near.self _ _,Nat.zero_le _⟩⟩
  rw [ite_eq_right h,Finsupp.single_zero];exact Paid.empty

lemma seed_delta (h : S.d x = 0) : S.delta Address (seed x) = 0 := by
  rw [seed,delta_place]
  have a : S.raw (initial x) = 0 := by
    funext k
    rw [raw_eval,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [jump_val,initial]
    split
    · rw [h,map_zero]
    rw [map_zero,map_zero]
  rw [a]
  funext k;exact Finsupp.single_zero _

lemma initial_step (e : ∀ i, Terms (S.item i (r+1)) (M i) (u i)) :
    ∃ y, S.Ready (r+1) 0 0 1 M y ∧ faces Address A y = place [] u := by
  choose y h b using fun i => distribute (e i) i 0
  refine ⟨y,fun i => ?_,funext h⟩
  have t := b i
  rw [zero_add] at t
  exact t.raise (oldBill_all _ _)

def startD (d : ℕ) := d + S.raiseD 1
def startLimit (d : ℕ) (M : ℕ → ℕ) := given d + S.raiseLimit M

theorem discrepancy (e : ∀ i, Terms (S.item i (r+1)) (M i) (u i))
    (b : S.raw u = initial x) (a : Terms (S.face 0 r) d x) (c : S.d x = 0) :
    ∃ y, S.Ready (r+1) 0 0 1 M y ∧ faces Address A y = place [] u ∧
      let v := seed x - S.delta Address y
      S.Next r 0 S.reach (S.startD d) (S.startLimit d M) v ∧
      faces Address A v = 0 ∧ S.delta Address v = 0 := by
  obtain ⟨y,r,h⟩ := S.initial_step e
  refine ⟨y,r,h,?_,?_,?_⟩
  · have t := (S.seed_cost a).add (S.delta_next r).neg
    rw [zero_add,add_zero] at t
    rw [sub_eq_add_neg];exact t
  · rw [map_sub,S.faces_delta,h,S.delta_place,b,seed,faces_place,sub_self]
  · rw [map_sub,S.seed_delta c,S.delta_sq (S.ready_at r),sub_zero]

end Stage
end FiniteOrderTools.Paths.Pos
