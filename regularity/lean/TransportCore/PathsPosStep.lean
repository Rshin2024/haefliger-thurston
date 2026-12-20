import TransportCore.PathsPosDouble

/-! One controlled step of the position correction. Every stage
uses only the finitely many neighboring stages of the previous step. -/

noncomputable section
namespace FiniteOrderTools.Paths.Pos.Stage
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {A : Type} [AddCommGroup A] {i j k r q w D F R : ℕ}
  {M : ℕ → ℕ} {u : Family Address A} (S : Stage A)

def Ready (r q R D : ℕ) (M : ℕ → ℕ) (z : Family Address A) :=
  ∀ i, Bound i R (M i) q D (S.item i r) (z i)

def Next (r q R D : ℕ) (M : ℕ → ℕ) (z : Family Address A) :=
  ∀ i, Bound i R (M i) q D (S.face i r) (z i)

def neighbors (c : ℕ) (M : ℕ → ℕ) (k : ℕ) := ∑ j ∈ window c k, M j
def raiseLimit (M : ℕ → ℕ) (k : ℕ) := (S.fee+1)*neighbors S.reach M k
def raiseD (D : ℕ) := (2*S.reach + 1)*(S.fee*D)

lemma ready_at (b : S.Ready r q R D M u) (i : ℕ) (l : List Address) :
    Generated (S.item i r) (u i l) := cost_entry (b i) _

lemma next_at (b : S.Next r q R D M u) (i : ℕ) (l : List Address) :
    Generated (S.item i r) (u i l) := cost_entry ((b i).relax
      (P:=fun t => Located i R (M i) q t.1 ∧ S.item i r t.2)
      (fun _ h => ⟨h.1,S.relax i r _ h.2⟩)) _

lemma widen_step (b : S.Ready (r+1) q R D M u) (h : i ∈ window S.reach k) :
    Cost (Located k (S.reach+R) (S.raiseLimit M k) q) (S.face k r)
      (allot (S.fee*M i) (S.fee*D)) (vertical Address (S.jump k) (u i)) := by
  have near := in_window.mp h
  have price : M i ≤ S.raiseLimit M k := by
    have a : M i ≤ neighbors S.reach M k :=
      Finset.single_le_sum (f:=M) (fun _ _ => Nat.zero_le _) h
    rw [raiseLimit,add_mul,one_mul]
    exact a.trans (Nat.le_add_left _ _)
  refine ((b i).vertical (S.jump k) (fun _ t => S.jump_cost t k)).relax ?_
  rintro ⟨l,x⟩ ⟨a,q⟩
  exact ⟨⟨a.1,fun y hy => ⟨near.join (a.2 y hy).1,(a.2 y hy).2.trans price⟩⟩,q⟩

lemma delta_next (b : S.Ready (r+1) q R D M u) :
    S.Next r q (S.reach+R) (S.raiseD D) (S.raiseLimit M) (S.delta Address u) := by
  intro k
  rw [delta_eval]
  refine (Paid.sum (window S.reach k) (fun i h => S.widen_step b h)).raise ?_
  intro p
  rw [Finset.sum_apply]
  cases p with
  | none =>
    simp only [allot_width,← Finset.mul_sum,raiseLimit,neighbors]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  | some p =>
    simp only [allot_fee,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (window_size _ _)

lemma Next.neg {S : Stage A} (e : S.Next r q R D M u) : S.Next r q R D M (-u) :=
  fun i => (e i).neg

lemma Next.signed {S : Stage A} (e : S.Next r q R D M u) (m : ℕ) :
    S.Next r q R D M (sign _ m u) := by
  induction m with
  | zero => exact e
  | succ m ih => rw [sign_succ];exact ih.neg

lemma Next.add {S : Stage A} {D' R' : ℕ} {M' : ℕ → ℕ} {v : Family Address A}
    (e : S.Next r q R D M u) (b : S.Next r q R' D' M' v) :
    S.Next r q (R+R') (D+D') (M+M') (u+v) := by
  intro i
  have x : Bound i (R+R') (M i) q D (S.face i r) (u i) :=
    (e i).relax fun _ t => ⟨radius_mono (Nat.le_add_right _ _) t.1,t.2⟩
  have y : Bound i (R+R') (M' i) q D' (S.face i r) (v i) :=
    (b i).relax fun _ t => ⟨radius_mono (Nat.le_add_left _ _) t.1,t.2⟩
  change Cost (Located i (R+R') (M i+M' i) q) _ (allot (M i+M' i) (D+D')) (u i+v i)
  rw [← ticket_add]
  exact (x.relax fun _ t => ⟨cap_mono _ (Nat.le_add_right _ _) t.1,t.2⟩).add
    (y.relax fun _ t => ⟨cap_mono _ (Nat.le_add_left _ _) t.1,t.2⟩)

lemma correction (b : S.Next r q R D M u) (h : faces Address A u = 0) :
    ∃ v, faces Address A v = u ∧ S.Ready r (q+1) R (Cube.incidence q (S.fee*D))
      (fun k => cap q S.fee R D (M k)) v := by
  have f (i : ℕ) := correct (S.split i r) (b i) (congrFun h i)
  choose v p e using f
  exact ⟨v,funext p,e⟩

end FiniteOrderTools.Paths.Pos.Stage
