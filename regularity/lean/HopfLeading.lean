import HopfPolynomial

/-!
# The leading term of a group commutator

In addition to the polynomial model, this argument uses exactly the
degree-two coefficient of BCH. All longer brackets are unrestricted.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open WeightedCE

def quadraticPair : Term → Term → ℚ
  | .first, .second => 1
  | .second, .first => -1
  | _, _ => 0

def quadratic : Terms → ℚ
  | [] => 0
  | (c,u,v)::ts => c * quadraticPair u v + quadratic ts

def Normalized (ts : Terms) : Prop := quadratic ts = 1/2

lemma normalized_of_tail {ts : Terms} (h : ∀ t ∈ ts, quadraticPair t.2.1 t.2.2 = 0) :
    Normalized ((1/2,.first,.second)::ts) := by
  have aux : quadratic ts = 0 := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨c,u,v⟩ := t
      have hu : quadraticPair u v = 0 := h _ (List.mem_cons_self ..)
      rw [quadratic, hu, mul_zero, zero_add]
      exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
  rw [Normalized,quadratic,aux,quadraticPair,mul_one,add_zero]

variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H]
  {I J : Submodule ℚ L} {x y : L}

/-- The ideal J becomes central modulo I. -/
def CentralMod (J I : Submodule ℚ L) := ∀ z : L, ∀ w ∈ J, ⁅z,w⁆ ∈ I

lemma CentralMod.left (h : CentralMod J I) {z : L} (hz : z ∈ J) (w : L) : ⁅z,w⁆ ∈ I := by
  rw [← lie_skew]
  exact I.neg_mem (h _ _ hz)

variable (s : Stable J) (c : CentralMod J I)
include s c

lemma quadratic_pair (h : ⁅x,y⁆ ∈ J) (u v : Term) :
    ⁅u.eval x y,v.eval x y⁆ - quadraticPair u v • ⁅x,y⁆ ∈ I := by
  have a (p q : Term) : (Term.bracket p q).eval x y ∈ J :=
    pair_mem s h (term_mem s h p) (term_mem s h q)
  cases u with
  | bracket u v =>
    simp [quadraticPair]
    exact c.left (a u v) _
  | first =>
    cases v with
    | first => simp [Term.eval,quadraticPair]
    | second => simp [Term.eval,quadraticPair]
    | bracket u v =>
      simp [quadraticPair]
      exact c _ _ (a u v)
  | second =>
    cases v with
    | first => rw [Term.eval,Term.eval,quadraticPair,neg_smul,one_smul,lie_skew,sub_self]
               exact I.zero_mem
    | second => simp [Term.eval,quadraticPair]
    | bracket u v =>
      simp [quadraticPair]
      exact c _ _ (a u v)

lemma correction_leading (h : ⁅x,y⁆ ∈ J) (ts : Terms) :
    correction x y ts - quadratic ts • ⁅x,y⁆ ∈ I := by
  induction ts with
  | nil => simp [correction,quadratic]
  | cons t ts ih =>
    obtain ⟨q,u,v⟩ := t
    rw [correction,quadratic,add_smul,add_sub_add_comm,mul_smul,← smul_sub]
    exact I.add_mem (I.smul_mem q (quadratic_pair s c h u v)) ih

lemma antisymmetric_leading {ts : Terms} (ht : Normalized ts) (h : ⁅x,y⁆ ∈ J) :
    law ts x y - law ts y x - ⁅x,y⁆ ∈ I := by
  have h' : ⁅y,x⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem h
  have e := I.sub_mem (correction_leading s c h ts) (correction_leading s c h' ts)
  have q : quadratic ts • ⁅x,y⁆ - quadratic ts • ⁅y,x⁆ = ⁅x,y⁆ := by
    rw [← lie_skew y x, smul_neg, sub_neg_eq_add, ← add_smul, show quadratic ts = 1/2 from ht]
    norm_num
  rw [sub_sub_sub_comm,q] at e
  rw [law,law,add_comm y x,add_sub_add_left_eq_sub]
  exact e

def commLog (ts : Terms) (x y : L) := law ts (law ts x y) (-law ts y x)

lemma commLog_leading (si : Stable I) {ts : Terms} (ht : Normalized ts) (h : ⁅x,y⁆ ∈ J) :
    commLog ts x y - ⁅x,y⁆ ∈ I := by
  have h' : ⁅y,x⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem h
  have hd : law ts x y - law ts y x ∈ J := by
    rw [law,law,add_comm y x,add_sub_add_left_eq_sub]
    exact J.sub_mem (correction_mem s h _) (correction_mem s h' _)
  have hb : ⁅law ts x y,-law ts y x⁆ ∈ I := by
    have e := c.left hd (-law ts y x)
    rwa [sub_lie,lie_neg (law ts y x), lie_self, neg_zero, sub_zero] at e
  rw [commLog,law,← sub_eq_add_neg,add_sub_right_comm]
  exact I.add_mem (antisymmetric_leading s c ht h) (correction_mem si hb _)

omit s c in
open scoped commutatorElement in
lemma Model.comm_exp (M : Model L H) (x y : L) :
    M.exp (commLog M.terms x y) = ⁅M.exp x,M.exp y⁆ := by
  rw [commLog,M.product,M.exp_neg,M.product,M.product,mul_inv_rev,← mul_assoc]
  rfl

end HaefligerThurston.Hopf
