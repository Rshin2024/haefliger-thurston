import HigherRealBarFaces

/-! Integer multiplicities are realized as finite signed occurrences.
Expanding a template costs exactly the fixed template length per input
occurrence, uniformly in the arity after substitution. -/

noncomputable section
namespace HaefligerThurston.IntegralBar
open Finsupp

abbrev ListOf (G : Type) (n : ℕ) := List (Bool × (Fin n → G))

variable {G H : Type} {n : ℕ}

def sum : ListOf G n → Chains ℤ G n
  | [] => 0
  | (b,x)::xs => (if b then gen ℤ x else -gen ℤ x) + sum xs

lemma sum_append (u v : ListOf G n) : sum (u++v) = sum u + sum v := by
  induction u with
  | nil => simp [sum]
  | cons h t ih => obtain ⟨b,x⟩ := h;rw [List.cons_append,sum,ih,sum,add_assoc]

def signed (b : Bool) (w : ListOf G n) : ListOf G n :=
  w.map fun t => (if b then t.1 else !t.1,t.2)

lemma sum_signed (b : Bool) (w : ListOf G n) :
    sum (signed b w) = if b then sum w else -sum w := by
  induction w with
  | nil => cases b <;> simp [signed,sum]
  | cons h w ih =>
    obtain ⟨a,x⟩ := h
    change sum ((if b then a else !a,x)::signed b w) = _
    rw [sum,ih,sum]
    cases b <;> cases a <;> simp [add_comm]

lemma sum_replicate (b : Bool) (x : Fin n → G) (c : ℕ) :
    sum (List.replicate c (b,x)) = c • (if b then gen ℤ x else -gen ℤ x) := by
  induction c with
  | zero => simp [sum]
  | succ c ih => rw [List.replicate_succ,sum,ih,succ_nsmul,add_comm]

lemma sum_surjective (v : Chains ℤ G n) : ∃ w : ListOf G n, sum w = v := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨[],rfl⟩
  | add x y h k =>
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,rfl⟩ := k
    exact ⟨u++v,sum_append _ _⟩
  | single x c =>
    cases c with
    | ofNat a =>
      exact ⟨List.replicate a (true,x),by simp [sum_replicate,gen,smul_single]⟩
    | negSucc a =>
      exact ⟨List.replicate (a+1) (false,x),by
        simp [sum_replicate,gen,smul_single,←single_neg,Int.negSucc_eq]⟩

variable [Group G] [Group H]

def send (f : G →* H) (u : ListOf G n) : ListOf H n :=
  u.map fun t => (t.1,f ∘ t.2)

lemma send_sum (f : G →* H) (u : ListOf G n) : sum (send f u) = push f (sum u) := by
  induction u with
  | nil => simp [send,sum]
  | cons h t ih =>
    obtain ⟨a,x⟩ := h
    change sum ((a,f ∘ x)::send f t) = _
    rw [sum,sum,ih,map_add]
    split <;> simp only [map_neg,push_gen]

namespace Tower
variable (D : Tower) {j : ℕ}

def expand (P : ListOf (D.G n n) (n+1)) :
    ListOf (D.X j) n → ListOf (D.G n j) (n+1)
  | [] => []
  | (b,x)::w => signed b (IntegralBar.send (D.send n x) P) ++ expand P w

theorem expand_eq (P : ListOf (D.G n n) (n+1)) (w : ListOf (D.X j) n) :
    sum (D.expand P w) = D.applyAt (sum P) j (sum w) := by
  induction w with
  | nil => simp [expand,sum]
  | cons h t ih =>
    obtain ⟨b,x⟩ := h
    rw [expand,sum_append,sum_signed,send_sum,ih,sum,map_add]
    split <;> simp only [map_neg,apply_gen]

theorem expand_length (P : ListOf (D.G n n) (n+1)) (w : ListOf (D.X j) n) :
    (D.expand P w).length = w.length * P.length := by
  induction w with
  | nil => simp [expand]
  | cons h t ih =>
    obtain ⟨b,x⟩ := h
    rw [expand,List.length_append,ih,List.length_cons,Nat.succ_mul,add_comm]
    simp only [signed,IntegralBar.send,List.length_map]

theorem finite (P : D.Value n) :
    ∃ t : ListOf (D.G n n) (n+1), sum t = P ∧
      ∀ j, ∀ w : ListOf (D.X j) n,
        sum (D.expand t w) = D.applyAt P j (sum w) ∧
        (D.expand t w).length = w.length * t.length := by
  obtain ⟨t,h⟩ := sum_surjective P
  exact ⟨t,h,fun j w => ⟨by rw [D.expand_eq,h],D.expand_length _ _⟩⟩

end Tower
end HaefligerThurston.IntegralBar
