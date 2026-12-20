import TransportCore.WallAdjust

/-! Fixed-degree count for the comparison and subgroups defined by
separate coordinate constraints. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


namespace Projector

def cost (m : ℕ) : ℕ → ℕ
  | 0 => 1+m^0
  | n+1 => 1+m^(n+1)+(n+2)*cost m n

def constant : ℕ → ℕ
  | 0 => 2
  | n+1 => 2 + (n+2)*constant n

theorem cost_le (m n : ℕ) : cost m n ≤ constant n * (m+1)^n := by
  induction n with
  | zero => simp [cost,constant]
  | succ n ih =>
    rw [cost,constant,Nat.add_mul 2,mul_assoc (n+2)]
    apply Nat.add_le_add
    · have a : 1 ≤ (m+1)^(n+1) := Nat.one_le_pow _ _ (by omega)
      have b : m^(n+1) ≤ (m+1)^(n+1) := Nat.pow_le_pow_left (Nat.le_succ m) (n+1)
      omega
    · exact Nat.mul_le_mul_left _ (ih.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

variable {F : Projector X} {S : Set X}

lemma Controlled.on_generator (h : Controlled F S m) (t : List X)
    (e : t.length = n+1) (l : ∀ x ∈ t, x ∈ S) :
    Limited S (n+1) (cost m n) (F.adjust (n+1) (simplex t)) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp e
    have p : atom S 0 (simplex [x]) := ⟨_,rfl,l,rfl⟩
    rw [adjust.eq_2,conify_gen,remainder_eq,adjust_zero,sub_zero,cost]
    exact limited_cone (l _ (List.mem_cons_self ..)) ((Terms.single p).sub (h _ _ p))
  | succ n ih =>
    obtain _|⟨x,xs⟩ := t
    · simp at e
    have p : atom S (n+1) (simplex (x::xs)) := ⟨_,e,l,rfl⟩
    rw [adjust.eq_2,conify_gen,remainder_eq,cost]
    apply limited_cone (l _ (List.mem_cons_self ..))
    apply ((Terms.single p).sub (h _ _ p)).sub
    apply (d_limited p).map
    rintro _ ⟨w,hw,hv,rfl⟩
    exact ih w hw hv

theorem Controlled.adjust (h : Controlled F S m) {z : Normal X} (v : Limited S n k z) :
    Limited S (n+1) (k*(constant n * (m+1)^n)) (F.adjust (n+1) z) := by
  apply v.map
  rintro _ ⟨t,e,l,rfl⟩
  exact (h.on_generator t e l).enlarge (cost_le _ _)

end Projector
end FiniteOrderTools.Refinement.Tuples
