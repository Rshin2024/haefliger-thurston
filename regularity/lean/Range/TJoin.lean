import Range.TBase

noncomputable section
namespace HTRange
variable {p B : ℕ}

@[simp] theorem join_zero (B : ℕ) (a : Addr p) : join B a 0 = a := by
  ext i <;> simp [join]

@[simp] theorem zero_join (B : ℕ) (a : Addr p) : join B 0 a = a := by
  ext i <;> simp [join]

theorem join_assoc (B : ℕ) (a b c : Addr p) :
    join B (join B a b) c = join B a (join B b c) := by
  ext i <;> simp [join, Nat.add_assoc, pow_add, Nat.mul_add, Nat.mul_assoc,
    Nat.mul_left_comm]

theorem join_left_cancel (B : ℕ) (a : Addr p) {b c : Addr p}
    (h : join B a b = join B a c) : b = c := by
  have hb : b.1 = c.1 := Nat.add_left_cancel (congrArg Prod.fst h)
  refine Prod.ext hb ?_
  funext i
  have e := congrFun (congrArg Prod.snd h) i
  simp only [join, hb] at e
  exact Nat.add_left_cancel e

theorem join_right_cancel (hB : 0 < B) (c : Addr p) {a b : Addr p}
    (h : join B a c = join B b c) : a = b := by
  refine Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) ?_
  funext i
  have e := congrFun (congrArg Prod.snd h) i
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hB _) (Nat.add_right_cancel e)

namespace Arrow
variable {s t u v : Shape p B}

def id (s : Shape p B) : Arrow s s where
  pos := OrderEmbedding.id _
  w := 0
  eqn v := (zero_join B (s.V v)).symm

def trans (f : Arrow s t) (g : Arrow t u) : Arrow s u where
  pos := g.pos.trans f.pos
  w := join B f.w g.w
  eqn v := by
    change s.V (f.pos (g.pos v)) = _
    rw [f.eqn, g.eqn, join_assoc]

@[simp] theorem trans_pos (f : Arrow s t) (g : Arrow t u) :
    (f.trans g).pos = g.pos.trans f.pos := rfl

@[simp] theorem trans_w (f : Arrow s t) (g : Arrow t u) :
    (f.trans g).w = join B f.w g.w := rfl

@[simp] theorem trans_map (f : Arrow s t) (g : Arrow t u) (a : Addr p) :
    (f.trans g).map a = g.map (f.map a) := (join_assoc B a f.w g.w).symm

@[simp] theorem id_pos (s : Shape p B) : (id s).pos = OrderEmbedding.id _ := rfl
@[simp] theorem id_w (s : Shape p B) : (id s).w = 0 := rfl
@[simp] theorem id_map (s : Shape p B) (a : Addr p) : (id s).map a = a := join_zero B a

end Arrow
end HTRange
