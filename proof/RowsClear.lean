import RowsCarry

/-! First collect all mixed pairs, then eliminate each by a bounded
change using its small side. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open scoped commutatorElement
variable {G : Type} [Group G] {A N : G → Prop} {M : G × G → Prop}
  {active : G → G → G → Prop} {S : G → Word G} {B : Book} {W : ℕ}

/-- Exactly the number of mixed pairs after processing a principal row. -/
def mixedLength (B : Book) (m : ℕ) := B.d + B.block * m + B.d

namespace Allowed
variable (d : Allowed B A N M active S)
include d

theorem collect (u : Word G) (hu : RowIn A u) (f : Follows active 1 u)
    (z : val u = 1) (hw : mixedLength B u.length + B.w ≤ W) :
    ∃ v : Word G, v.length = mixedLength B u.length ∧ (∀ y ∈ v, M y) ∧
      Route B.rules A W ((1+u.length+1) * budget B.rules W) u v := by
  obtain ⟨l,hl,hm,hr⟩ := d.steps.start
  have bound : l.length + B.block*u.length + B.w ≤ W := by
    unfold mixedLength at hw
    omega
  have h₀ := d.carry_safe 1 hm d.start hu bound
  have pre : Safe A W ([]++([]:Word G)++u) := by
    simp only [List.nil_append];exact ⟨by
      have : u.length ≤ B.block * u.length := Nat.le_mul_of_pos_left _ (block_ge _)
      omega,hu⟩
  have i := replacement (R:=B.rules) d.identity (by simp [Book.rules]) hr pre
    (show Safe A W ([]++(l++S 1)++u) by simpa using h₀)
  simp only [List.nil_append] at i
  obtain ⟨v,hv,hvm,p⟩ := d.carry l u 1 hm d.start hu f bound
  rw [z,one_mul] at p
  obtain ⟨t,ht,hmt,hs⟩ := d.steps.stop
  have last : ∀ y ∈ v++t, M y :=
    fun y h => (List.mem_append.mp h).elim (hvm y) (hmt y)
  have he : (v++t).length = mixedLength B u.length := by
    rw [List.length_append,hv,hl,ht];rfl
  have a : Safe A W (v++S 1++[]) := by
    rw [List.append_nil]
    refine ⟨?_,(clean_cat ..).mpr ⟨d.safe_mixed hvm,d.start⟩⟩
    rw [List.length_append,d.steps.width]
    unfold mixedLength at hw;omega
  have b : Safe A W (v++t++[]) := by
    rw [List.append_nil]
    exact ⟨by omega,d.safe_mixed last⟩
  have j := replacement (R:=B.rules) d.identity (by simp [Book.rules]) hs a b
  rw [List.append_nil,List.append_nil] at j
  refine ⟨_,he,last,?_⟩
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact (i.append p).append j

lemma clean_next {l : Word G} (h : RowIn N l) : RowIn A l :=
  fun _ k => ⟨d.final _ (h _ k).1,d.final _ (h _ k).2⟩

theorem clear (p u : Word G) (hp : RowIn N p) (hu : ∀ y ∈ u, M y)
    (hw : p.length + (2*B.J+1)*u.length ≤ W) :
    ∃ v : Word G, v.length = p.length + 2*B.J*u.length ∧ RowIn N v ∧
      Route B.rules A W (u.length * budget B.rules W) (p++u) v := by
  induction u generalizing p with
  | nil =>
    refine ⟨p,by simp,hp,?_⟩
    simp only [List.append_nil]
    exact Route.idle d.identity ⟨by omega,d.clean_next hp⟩
  | cons x u ih =>
    obtain ⟨l,hl,hn,e⟩ := d.steps.remove x (hu x (List.mem_cons_self ..))
    have k : ∃ r ∈ B.rules, Uses r A [x] l :=
      e.elim (fun h => ⟨B.right,by simp [Book.rules],h⟩)
        (fun h => ⟨B.left,by simp [Book.rules],h⟩)
    obtain ⟨r,hr,he⟩ := k
    have h' : ∀ y ∈ u, M y := fun y h => hu y (List.mem_cons_of_mem _ h)
    have q : RowIn N (p++l) := (clean_cat ..).mpr ⟨hp,hn⟩
    rw [List.length_cons,Nat.mul_succ] at hw
    have z : (p++l).length + (2*B.J+1)*u.length ≤ W := by rw [List.length_append,hl];omega
    have a : Safe A W (p++[x]++u) := by
      rw [List.append_assoc,List.singleton_append]
      refine ⟨?_,(clean_cat ..).mpr ⟨d.clean_next hp,d.safe_mixed hu⟩⟩
      rw [List.length_append,List.length_cons]
      rw [Nat.add_mul,one_mul] at hw
      omega
    have b : Safe A W (p++l++u) := by
      refine ⟨?_,(clean_cat ..).mpr ⟨d.clean_next q,d.safe_mixed h'⟩⟩
      rw [List.length_append]
      rw [Nat.add_mul,one_mul] at z
      omega
    have s := replacement d.identity hr he a b
    rw [List.append_assoc,List.singleton_append] at s
    obtain ⟨v,hv,hN,t⟩ := ih _ q h' z
    refine ⟨v,?_,hN,?_⟩
    · rw [hv,List.length_append,hl,List.length_cons,Nat.mul_succ];omega
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact s.append t

end Allowed
end HaefligerThurston.Rows
