import TameWord
import HopfCost

/-! Uniform treatment of actual partial products and of all bounded
free expressions in the finite types of replacement. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open scoped commutatorElement
variable {G : Type} [Group G]

def flatten (w : Word G) := w.flatMap fun e => [e.1,e.2,e.1⁻¹,e.2⁻¹]

lemma flat_count (w : Word G) : (flatten w).length = 4*w.length := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change ([e.1,e.2,e.1⁻¹,e.2⁻¹] ++ flatten w).length = _
    simp only [List.length_append,List.length_cons,List.length_nil,ih]
    omega

lemma flat_val (w : Word G) : (flatten w).prod = val w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change ([e.1,e.2,e.1⁻¹,e.2⁻¹] ++ flatten w).prod = _
    rw [List.prod_append,ih,val]
    simp [commutatorElement_def,mul_assoc]

def OrInverse (A : G → Prop) (g : G) := A g ∨ A g⁻¹

lemma flat_in {A : G → Prop} {u : Word G} (h : RowIn A u) :
    ∀ g ∈ flatten u, OrInverse A g := by
  intro g hg
  obtain ⟨e,he,m⟩ := List.mem_flatMap.mp hg
  have a := h _ he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact .inl a.1
  · exact .inl a.2
  · exact .inr (by rw [inv_inv];exact a.1)
  · exact .inr (by rw [inv_inv];exact a.2)

lemma letters {A : G → Prop} {k : ℕ} {g : G} (h : Bounded A k g) :
    ∃ w : List G, w.length ≤ k ∧ w.prod = g ∧ ∀ x ∈ w, OrInverse A x := by
  induction h with
  | one => exact ⟨[],le_rfl,rfl,fun _ h => False.elim (by simp at h)⟩
  | @var g h =>
    refine ⟨[g],le_rfl,by simp,fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    exact .inl h
  | mul _ _ ih ik =>
    obtain ⟨a,ha,ea,h⟩ := ih
    obtain ⟨b,hb,eb,k⟩ := ik
    exact ⟨a++b,by rw [List.length_append];omega,by rw [List.prod_append,ea,eb],
      fun x hx => (List.mem_append.mp hx).elim (h x) (k x)⟩
  | inv _ ih =>
    obtain ⟨a,ha,ea,h⟩ := ih
    refine ⟨a.reverse.map Inv.inv,by simpa using ha,?_,?_⟩
    · rw [←ea,List.prod_inv_reverse,List.map_reverse]
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rcases h _ (List.mem_reverse.mp hy) with u|u
      · exact .inr (by rw [inv_inv];exact u)
      · exact .inl u
  | mono _ he ih =>
    obtain ⟨a,ha,h⟩ := ih
    exact ⟨a,ha.trans he,h⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {A : Diff E → Prop} {n m : ℕ} {a M : ℝ}

theorem list_bound (l : List (Diff E)) (len : l.length ≤ m)
    (h : ∀ g ∈ l, OrInverse A g)
    (u : ∀ g, A g → gauge g 1 ≤ a ∧ gauge g (n+1) ≤ M)
    (ha : 0 < a) (hm : a ≤ M) (k : (m+1:ℝ)*wordCost n*a ≤ 1) :
    gauge l.prod (n+1) ≤ m * wordCost n * M := by
  have q := wordCost_ge n
  have hp := ha.trans_le hm
  apply (word n ha hm l (fun g hg => (h _ hg).imp (u g) (u g⁻¹)) ?_).trans
  · gcongr
  · apply le_trans _ k
    gcongr

theorem row_bound (l : Word (Diff E)) (len : l.length ≤ m)
    (h : RowIn A l)
    (u : ∀ g, A g → gauge g 1 ≤ a ∧ gauge g (n+1) ≤ M)
    (ha : 0 < a) (hm : a ≤ M) (k : ((4*m:ℕ)+1:ℝ)*wordCost n*a ≤ 1) :
    gauge (val l) (n+1) ≤ (4*m:ℕ) * wordCost n * M := by
  rw [←flat_val]
  apply list_bound (m:=4*m) _ _ (flat_in h) u ha hm k
  rw [flat_count]
  exact Nat.mul_le_mul_left _ len

end HaefligerThurston.Tame
