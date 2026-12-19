import HopfLocal

/-!
# Finite support and word-length control of every local replacement

A bound refers to products of a fixed number of auxiliary elements
and their inverses. No global closure of a small neighborhood is used.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped Classical

variable {G X : Type} [Group G]

inductive Bounded (A : G → Prop) : ℕ → G → Prop
  | one : Bounded A 0 1
  | var {g : G} : A g → Bounded A 1 g
  | mul {i j : ℕ} {g h : G} : Bounded A i g → Bounded A j h → Bounded A (i+j) (g*h)
  | inv {i : ℕ} {g : G} : Bounded A i g → Bounded A i g⁻¹
  | mono {i j : ℕ} {g : G} : Bounded A i g → i ≤ j → Bounded A j g

def RowIn (A : G → Prop) (w : Word G) := ∀ e ∈ w, A e.1 ∧ A e.2

def Supports (S : Finset X) (K : ℕ) (w : FreeGroup X) : Prop :=
  ∀ {G : Type} [Group G] (A : G → Prop) (z : X → G), (∀ x ∈ S, A (z x)) →
    Bounded A K (FreeGroup.lift z w) ∧
    ∀ y : X → G, (∀ x ∈ S, y x = z x) → FreeGroup.lift y w = FreeGroup.lift z w

lemma Supports.mono {S T : Finset X} {n m : ℕ} {w : FreeGroup X}
    (h : Supports S n w) (e : S ⊆ T) (k : n ≤ m) : Supports T m w := by
  intro G _ A z hz
  obtain ⟨a,b⟩ := h A z (fun x hx => hz x (e hx))
  exact ⟨a.mono k, fun y hy => b y (fun x hx => hy x (e hx))⟩

theorem finite_word (w : FreeGroup X) : ∃ S K, Supports S K w := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    refine ⟨∅,0,?_⟩
    intro G _ A z _
    rw [map_one]
    exact ⟨.one,fun y _ => map_one _⟩
  | of x =>
    refine ⟨{x},1,?_⟩
    intro G _ A z hz
    rw [FreeGroup.lift_apply_of]
    exact ⟨.var (hz x (Finset.mem_singleton_self _)), fun y hy => by
      rw [FreeGroup.lift_apply_of]; exact hy _ (Finset.mem_singleton_self _)⟩
  | inv_of x h =>
    obtain ⟨S,K,H⟩ := h
    refine ⟨S,K,?_⟩
    intro G _ A z hz
    obtain ⟨b,e⟩ := H A z hz
    rw [map_inv]
    exact ⟨b.inv,fun y hy => by rw [map_inv,e y hy]⟩
  | mul u v hu hv =>
    obtain ⟨S,m,H⟩ := hu
    obtain ⟨T,n,I⟩ := hv
    refine ⟨S∪T,m+n,?_⟩
    intro G _ A z hz
    obtain ⟨b,e⟩ := (H.mono Finset.subset_union_left le_rfl) A z hz
    obtain ⟨c,f⟩ := (I.mono Finset.subset_union_right le_rfl) A z hz
    rw [map_mul]
    exact ⟨b.mul c,fun y hy => by rw [map_mul,e y hy,f y hy]⟩

theorem finite_list (l : List (FreeGroup X)) :
    ∃ S K, ∀ w ∈ l, Supports S K w := by
  induction l with
  | nil => exact ⟨∅,0,by simp⟩
  | cons w l ih =>
    obtain ⟨S,n,h⟩ := finite_word w
    obtain ⟨T,m,k⟩ := ih
    refine ⟨S∪T,max n m,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.mono Finset.subset_union_left (le_max_left _ _)
    · exact Supports.mono (k _ hx) Finset.subset_union_right (le_max_right _ _)

def Supported (S : Finset X) (K : ℕ) (l : Word (FreeGroup X)) :=
  RowIn (Supports S K) l

lemma finite_row (l : Word (FreeGroup X)) : ∃ S K, Supported S K l := by
  obtain ⟨S,K,h⟩ := finite_list (l.map Prod.fst ++ l.map Prod.snd)
  refine ⟨S,K,?_⟩
  intro p hp
  exact ⟨h _ (List.mem_append_left _ (List.mem_map_of_mem hp)),
    h _ (List.mem_append_right _ (List.mem_map_of_mem hp))⟩

lemma Supported.mono {S T : Finset X} {n m : ℕ} {w : Word (FreeGroup X)}
    (h : Supported S n w) (e : S ⊆ T) (k : n ≤ m) : Supported T m w :=
  fun p hp => ⟨(Supports.mono (h p hp).1 e k),(Supports.mono (h p hp).2 e k)⟩

lemma Supported.congr {S : Finset X} {K : ℕ} {w : Word (FreeGroup X)}
    (h : Supported S K w) {z y : X → G} (e : ∀ x ∈ S, y x = z x) :
    onWord (FreeGroup.lift y) w = onWord (FreeGroup.lift z) w := by
  apply List.map_congr_left
  intro p hp
  have b (v) (hv : Supports S K v) :=
    (hv (fun _ => True) z (fun _ _ => trivial)).2 y e
  exact Prod.ext (b _ (h p hp).1) (b _ (h p hp).2)

lemma Supported.bound {S : Finset X} {K : ℕ} {w : Word (FreeGroup X)}
    (h : Supported S K w) {z : X → G} {A : G → Prop} (e : ∀ x ∈ S, A (z x)) :
    RowIn (Bounded A K) (onWord (FreeGroup.lift z) w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨((h q hq).1 A z e).1,((h q hq).2 A z e).1⟩

/-- One small source per pair, plus a finite list of conjugators. -/
def Marked (T : FreeGroup X → Prop) (E C : List (FreeGroup X)) (w : Word (FreeGroup X)) :=
  (∀ e ∈ E, T e) ∧ ∀ p ∈ w, ∃ c ∈ C, ∃ e ∈ E, p.1 = c*e*c⁻¹ ∨ p.2 = c*e*c⁻¹

lemma marks {T : FreeGroup X → Prop} {w : Word (FreeGroup X)} (h : Mixed T w) :
    ∃ E C, Marked T E C w := by
  induction w with
  | nil => exact ⟨[],[],by simp [Marked]⟩
  | cons p w ih =>
    obtain ⟨E,C,hE,hC⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have ep : ∃ c e, T e ∧ (p.1 = c*e*c⁻¹ ∨ p.2 = c*e*c⁻¹) := by
      rcases h p (List.mem_cons_self ..) with ⟨c,e,he,hp⟩|⟨c,e,he,hp⟩
      · exact ⟨c,e,he,Or.inl hp⟩
      · exact ⟨c,e,he,Or.inr hp⟩
    obtain ⟨c,e,he,hp⟩ := ep
    refine ⟨e::E,c::C,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact he
      · exact hE _ hr
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨c,List.mem_cons_self ..,e,List.mem_cons_self ..,hp⟩
      · obtain ⟨a,ha,b,hb,hq⟩ := hC q hq
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hq⟩

def SmallSide (T : G → Prop) (w : Word G) := ∀ p ∈ w, T p.1 ∨ T p.2

lemma Marked.small {T : FreeGroup X → Prop} {E C : List (FreeGroup X)}
    {w : Word (FreeGroup X)} {K : ℕ} {S : Finset X} {z : X → G}
    {A tiny small : G → Prop} (h : Marked T E C w) (hc : ∀ c ∈ C, Supports S K c)
    (hv : ∀ x ∈ S, A (z x)) (he : ∀ e ∈ E, tiny (FreeGroup.lift z e))
    (action : ∀ c e, Bounded A K c → tiny e → small (c*e*c⁻¹)) :
    SmallSide small (onWord (FreeGroup.lift z) w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨c,hc',e,he',eq⟩ := h.2 _ hq
  have k := action _ _ ((hc c hc') A z hv).1 (he e he')
  have f (u : FreeGroup X) (hu : u = c*e*c⁻¹) : small (FreeGroup.lift z u) := by
    rw [hu,map_mul,map_mul,map_inv]
    exact k
  exact eq.imp (f _) (f _)

end HaefligerThurston.Hopf.Rewrite
