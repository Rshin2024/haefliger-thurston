import FiniteDirect.LocalScale

/-! Word lifts determined by a section and a normalized cocycle. -/
noncomputable section
open Filter
open scoped commutatorElement
namespace FiniteOrderTools.Local
open FiniteOrderTools.Summation

variable {G A : Type} [Group G] [AddCommGroup A]

def central_comm (c : G → G → A) (x y : G) : A :=
  c x y - c y x - c ⁅x,y⁆ (y*x)

def central_word (c : G → G → A) : Word G → A
  | [] => 0
  | (x,y)::L => central_comm c x y + central_word c L + c ⁅x,y⁆ (val L)

/-- Every primitive agrees on a commutator with the same explicit value. -/
lemma primitive_comm {c : G → G → A} {f : G → A}
    (h : ∀ x y, f (x*y) = f x + f y + c x y) (x y : G) :
    f ⁅x,y⁆ = central_comm c x y := by
  have eq : ⁅x,y⁆ * (y*x) = x*y := by rw [commutatorElement_def]; group
  have a := h ⁅x,y⁆ (y*x)
  rw [eq,h,h y x] at a
  rw [central_comm,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  calc
    _ = (f ⁅x,y⁆ + (f y + f x + c y x) + c ⁅x,y⁆ (y*x)) - (f x + f y) := by abel
    _ = _ := by rw [← a]; abel

lemma primitive_word {c : G → G → A} {f : G → A} (hf : f 1 = 0)
    (h : ∀ x y, f (x*y) = f x + f y + c x y) (w : Word G) :
    f (val w) = central_word c w := by
  induction w with
  | nil => exact hf
  | cons z w ih =>
    obtain ⟨x,y⟩ := z
    simp only [val,central_word,h,primitive_comm h,ih]

/-- A fixed finite recipe of commutator arguments. Each is a function
on the base group, with no continuity hypothesis. -/
def rowAt (w : Word (G → G)) (x : G) := onWord (fun f => f x) w

namespace Scale
variable {D : Scale G} {c : G → G → A}

def Allowed (D : Scale G) (w : Word (G → G)) (u : ℕ → G) :=
  ∀ t ∈ w, tail (t.1 ∘ u) ∈ D.K ∧ tail (t.2 ∘ u) ∈ D.K

lemma transfer_word (h : D.Chart c) (w : Word (G → G)) (u : ℕ → G) (ok : D.Allowed w u) :
    ∃ L : Word D.K,
      (val L).val = tail (fun i => val (rowAt w (u i))) ∧
      central_word h.extensionLaw.c L = tail (fun i => central_word c (rowAt w (u i))) := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t w ih =>
    obtain ⟨x,y⟩ := t
    obtain ⟨hx,hy⟩ := ok _ (List.mem_cons_self ..)
    obtain ⟨L,hL,hC⟩ := ih (fun t e => ok t (List.mem_cons_of_mem _ e))
    let X : D.K := ⟨tail (x ∘ u),hx⟩
    let Y : D.K := ⟨tail (y ∘ u),hy⟩
    refine ⟨(X,Y)::L,?_,?_⟩
    · rw [val,Subgroup.coe_mul,hL]
      rfl
    · rw [central_word,hC]
      change _ + Germ.map₂ c (⁅X,Y⁆ : D.K).val (val L).val = _
      rw [hL]
      rfl

end Scale
end FiniteOrderTools.Local
