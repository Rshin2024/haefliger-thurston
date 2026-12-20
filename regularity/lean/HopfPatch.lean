import HopfCoordinates

/-!
# Exact replacement of the two arguments in each commutator

A cell stores a reference value and an actual value for each slot.
Removing the discrepancies costs exactly two additional pairs per
cell. Each additional pair contains a conjugate of a discrepancy.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped commutatorElement
variable {G H X Y : Type} [Group G] [Group H]

omit [Group G] [Group H] in
lemma on_comp (f : X → G) (g : G → H) (w : Word X) :
    onWord g (onWord f w) = onWord (g ∘ f) w := by
  simp only [onWord,List.map_map]
  rfl

lemma on_rev (f : X → Y) (w : Word X) :
    onWord f (rev w) = rev (onWord f w) := by
  simp only [onWord,rev,List.map_reverse,List.map_map]
  rfl

lemma on_append (f : X → Y) (u v : Word X) :
    onWord f (u++v) = onWord f u ++ onWord f v := List.map_append

@[simp] lemma on_length (f : X → Y) (u : Word X) : (onWord f u).length = u.length :=
  List.length_map _

@[simp] lemma rev_length (u : Word X) : (rev u).length = u.length := by simp [rev]

@[simp] lemma conjugate_length (g : G) (u : Word G) :
    (conjugate g u).length = u.length := List.length_map _

def Tagged (T : G → Prop) (g : G) : Prop :=
  ∃ c e : G, T e ∧ g = c*e*c⁻¹

def Mixed (T : G → Prop) (w : Word G) : Prop :=
  ∀ p ∈ w, Tagged T p.1 ∨ Tagged T p.2

variable {T : G → Prop} {u v : Word G}

lemma Tagged.plain {g : G} (h : T g) : Tagged T g := ⟨1,g,h,by simp⟩

lemma Tagged.conj {g : G} (h : Tagged T g) (b : G) : Tagged T (b*g*b⁻¹) := by
  obtain ⟨c,e,he,rfl⟩ := h
  exact ⟨b*c,e,he,by group⟩

lemma Mixed.append (hu : Mixed T u) (hv : Mixed T v) : Mixed T (u++v) :=
  fun p hp => (List.mem_append.mp hp).elim (hu p) (hv p)

lemma Mixed.inverse (hu : Mixed T u) : Mixed T (rev u) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (hu q (List.mem_reverse.mp hq)).symm

lemma Mixed.conj (hu : Mixed T u) (b : G) : Mixed T (conjugate b u) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (hu q hq).imp (fun h => h.conj b) (fun h => h.conj b)

/-- Put both mixed factors on the left of the reference bracket. -/
def errors (a x b y : G) : Word G :=
  conjugate a [(a⁻¹*x,b)] ++ conjugate (⁅a,b⁆ * b) [(x,b⁻¹*y)]

lemma errors_val (a x b y : G) : val (errors a x b y) * ⁅a,b⁆ = ⁅x,y⁆ := by
  have h := split_errors a (a⁻¹*x) b (b⁻¹*y)
  rw [mul_inv_cancel_left,mul_inv_cancel_left] at h
  rw [errors,val_append,val_conjugate,val_conjugate,val_singleton,val_singleton,h]
  group

lemma errors_mixed {a x b y : G} (h : T (a⁻¹*x)) (k : T (b⁻¹*y)) :
    Mixed T (errors a x b y) := by
  apply Mixed.append
  · apply Mixed.conj
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact Or.inl (Tagged.plain h)
  · apply Mixed.conj
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact Or.inr (Tagged.plain k)

abbrev Cells (G : Type) := Word (G × G)

def strip : Cells G → Word G
  | [] => []
  | ((a,x),(b,y)) :: l => errors a x b y ++ conjugate ⁅a,b⁆ (strip l)

lemma strip_length (l : Cells G) : (strip l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨⟨a,x⟩,b,y⟩ := p
    simp only [strip,List.length_append,conjugate_length,ih,List.length_cons]
    have e : (errors a x b y).length = 2 := rfl
    omega

theorem strip_val (l : Cells G) :
    val (strip l) * val (onWord Prod.fst l) = val (onWord Prod.snd l) := by
  induction l with
  | nil => simp [strip,onWord,val]
  | cons p l ih =>
    obtain ⟨⟨a,x⟩,b,y⟩ := p
    rw [strip,val_append,val_conjugate]
    change _ * (⁅a,b⁆ * val (onWord Prod.fst l)) = ⁅x,y⁆ * val (onWord Prod.snd l)
    rw [← ih, ← errors_val a x b y]
    group

def Matches (T : G → Prop) (l : Cells G) : Prop :=
  ∀ p ∈ l, T (p.1.1⁻¹*p.1.2) ∧ T (p.2.1⁻¹*p.2.2)

lemma Matches.append {l r : Cells G} (h : Matches T l) (k : Matches T r) :
    Matches T (l++r) := fun p hp => (List.mem_append.mp hp).elim (h p) (k p)

lemma Matches.inverse {l : Cells G} (h : Matches T l) : Matches T (rev l) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (h q (List.mem_reverse.mp hq)).symm

theorem strip_mixed {l : Cells G} (h : Matches T l) : Mixed T (strip l) := by
  induction l with
  | nil => simp [Mixed,strip]
  | cons p l ih =>
    obtain ⟨⟨a,x⟩,b,y⟩ := p
    have e := h _ (List.mem_cons_self ..)
    exact (errors_mixed e.1 e.2).append
      ((ih (fun p hp => h p (List.mem_cons_of_mem _ hp))).conj _)

end HaefligerThurston.Hopf.Rewrite
