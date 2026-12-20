import PathsPosDifference
import GridInclusion

/-! Nonzero orbit simplex labels detect the underlying plot up to
one constant right translation. -/

noncomputable section
namespace HaefligerThurston.Paths.Pos
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram

variable {G H X : Type} [Group G] [Monoid H] {π : G →* H} {n m : ℕ}

lemma move_mul (F : Diagram.Family π X) (a b : G) : (F.move a).move b = F.move (a*b) := by
  apply Diagram.Family.ext
  · funext;exact mul_assoc _ _ _
  · funext x
    change F.value x * π a * π b = F.value x * π (a*b)
    rw [map_mul,mul_assoc]

lemma move_unit (F : Diagram.Family π X) : F.move 1 = F := by
  apply Diagram.Family.ext
  · funext;exact mul_one _
  · funext x
    change F.value x * π 1 = F.value x
    rw [map_one,mul_one]

def contains (F : Diagram.Family π (Fin n)) (c : Cell π) :=
  ∃ g : G, c = ⟨n,F.move g⟩

lemma contains_move (F : Diagram.Family π (Fin n)) (U : Diagram.Family π (Fin m)) (g : G) :
    contains F ⟨m,U.move g⟩ ↔ contains F ⟨m,U⟩ := by
  by_cases h : m=n
  · subst m
    constructor
    · rintro ⟨a,e⟩
      have q : U.move g = F.move a := eq_of_heq (Sigma.mk.inj e).2
      exact ⟨a*g⁻¹,by rw [← move_mul,← q,Diagram.Grid.move_back]⟩
    rintro ⟨a,e⟩
    have q : U = F.move a := eq_of_heq (Sigma.mk.inj e).2
    exact ⟨a*g,by rw [q,move_mul]⟩
  exact iff_of_false (fun ⟨_,e⟩ => h (Sigma.mk.inj e).1) (fun ⟨_,e⟩ => h (Sigma.mk.inj e).1)

variable (F : Diagram.Family π (Fin n))

def detect : Chains π →+ ℤ :=
  applyCell (fun c => if orbit π (generator c) ≠ 0 ∧ contains F c then 1 else 0)
    (fun c h => by rw [erase h,map_zero];simp)

lemma detect_draw (U : Diagram.Family π (Fin m)) :
    detect F (draw U (simplex (whole m))) =
      if orbit π (draw U (simplex (whole m))) ≠ 0 ∧ contains F ⟨m,U⟩ then 1 else 0 := by
  rw [standard_draw,detect,apply_gen]

lemma detect_invariant (g : G) (x : Chains π) :
    detect F (x * Diagram.vertex π g) = detect F x := by
  induction x using Diagram.induction with
  | zero => simp
  | neg _ h => rw [neg_mul,map_neg,h,map_neg]
  | add _ _ h k => rw [add_mul,map_add,map_add,h,k]
  | init m U =>
    rw [move_draw,detect_draw,detect_draw,← move_draw,orbit_same,contains_move]

def detectOrbit : Orbit π →+ ℤ := Diagram.descend (detect F) (detect_invariant F)

def realize (U : Diagram.Family π (Fin n)) := Diagram.trace U (simplex (whole n))

lemma detect_label (U : Diagram.Family π (Fin n)) :
    detectOrbit F (realize U) = if realize U ≠ 0 ∧ contains F ⟨n,U⟩ then 1 else 0 := detect_draw F U

theorem rigid {F U : Diagram.Family π (Fin n)} (e : realize F = realize U)
    (h : realize F ≠ 0) : ∃ g, U = F.move g := by
  have f : contains F ⟨n,F⟩ := ⟨1,by rw [move_unit]⟩
  have a := congrArg (detectOrbit F) e
  rw [detect_label,detect_label,ite_eq_left ⟨h,f⟩] at a
  split at a
  · rename_i h
    obtain ⟨g,w⟩ := h.2
    exact ⟨g,eq_of_heq (Sigma.mk.inj w).2⟩
  contradiction

def fromModel (π : G →* H) (F : Diagram.Family (Diagram.Grid.model G) (Fin n)) :=
  realize ((Diagram.Grid.inclusion π).send F)

theorem model_rigid (f : Function.Injective π)
    {F U : Diagram.Family (Diagram.Grid.model G) (Fin n)}
    (e : fromModel π F = fromModel π U) (h : fromModel π F ≠ 0) :
    ∃ g, U = F.move g := by
  obtain ⟨g,w⟩ := rigid e h
  exact ⟨g,Diagram.Grid.faithful f (by rw [Diagram.Grid.move_send,w])⟩

end HaefligerThurston.Paths.Pos
