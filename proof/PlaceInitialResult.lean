import PlaceInitialDiagram

/-!
# Recovery of an arbitrary simultaneous integral cycle by placement

The source is the actual simultaneous smooth model. The initial
diagram chain is the projected family obtained by the prescribed
expansion and an isotropic contraction at integral levels. The class
recovers the given cycle with no vanishing requirement in its degree.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial
open Rapid ThinArray AffinePlot

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b c : Weight I} {p : ℕ}

namespace Stage

variable (t : Stage a b c)

theorem value (low : Below (D × P) (p+1))
    (high : ∀ u : Weight I, Lower u (ℝ × D) P (p+1))
    (x : (family c (ℝ × D) P).complex.H (p+1)) :
    t.scales.rows.simultaneousValue (w:=t.scales.L) rfl low
        ((slots a ℝ (D × P)).project.map (p+1) ((t.input D P).chain.map (p+1) x)) =
      (weightInclusion t.scales.dominates (ℝ × D) P).chain.map (p+1)
        ((weightInclusion t.dominates (ℝ × D) P).chain.map (p+1) x) := by
  rw [input,composition,composition,(t.length.passive P).smooth_invariance high]
  exact t.scales.initial_class low _

def Represents (z : (family b (ℝ × D) P).A) (x : (slots a ℝ (D × P)).Q.cycles p) :=
  ∀ i, x.val i = (linearMap (t.chart D P i)).linear ((slots b (ℝ × D) P).eval z i)

def cycle (x : (family c (ℝ × D) P).complex.cycles p) :=
  (slots a ℝ (D × P)).project.cyc p ((t.input D P).chain.cyc p x)

lemma represents {z : (family b (ℝ × D) P).A}
    {x : (family c (ℝ × D) P).complex.cycles p}
    (he : (slots c (ℝ × D) P).eval x.val = (slots b (ℝ × D) P).eval z) :
    t.Represents z (t.cycle x) := by
  intro i
  exact (t.input_formula x.val i).trans (congrArg (linearMap _).linear (congrFun he i))

lemma unique {z : (family b (ℝ × D) P).A} {x y : (slots a ℝ (D × P)).Q.cycles p}
    (hx : t.Represents z x) (hy : t.Represents z y) : x = y :=
  Subtype.ext (funext fun i => (hx i).trans (hy i).symm)

end Stage

theorem simultaneous_input (low : Below (D × P) (p+1))
    (high : ∀ u : Weight I, Lower u (ℝ × D) P (p+1))
    (z : (family b (ℝ × D) P).complex.cycles (p+1)) :
    ∃ (a c : Weight I) (t : Stage a b c) (x : (slots a ℝ (D × P)).Q.cycles (p+1)),
      t.Represents z.val x ∧
      t.scales.rows.simultaneousValue (w:=t.scales.L) rfl low
          ((slots a ℝ (D × P)).Q.cls (p+1) x) =
        (family b (ℝ × D) P).complex.cls (p+1) z := by
  obtain ⟨a,c,t,u,he⟩ := Stage.lift z
  exact ⟨a,c,t,t.cycle u,t.represents he,
    (t.value low high ((family c (ℝ × D) P).complex.cls (p+1) u)).trans
      (t.recover_input (high b) u z he)⟩

theorem simultaneous_input_two (z : (family b (ℝ × D) P).complex.cycles 2) :
    ∃ (a c : Weight I) (t : Stage a b c) (x : (slots a ℝ (D × P)).Q.cycles 2),
      t.Represents z.val x ∧
      t.scales.rows.simultaneousValue (w:=t.scales.L) rfl (Linear.below_two (D × P))
          ((slots a ℝ (D × P)).Q.cls 2 x) =
        (family b (ℝ × D) P).complex.cls 2 z :=
  simultaneous_input (Linear.below_two _) (fun u => ThinArray.below_two u _ _) z

theorem pullback (low : Below (D × P) (p+1))
    (high : ∀ u : Weight I, Lower u (ℝ × D) P (p+1))
    (z : (family b (ℝ × D) P).complex.cycles (p+1))
    (kill : ∀ (a c : Weight I) (t : Stage a b c) (x : (slots a ℝ (D × P)).Q.cycles (p+1)),
      t.Represents z.val x → t.scales.rows.simultaneousValue (w:=t.scales.L) rfl low
          ((slots a ℝ (D × P)).Q.cls (p+1) x) = 0) :
    z.val ∈ (family b (ℝ × D) P).complex.bounds (p+1) := by
  obtain ⟨a,c,t,x,hx,he⟩ := simultaneous_input low high z
  exact ((family b (ℝ × D) P).complex.cls_zero _ _).mp (he.symm.trans (kill a c t x hx))

end HaefligerThurston.Placement.Linear.Initial
