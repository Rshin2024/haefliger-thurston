import DiagramMorph

/-! Vertical plot chains modulo one constant right multiplier on
all parameters. In a product group the colors may move independently. -/
noncomputable section
namespace HaefligerThurston.Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {G H K A B C : Type} [Monoid G] [Monoid H] [Monoid K]
    [Monoid A] [Monoid B] [Monoid C] {π : G →* A} {ρ : H →* B} {σ : K →* C}
    {X Y I J : Type} {n m : ℕ}

def shifts (π : G →* A) : Translations G (Chains π) where
  op g := rightMul π (vertex π g)
  one x := mul_one x
  mul g h x := by
    change x * vertex π (g*h) = x * vertex π g * vertex π h
    rw [mul_assoc,point_times]

abbrev Orbit (π : G →* A) := (shifts π).Coinv

def orbit (π : G →* A) : Chains π →+ Orbit π := (shifts π).q

lemma onto (π : G →* A) : Function.Surjective (orbit π) :=
  QuotientAddGroup.mk'_surjective _

lemma orbit_same (a : Chains π) (g : G) : orbit π (a * vertex π g) = orbit π a := by
  rw [←sub_eq_zero,←map_sub]
  exact ((shifts π).q_zero _).mpr (AddSubgroup.subset_closure ⟨g,a,rfl⟩)

def trace (F : Family π X) := (orbit π).comp (draw F)

lemma trace_move (F : Family π X) (g : G) (x : Normal X) :
    trace (F.move g) x = trace F x := by
  unfold trace
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,←move_draw,orbit_same]

lemma trace_pull (F : Family π Y) (f : X → Y) (x : Normal X) :
    trace (F.pull f) x = trace F (induced f x) := congrArg _ (draw_pull F f x)

def descend {V : Type} [AddCommGroup V] (r : Chains π →+ V)
    (u : ∀ g x, r (x * vertex π g) = r x) : Orbit π →+ V :=
  QuotientAddGroup.lift _ r (by
    apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨g,x,rfl⟩
    exact AddMonoidHom.mem_ker.mpr ((map_sub r _ _).trans (sub_eq_zero.mpr (u g x))))

def face (π : G →* A) : Orbit π →+ Orbit π := descend ((orbit π).comp (D π)) (by
  intro g x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Leibniz,
    bottom (vertex_grade g),mul_zero,add_zero,orbit_same])

lemma face_orbit (x : Chains π) : face π (orbit π x) = orbit π (D π x) := rfl

lemma face_trace (F : Family π X) (x : Normal X) :
    face π (trace F x) = trace F (d X x) := congrArg _ (d_draw F x)

lemma face_square (x : Orbit π) : face π (face π x) = 0 := by
  obtain ⟨x,rfl⟩ := onto π x
  rw [face_orbit,face_orbit,square,map_zero]

def Orbit.grade (π : G →* A) (n : ℕ) := (Diagram.grade π n).map (orbit π)

def Morph.pass (f : Morph π ρ) : Orbit π →+ Orbit ρ := descend ((orbit ρ).comp f.apply) (by
  intro g x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,f.mul,f.point,orbit_same])

lemma Morph.pass_orbit (f : Morph π ρ) (x : Chains π) :
    f.pass (orbit π x) = orbit ρ (f.apply x) := rfl

lemma Morph.pass_trace (f : Morph π ρ) (F : Family π X) (x : Normal X) :
    f.pass (trace F x) = trace (f.send F) x := congrArg _ (f.on_draw F x)

lemma Morph.pass_face (f : Morph π ρ) (x : Orbit π) :
    f.pass (face π x) = face ρ (f.pass x) := by
  obtain ⟨x,rfl⟩ := onto π x
  rw [face_orbit,pass_orbit,pass_orbit,face_orbit,f.commutes]

lemma Morph.pass_grade (f : Morph π ρ) {x : Orbit π} (e : x ∈ Orbit.grade π n) :
    f.pass x ∈ Orbit.grade ρ n := by
  obtain ⟨z,h,rfl⟩ := e
  exact ⟨_,f.preserves h,rfl⟩

end HaefligerThurston.Diagram
