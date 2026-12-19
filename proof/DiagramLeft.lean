import DiagramOrbit
import PathsLeft

/-! Simultaneous action on vertical chains in a product group. -/
noncomputable section
namespace HaefligerThurston.Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {G H K A B C : Type} [Monoid G] [Monoid H] [Monoid K]
    [Monoid A] [Monoid B] [Monoid C] {π : G →* A} {ρ : H →* B} {σ : K →* C}
    {X Y I J : Type} {n m : ℕ}

def translate (a : Chains π) : Orbit π →+ Orbit π := descend
  ((orbit π).comp (shuffle π a)) (by
    intro g x
    change orbit π (a * (x * vertex π g)) = orbit π (a*x)
    rw [←mul_assoc,orbit_same])

lemma translate_orbit (a x : Chains π) :
    translate a (orbit π x) = orbit π (a*x) := rfl

lemma translate_trace (F : Family π X) (z : Normal X) (K : Family π Y) (w : Normal Y) :
    translate (draw F z) (trace K w) = trace (F.join K) (pair z w) :=
  congrArg _ (times F z K w)

def translation (π : G →* A) : Chains π →+ Orbit π →+ Orbit π where
  toFun := translate
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := onto π x
    rw [translate_orbit,zero_mul,map_zero];rfl
  map_add' a b := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := onto π x
    rw [AddMonoidHom.add_apply,translate_orbit,translate_orbit,translate_orbit,add_mul,map_add]

namespace Morph
variable (f : Morph π ρ)

def left : Paths.Left (shape π) (Orbit ρ) where
  d := face ρ
  grade := Orbit.grade ρ
  act := (translation ρ).comp f.apply
  unit x := by
    obtain ⟨z,rfl⟩ := onto ρ x
    change orbit ρ (f.algebra 1 * z) = _
    rw [map_one,one_mul]
  assoc a b x := by
    obtain ⟨z,rfl⟩ := onto ρ x
    change orbit ρ (f.apply (a*b) * z) = orbit ρ (f.apply a * (f.apply b * z))
    rw [f.mul,mul_assoc]
  square := face_square
  leibniz a x := by
    obtain ⟨z,rfl⟩ := onto ρ x
    change orbit ρ (D ρ (f.apply a * z)) =
      orbit ρ (f.apply (D π a) * z) + orbit ρ (f.apply (parity π a) * D ρ z)
    rw [Leibniz,f.commutes,f.parity_eq,map_add]
  bottom := by
    rintro _ ⟨z,e,rfl⟩
    rw [face_orbit,Diagram.bottom e,map_zero]
  down := by
    rintro _ _ ⟨z,e,rfl⟩
    exact ⟨_,Diagram.down e,rfl⟩
  product := by
    rintro _ _ _ _ e ⟨z,w,rfl⟩
    exact ⟨_,product_grade (f.preserves e) w,rfl⟩

lemma act_orbit (a : Chains π) (z : Chains ρ) :
    f.left.act a (orbit ρ z) = orbit ρ (f.apply a * z) := rfl

lemma act_trace (F : Family π X) (z : Normal X) (K : Family ρ Y) (w : Normal Y) :
    f.left.act (draw F z) (trace K w) = trace ((f.send F).join K) (pair z w) := by
  change translate (f.apply (draw F z)) _ = _
  rw [f.on_draw,translate_trace]

end Morph
end HaefligerThurston.Diagram
