import DiagramLeft

/-! Morphisms commuting with the chosen diagonal define left module maps. -/
noncomputable section
namespace HaefligerThurston.Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {G H K A B C : Type} [Monoid G] [Monoid H] [Monoid K]
    [Monoid A] [Monoid B] [Monoid C] {π : G →* A} {ρ : H →* B} {σ : K →* C}
    {X Y I J : Type} {n m : ℕ}

namespace Morph

def self (π : G →* A) : Morph π π := ⟨MonoidHom.id _,MonoidHom.id _,fun _ => rfl⟩

def comp (g : Morph ρ σ) (f : Morph π ρ) : Morph π σ where
  points := g.points.comp f.points
  maps := g.maps.comp f.maps
  comm x := by simp only [MonoidHom.comp_apply,f.comm,g.comm]

lemma self_apply (x : Chains π) : (self π).apply x = x := by
  apply DFunLike.congr_fun (Diagram.ext (f:=(self π).apply) (g:=AddMonoidHom.id _) _) x
  intro X F z
  rw [on_draw];rfl

lemma comp_apply (g : Morph ρ σ) (f : Morph π ρ) (x : Chains π) :
    (g.comp f).apply x = g.apply (f.apply x) := by
  apply DFunLike.congr_fun (Diagram.ext (f:=(g.comp f).apply) (g:=g.apply.comp f.apply) _) x
  intro X F z
  rw [AddMonoidHom.comp_apply,on_draw,on_draw,on_draw]
  rfl

lemma self_pass (x : Orbit π) : (self π).pass x = x := by
  obtain ⟨y,rfl⟩ := onto π x
  rw [pass_orbit,self_apply]

lemma comp_pass (g : Morph ρ σ) (f : Morph π ρ) (x : Orbit π) :
    (g.comp f).pass x = g.pass (f.pass x) := by
  obtain ⟨y,rfl⟩ := onto π x
  rw [pass_orbit,pass_orbit,pass_orbit,comp_apply]

lemma pass_act (g : Morph ρ σ) (f : Morph π ρ) {k : Morph π σ}
    (e : g.comp f = k) (a : Chains π) (x : Orbit ρ) :
    g.pass (f.left.act a x) = k.left.act a (g.pass x) := by
  obtain ⟨y,rfl⟩ := onto ρ x
  rw [←e,act_orbit,pass_orbit,pass_orbit,act_orbit,comp_apply,g.mul]

end Morph

def colors (π : G →* A) (I : Type) : (I → G) →* (I → A) where
  toFun g i := π (g i)
  map_one' := funext fun _ => map_one π
  map_mul' _ _ := funext fun _ => map_mul π _ _

def diagonal (π : G →* A) (I : Type) : Morph π (colors π I) where
  points := ⟨⟨fun g _ => g, rfl⟩,fun _ _ => rfl⟩
  maps := ⟨⟨fun a _ => a,rfl⟩,fun _ _ => rfl⟩
  comm _ := rfl

def retainColors (π : G →* A) (f : J → I) : Morph (colors π I) (colors π J) where
  points := ⟨⟨fun g => g ∘ f, rfl⟩,fun _ _ => rfl⟩
  maps := ⟨⟨fun a => a ∘ f, rfl⟩,fun _ _ => rfl⟩
  comm _ := rfl

def each (π : G →* A) (i : I) : Morph (colors π I) π where
  points := ⟨⟨fun g => g i, rfl⟩,fun _ _ => rfl⟩
  maps := ⟨⟨fun a => a i, rfl⟩,fun _ _ => rfl⟩
  comm _ := rfl

lemma retain_act (f : J → I) (a : Chains π) (x : Orbit (colors π I)) :
    (retainColors π f).pass ((diagonal π I).left.act a x) =
      (diagonal π J).left.act a ((retainColors π f).pass x) :=
  Morph.pass_act _ _ rfl _ _

lemma each_act (i : I) (a : Chains π) (x : Orbit (colors π I)) :
    (each π i).pass ((diagonal π I).left.act a x) =
      (Morph.self π).left.act a ((each π i).pass x) :=
  Morph.pass_act _ _ rfl _ _

end HaefligerThurston.Diagram
