import FiniteCritical.HurBox

/-!
The exact correspondence of based maps and its compatibility in
both directions with homotopy relative to the boundary.
-/
noncomputable section
namespace FiniteOrderTools.Hur.Sticks
open scoped unitInterval Topology

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}
  {f g : C(S k,Y)}

lemma loop_equal (hf : Based y f) (hg : Based y g) :
    loop hf = loop hg ↔ f = g := by
  constructor
  · intro h
    apply ContinuousMap.ext
    intro x
    obtain ⟨u,rfl⟩ := box_surjective k x
    exact congrArg (fun z : GenLoop (Fin k) Y y => z u) h
  · rintro rfl
    rfl

def equivalence (k : ℕ) (y : Y) :
    {f : C(S k,Y) // Based y f} ≃ GenLoop (Fin k) Y y :=
  Equiv.ofBijective (fun a => loop a.property) <| by
    constructor
    · intro a b h
      exact Subtype.ext ((loop_equal a.property b.property).mp h)
    · intro z
      obtain ⟨f,hf,rfl⟩ := present z
      exact ⟨⟨f,hf⟩,rfl⟩

lemma read (a : {f : C(S k,Y) // Based y f}) (u : B k) :
    equivalence k y a u = a.val (box k u) := rfl

lemma homotopic_iff (hf : Based y f) (hg : Based y g) :
    GenLoop.Homotopic (loop hf) (loop hg) ↔
      ∃ H : C(I × S k,Y), (∀ t, H (0,t) = f t) ∧ (∀ t, H (1,t) = g t) ∧
        ∀ r t, Rim t → H (r,t) = y := by
  refine ⟨relate hf hg,?_⟩
  rintro ⟨H,h₀,h₁,h⟩
  exact ⟨{
    toFun := fun p => H (p.1,box k p.2)
    continuous_toFun := (H.comp (boxTime k)).continuous
    map_zero_left := fun u => h₀ (box k u)
    map_one_left := fun u => h₁ (box k u)
    prop' := fun r u hu => (h r _ (box_rim u hu)).trans (hf _ (box_rim u hu)).symm }⟩

end FiniteOrderTools.Hur.Sticks
