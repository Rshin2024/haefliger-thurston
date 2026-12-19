import ColorRestriction

/-! Cancellation after a forgetful projection for maps defined
only on good members of a particular degree. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}
open Color.Source
abbrev RawEdge (ι : Type) [Fintype ι] := FreeAbelianGroup (Color.Source ι (Set ι))
variable {M : Type} [AddCommGroup M] {w : RawEdge ι}

def read (f : Paint ι 1 → M) : RawEdge ι →+ M :=
  FreeAbelianGroup.lift fun e => match e with
  | ⟨1,a⟩ => f a
  | _ => 0

lemma read_one (u : Paint ι 1 → M) (a : Paint ι 1) :
    read u (FreeAbelianGroup.of ⟨1,a⟩) = u a := by
  rw [read,FreeAbelianGroup.lift_apply_of];rfl

lemma member_eq {N : Type} [AddCommGroup N] {f g : RawEdge ι →+ N}
    (d₀ : Terms (member E d A 1) r w)
    (u : ∀ a : Paint ι 1, Color.Good E d A a →
      f (.of ⟨1,a⟩) = g (.of ⟨1,a⟩)) : f w = g w := by
  apply sub_eq_zero.mp
  change (f-g) w = 0
  apply AddMonoidHom.mem_ker.mp
  apply d₀.mem
  rintro _ ⟨a,h,_,rfl⟩
  exact AddMonoidHom.mem_ker.mpr (sub_eq_zero.mpr (u a h))

def fillIn (l : Λ → Set ι) (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ)
    (f : Paint ι 1 → M) (x : Color.Source ι Λ) : M :=
  if u : ∃ a : Paint ι 1, Color.Good E d A a ∧ x=⟨1, Color.restrict a l⟩
  then f u.choose else 0

lemma cancel (l : Λ → Set ι) (u : Paint ι 1 → M) (q : Terms (member E d A 1) r w)
    (e : ∀ f g, Color.Good E d A f → Color.Good E d A g →
      Color.restrict f l = Color.restrict g l → u f = u g)
    (h : FreeAbelianGroup.map (keep l) w=0) : read u w = 0 := by
  let p := FreeAbelianGroup.lift (fillIn l E d A u)
  have t : read u w = p (FreeAbelianGroup.map (keep l) w) := by
    apply member_eq (g:=p.comp (FreeAbelianGroup.map (keep l))) q
    intro a b
    have c : ∃ f : Paint ι 1, Color.Good E d A f ∧
        keep l ⟨1,a⟩=⟨1, Color.restrict f l⟩ := ⟨a,b,rfl⟩
    dsimp only [p]
    rw [read_one,AddMonoidHom.comp_apply,FreeAbelianGroup.map,FreeAbelianGroup.lift_apply_of,
      Function.comp_apply,FreeAbelianGroup.lift_apply_of,fillIn,dite_eq_left c]
    exact e _ _ b c.choose_spec.1 (eq_of_heq (Sigma.mk.inj c.choose_spec.2).2)
  rw [t,h,map_zero]

end HaefligerThurston.Sheets.Triangle
