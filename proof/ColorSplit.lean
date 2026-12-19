import ColorCancel

/-! Exact splitting of a signed edge coefficient satisfying all
forgetful kernels. If any zero sheet is marked, no edge remains. -/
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
variable {M : Type} [AddCommGroup M] {w : RawEdge ι}

lemma after {N : Type} [AddCommGroup N] (f : M →+ N)
    (u : Paint ι 1 → M) (g : Terms (member E d A 1) r w) :
    f (read u w) = read (f ∘ u) w := by
  apply member_eq (f:=f.comp (read u)) g
  intro b _
  rw [AddMonoidHom.comp_apply,read_one,read_one,Function.comp_apply]

lemma covers [Nonempty Λ] (l : Λ→Set ι) (g : Terms (member E d A 1) r w)
    (e : FreeAbelianGroup.map (keep l) w=0) :
    restrictTo ι l (read (cell E d A) w) = 0 := by
  rw [after _ _ g]
  exact cancel _ _ g (fun _ _ t u v => cell_eq t u v) e

lemma equation (g : Terms (member E d A 1) r w) :
    Diagram.face _ (read (cell E d A) w) =
      focus ι (read (small E d A) w) - Source.pack ι (Set ι) w + read (old E d A) w := by
  refine member_eq (f:=(Diagram.face _).comp (read (cell E d A)))
    (g:=(focus ι).comp (read (small E d A)) - Source.pack ι (Set ι) + read (old E d A)) g ?_
  intro a _
  rw [AddMonoidHom.comp_apply,read_one,formula,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply,read_one,read_one,Source.pack_of]

variable [Nonempty ι] {l : List ι}

theorem split_edge (h : y∈Diagram.Grid.genuine (base ι (Set ι)))
    (g : Terms (member E d A 1) r (Source.unpack ι _ y)) (v : memberOf l y) :
    let t := read (cell E d A) (Source.unpack ι _ y)
    let z := read (small E d A) (Source.unpack ι _ y)
    memberOf l t ∧ Diagram.face _ t = focus ι z - y ∧ (l≠[] → z=0) := by
  have a := Source.keep_zero h (outside ι) v.1
  have b (i) (u : i∈l) := Source.keep_zero h (inside i) (v.2 i u)
  refine ⟨⟨covers _ g a,fun i hi => covers _ g (b i hi)⟩,?_,?_⟩
  · have e := cancel _ (old E d A) g (fun _ _ e t k => old_eq e t k) a
    rw [equation g,e,add_zero,Source.restored h]
  · intro e
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l e
    exact cancel _ _ g (fun _ _ _ _ k => small_eq i k) (b i hi)

end HaefligerThurston.Sheets.Triangle
