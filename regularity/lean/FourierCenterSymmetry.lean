import FourierCenterAxis
/-!
# The symmetry test is precisely restriction on the assigned axes

Changing the chosen set of translations does not change the matrix,
the contraction, the formal group, or the axis assignment.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {m N k j p r : ℕ}
  {S : Set (Space ι)} {B : ℝ}

def Schedule.withSym (s : Schedule ι H N) (S : Set (Space ι)) : Schedule ι H N :=
  { s with sym := S }

namespace Center

omit [DecidableEq ι] in
lemma Supports.union {A D : Finset (ι → ℤ)} :
    Supports S (A ∪ D) ↔ Supports S A ∧ Supports S D := by
  constructor
  · intro h
    exact ⟨fun _ a => h _ (Finset.mem_union_left _ a),
      fun _ d => h _ (Finset.mem_union_right _ d)⟩
  · rintro ⟨u,v⟩ k hk
    exact (Finset.mem_union.mp hk).elim (u k) (v k)

namespace Plan
variable (s : Schedule ι H N)

lemma change_sym (hb : 0≤B) {i : Key ι H m} (v : ∀ z ∈ S, Phase.char (Phase.freq (mode i)) z = 1)
    {U : Set (Piece ι H m i)} (u : (choice s m k hb i).good j U) :
    (choice (s.withSym S) m k hb i).good j U := by
  by_cases h : s.Live k
  · rw [on s _ _ h] at u
    rw [on (s.withSym S) _ _ (show (s.withSym S).Live k from h)]
    exact probe_change s.pos.le hb hb le_rfl u (fun z _ => admissible z v)
  · rw [off (s.withSym S) _ _ (show ¬(s.withSym S).Live k from h)]
    exact fun z _ w _ => ⟨admissible z v,admissible w v⟩

lemma selected_axes (b : Layer ι H m) (hb : b.Valid r) (hB : 0≤B) {x : b.index}
    (h : (b.test (choice s m k hB)).label j x) :
    Supports s.sym (axes b x) := by
  intro l hl
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨U,hU,y,hy,h₀⟩ := hb.uses _ _ _ h i hi
  exact detectable y h₀ (sym s hB hU y hy)

lemma rename_sym (b : Layer ι H m) (hb : b.Valid r) (hB : 0≤B) {x : b.index}
    (h : (b.test (choice s m k hB)).label j x) (a : Supports S (axes b x)) :
    (b.test (choice (s.withSym S) m k hB)).label j x := by
  apply hb.rename _ _ _ _ _ h
  intro i hi U hU
  exact ⟨U,change_sym s hB (a (mode i) (Finset.mem_image_of_mem _ hi)) hU,Set.Subset.rfl⟩

lemma label_iff (p : ℕ) (e : m≤N) (b : Layer ι H m) (hb : b.Valid (stages ι H m))
    (k : ℕ) (x : b.index) :
    (test s p e b hb).label k x ↔
      (test (s.withSym ∅) p e b hb).label k x ∧ Supports s.sym (axes b x) := by
  constructor
  · intro h
    exact ⟨rename_sym s b hb (s.nn _) h (Supports.empty _),
      selected_axes s b hb (s.nn _) h⟩
  · rintro ⟨h,a⟩
    exact rename_sym (s.withSym ∅) b hb (s.nn _) h a

lemma cluster_iff (p : ℕ) (e : m≤N) (k : ℕ) (U : Set (F ι H m)) :
    (cluster s p e).good k U ↔
      (cluster (s.withSym ∅) p e).good k U ∧ ∀ x ∈ U, supported s.sym x := by
  constructor
  · intro u
    refine ⟨?_,support_set s p e _ u⟩
    intro x hx y hy
    exact ⟨fun _ h => False.elim h,fun _ h => False.elim h,(u _ hx _ hy).pair⟩
  · rintro ⟨u,h⟩ x hx y hy
    exact ⟨h x hx,h y hy,(u _ hx _ hy).pair⟩

end Plan
end Center
end HaefligerThurston.Fourier
