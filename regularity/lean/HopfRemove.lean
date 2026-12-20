import HopfBook

/-!
# Eliminate a mixed pair using a downstairs factorization

The two orientations have fixed finite alphabets. A short factorization
is padded with blank pairs before evaluating the free identity.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {J : ℕ} {A B : G → Prop} {w v : Word G}

omit [Group G] in
lemma RowIn.append (h : RowIn A w) (k : RowIn A v) : RowIn A (w++v) :=
  fun _ hp => (List.mem_append.mp hp).elim (h _) (k _)

omit [Group G] in
lemma RowIn.rev (h : RowIn A w) : RowIn A (Summation.rev w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (h q (List.mem_reverse.mp hq)).symm

omit [Group G] in
lemma RowIn.weaken (h : RowIn A w) (f : ∀ x, A x → B x) : RowIn B w :=
  fun _ hp => ⟨f _ (h _ hp).1,f _ (h _ hp).2⟩

lemma RowIn.conj (h : RowIn A w) {u : G} (f : ∀ x, A x → B (u*x*u⁻¹)) :
    RowIn B (conjugate u w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨f _ (h _ hq).1,f _ (h _ hq).2⟩

lemma RowIn.entry (h : RowIn A w) (h₁ : A 1) (i : ℕ) :
    A (Summation.entry w i).1 ∧ A (Summation.entry w i).2 := by
  by_cases e : i < w.length
  · simpa [Summation.entry,List.getElem?_eq_getElem e] using h _ (List.getElem_mem e)
  · rw [entry_beyond _ _ (le_of_not_gt e)]
    exact ⟨h₁,h₁⟩

lemma on_conjugate (f : G →* H) (u : G) (w : Word G) :
    onWord f (conjugate u w) = conjugate (f u) (onWord f w) := by
  rw [conjugate,conjugate,on_comp,on_comp]
  apply congrArg (fun g => onWord g w)
  funext x
  simp [MulAut.conj_apply]

def pad (J : ℕ) (w : Word G) := List.ofFn (fun i : Fin J => entry w i.val)

lemma pad_val (h : w.length ≤ J) : val (pad J w) = val w := by
  rw [val_run,show (pad J w).length = J from List.length_ofFn,← val_padded w J h]
  apply run_congr
  intro i hi
  have he : entry (pad J w) i = entry w i := by
    unfold entry pad
    simp [hi,entry]
  rw [he]

lemma pad_inside (h : RowIn A w) (h₁ : A 1) (J : ℕ) : RowIn A (pad J w) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact h.entry h₁ _

namespace Eliminate
abbrev Alphabet (J : ℕ) := Option (Fin J × Bool)

def outer (J : ℕ) : FreeGroup (Alphabet J) := FreeGroup.of none

def row (J : ℕ) : Word (FreeGroup (Alphabet J)) := List.ofFn (fun i =>
  (FreeGroup.of (some (i,false)), FreeGroup.of (some (i,true))))

def sides (J : ℕ) := conjugate (outer J) (row J) ++ rev (row J)

def right (J : ℕ) : Rule where
  Alphabet := Alphabet J
  before := [(outer J,val (row J))]
  after := sides J
  law := eliminate_word _ _

def left (J : ℕ) : Rule where
  Alphabet := Alphabet J
  before := [(val (row J),outer J)]
  after := rev (sides J)
  law := by
    rw [val_rev,sides,← eliminate_word,val_singleton,val_singleton,commutatorElement_inv]

def env (J : ℕ) (u : G) (w : Word G) : Alphabet J → G
  | none => u
  | some (i,false) => (entry w i.val).1
  | some (i,true) => (entry w i.val).2

lemma env_inside {u : G} (hu : A u) (hw : RowIn A w) (h₁ : A 1) (z : Alphabet J) :
    A (env J u w z) := by
  rcases z with _ | ⟨i,_|_⟩
  · exact hu
  · exact (hw.entry h₁ i).1
  · exact (hw.entry h₁ i).2

@[simp] lemma outer_env (u : G) (w : Word G) :
    FreeGroup.lift (env J u w) (outer J) = u := FreeGroup.lift_apply_of

lemma row_env (u : G) (w : Word G) :
    onWord (FreeGroup.lift (env J u w)) (row J) = pad J w := by
  simp [row,onWord,List.map_ofFn,Function.comp_def,pad,env]

lemma val_env (u : G) (h : w.length ≤ J) :
    FreeGroup.lift (env J u w) (val (row J)) = val w := by
  rw [← val_map,row_env,pad_val h]

def output (J : ℕ) (u : G) (w : Word G) := conjugate u (pad J w) ++ rev (pad J w)

lemma sides_env (u : G) (w : Word G) :
    onWord (FreeGroup.lift (env J u w)) (sides J) = output J u w := by
  rw [sides,on_append,on_rev,on_conjugate,outer_env,row_env,output]

lemma length_output (u : G) (w : Word G) : (output J u w).length = 2*J := by
  rw [output,List.length_append,conjugate_length,rev_length,pad,List.length_ofFn,two_mul]

theorem use_right {u : G} (hu : A u) (hw : RowIn A w) (h₁ : A 1) (h : w.length ≤ J) :
    Uses (right J) A [(u,val w)] (output J u w) := by
  refine ⟨env J u w,env_inside hu hw h₁,?_,sides_env _ _⟩
  change [(FreeGroup.lift (env J u w) (outer J),FreeGroup.lift (env J u w) (val (row J)))] = _
  rw [outer_env,val_env u h]

theorem use_left {u : G} (hu : A u) (hw : RowIn A w) (h₁ : A 1) (h : w.length ≤ J) :
    Uses (left J) A [(val w,u)] (rev (output J u w)) := by
  refine ⟨env J u w,env_inside hu hw h₁,?_,?_⟩
  · change [(FreeGroup.lift (env J u w) (val (row J)),FreeGroup.lift (env J u w) (outer J))] = _
    rw [outer_env,val_env u h]
  · change onWord (FreeGroup.lift (env J u w)) (rev (sides J)) = _
    rw [on_rev,sides_env]

end Eliminate
end HaefligerThurston.Hopf.Rewrite
