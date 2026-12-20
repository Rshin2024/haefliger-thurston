import CutResolved

/-! Recover a filling of the specified one-cut boundary. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable (W : Left L M) (X : Matrix L h)

lemma anti_one (p : Index B I) (a : M) :
    W.run (resolved X B) (remove (single (embed p) a)) =
      -remove (run W X B (single (embed p) a)) := by
  rw [remove_embed,W.run_single,run,W.run_single,map_add,remove_embed,remove_attach,
    degree_embed,sign_succ,single_neg,neg_add,neg_neg]
  change single _ (sign M _ _) + W.attach (-remove (row X (embed p))) a = _
  rw [map_neg,AddMonoidHom.neg_apply]
  rfl

lemma anti_empty (i : I) (a : M) :
    W.run (resolved X B) (remove (single ([],i) a)) =
      -remove (run W X B (single ([],i) a)) := by
  rw [remove_nil,map_zero,←line_one _ i a,run_start,remove_line,neg_zero]

lemma anti (x : Col B I M) :
    W.run (resolved X B) (remove x) = -remove (run W X B x) := by
  refine each_eq (v:=x) ((W.run (resolved X B)).comp remove) (-(remove.comp (run W X B))) ?_
  rintro ⟨l,i⟩ _
  cases l with
  | nil => exact anti_empty W X i _
  | cons b l => exact anti_one W X ((b,l),i) _

def coneInput (b : B) (u z : I →₀ M) := line ([] : List B) u - line [b] z

lemma start_degree {u z : I →₀ M} (a : u ∈ W.totalGrade h (n+1))
    (e : z ∈ W.totalGrade h n) (b : B) :
    coneInput b u z ∈ W.totalGrade (degree h) (n+1) :=
  AddSubgroup.sub_mem _ (line_grade W [] a) (line_grade W [b] e)

lemma start_boundary (b : B) (u z : I →₀ M) :
    run W X B (coneInput b u z) = line [] (W.run X u - z) + line [b] (W.run X z) := by
  rw [coneInput,map_sub,run_start,run_line,faces_cons,faces_nil,map_zero,sub_zero,cross_word,
    List.length_cons,List.length_nil,sign_succ,Refinement.sign_zero,map_neg,map_sub]
  abel

lemma finish (b : B) (u z : I →₀ M) :
    -remove (coneInput b u z) = place (Prod.mk (b,[])) z := by
  rw [coneInput,map_sub,remove_line,zero_sub,neg_neg]
  apply each_eq (remove.comp (line [b])) (place (Prod.mk (b,[])))
  intro i _
  rw [AddMonoidHom.comp_apply,line_one,remove_cons,place_one]

variable [Fintype B] (P : Division W B)

def lift (X : Matrix L h) (P : Division W B) (n : ℕ) (b : B) (u z : I →₀ M) :=
  remove (P.solve X (n+1) (coneInput b u z))

theorem image_degree {u z : I →₀ M} (a : u ∈ W.totalGrade h (n+1))
    (e : z ∈ W.totalGrade h n) (b : B) :
    lift W X P n b u z ∈ W.totalGrade (height h) (n+1) :=
  remove_total W (n:=n+2) (P.walk_grade X (start_degree W a e b) (2*(n+1)+1))

end HaefligerThurston.Cut
