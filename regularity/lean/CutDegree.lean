import CutTensor

/-! Grading, strict lower triangularity and evaluation on a cut face. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

def tensor (x : I →₀ M) : Raw B →+ Col B I M := (AddMonoidHom.eval x).comp cross

lemma tensor_word (x : I →₀ M) (t : List B) : tensor x (word t) = line t x := by
  rw [tensor,AddMonoidHom.comp_apply,cross_word];rfl

lemma face_mem (l : List B) (x : I →₀ M) {P : AddSubgroup (Col B I M)}
    (e : ∀ t, Face l t → line t x ∈ P) : cross (faces l) x ∈ P :=
  map_words (f:=tensor x) (fun t u => by rw [tensor_word]; exact e t u) (faces_words l)

lemma face_rule (l : List B) (x : I →₀ M) (f : Col B I M →+ N) (g : Raw B →+ N)
    (e : ∀ t, Face l t → f (line t x) = g (word t)) :
    f (cross (faces l) x) = g (faces l) := by
  apply eq_of_span (f:=f.comp (tensor x)) _ (faces_words l)
  rintro _ ⟨t,h,rfl⟩
  rw [AddMonoidHom.comp_apply,tensor_word,e t h]

lemma degree_at (l : List B) (i : I) : degree h (l,i) = h i+l.length := Nat.add_comm _ _

lemma small (X : Matrix L h) : Decreases (degree (B:=B) h) (row X) := by
  rintro ⟨l,i⟩
  rw [row,degree_at]
  dsimp only
  apply AddSubgroup.add_mem
  · apply face_mem
    intro t u
    rw [line_one]
    exact single_low _ (by rw [degree_at];have := u.length;omega)
  · exact place_low (degree_at l) (sign_mem _ (X.small _))

lemma homogeneous (X : Matrix L h) : Weights L (degree (B:=B) h) (row X) := by
  rintro ⟨l,i⟩
  rw [row,degree_at]
  dsimp only
  apply AddSubgroup.add_mem
  · apply face_mem
    intro t u
    rw [line_one]
    exact single_degree _ _ (by rw [degree_at];have := u.length;omega) L.unit
  · by_cases a : h i = 0
    · have b := X.small i
      rw [a] at b
      rw [low_zero b,map_zero,map_zero]
      exact AddSubgroup.zero_mem _
    have t := place_grade (degree_at (h:=h) l) (sign_mem l.length (X.homogeneous i))
    rw [show (h i-1)+l.length=h i+l.length-1 by omega] at t
    exact t

end HaefligerThurston.Cut
