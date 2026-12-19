import CutTermination

/-! Remove the old summand in the cone and desuspend the lists
with at least one cut. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

abbrev Index (B I : Type) := (B × List B) × I

def embed (p : Index B I) : All B I := (p.1.1 :: p.1.2,p.2)

def height (h : I → ℕ) (p : Index B I) := p.1.2.length + h p.2

lemma degree_embed (h : I → ℕ) (p : Index B I) : degree h (embed p) = height h p + 1 := by
  dsimp only [degree,embed,height,List.length_cons]
  omega

lemma inj : Function.Injective (embed (B:=B) (I:=I)) := by
  rintro ⟨⟨a,l⟩,i⟩ ⟨⟨b,t⟩,j⟩ e
  simpa only [embed,Prod.mk.injEq,List.cons.injEq,and_assoc] using e

def removeAt : All B I → M →+ (Index B I →₀ M)
  | ([],_) => 0
  | (b::l,i) => singleAddHom ((b,l),i)

def remove : Col B I M →+ (Index B I →₀ M) := liftAddHom removeAt

lemma remove_nil (i : I) (z : M) : (remove (B:=B)) (single ([],i) z) = 0 := by
  rw [remove,liftAddHom_apply_single];rfl

lemma remove_embed (p : Index B I) (z : M) :
    remove (single (embed p) z) = single p z := by
  rw [remove,liftAddHom_apply_single];rfl

lemma remove_cons (b : B) (l : List B) (i : I) (z : M) :
    remove (single (b::l,i) z) = single ((b,l),i) z :=
  remove_embed ((b,l),i) z

lemma remove_line (x : I →₀ M) : (remove (B:=B)) (line [] x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i z _ _ _ ih => rw [map_add,line_one,map_add,remove_nil,ih,zero_add]

lemma remove_at (x : Col B I M) (p : Index B I) : remove x p = x (embed p) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add q z _ _ _ ih =>
    rw [map_add,Finsupp.add_apply,Finsupp.add_apply,ih]
    obtain ⟨l,i⟩ := q
    cases l with
    | nil =>
      have e : embed p ≠ ([],i) := by simp [embed]
      rw [remove_nil,Finsupp.zero_apply,single_eq_of_ne e]
    | cons b l =>
      change remove (single (embed ((b,l),i)) z) p + _ =
        single (embed ((b,l),i)) z (embed p) + _
      rw [remove_embed]
      by_cases e : p=((b,l),i)
      · rw [e,single_eq_same,single_eq_same]
      · rw [single_eq_of_ne e,single_eq_of_ne (inj.ne e)]

lemma mem_remove {x : Col B I M} {p : Index B I} :
    p ∈ (remove x).support ↔ embed p ∈ x.support := by
  rw [mem_support_iff,remove_at,mem_support_iff]

lemma remove_act (x : Col B I A) (a : A) :
    remove (act a x) = act a (remove x) := by
  apply Finsupp.ext
  intro p
  rw [remove_at,act_coeff,act_coeff,remove_at]

lemma remove_attach (W : Left L M) (x : Col B I A) (z : M) :
    remove (W.attach x z) = W.attach (remove x) z := by
  apply Finsupp.ext
  intro p
  rw [remove_at,W.attach_apply,W.attach_apply,remove_at]

end HaefligerThurston.Cut
