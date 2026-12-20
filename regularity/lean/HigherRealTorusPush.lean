import HigherRealTorusCentered

/-! Evaluating finite signed lists by an arbitrary function on letters.
Only the comparison of adjacent products needs a multiplicative error. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples IntegralBar Homogeneous

variable {G H A I : Type} [Group G] [Group H] [AddCommGroup A]
  {n k m : ℕ} {P : A → Prop} {U : Set G} {T : Set (G × G)}

lemma sign_term {x : A} (h : Terms P k x) (a : ℕ) : Terms P k ((-1:ℤ)^a • x) := by
  induction a with
  | zero => rw [pow_zero,one_smul];exact h
  | succ a ih => rw [pow_succ,mul_neg_one,neg_smul];exact ih.neg

lemma sum_terms {f : I → A} (s : Finset I) (h : ∀ i ∈ s, Terms P k (f i)) :
    Terms P (s.card*k) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Terms.empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,add_mul,one_mul,add_comm (_*k) k]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

omit [Group H] in
lemma list_terms (w : ListOf H n) (f : Chains ℤ H n →+ A)
    (h : ∀ a ∈ w, Terms P k (f (gen ℤ a.2))) :
    Terms P (w.length*k) (f (IntegralBar.sum w)) := by
  induction w with
  | nil => rw [IntegralBar.sum,map_zero];exact Terms.empty
  | cons a w ih =>
    obtain ⟨b,v⟩ := a
    rw [IntegralBar.sum,map_add,List.length_cons,add_mul,one_mul,add_comm (_*k) k]
    refine Terms.add ?_ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    have hv := h _ (List.mem_cons_self ..)
    split
    · exact hv
    · rw [map_neg];exact hv.neg

def op (f : Vec H n → Chains ℤ G m) : Chains ℤ H n →+ Chains ℤ G m :=
  (linearCombination ℤ f).toAddMonoidHom

omit [Group G] [Group H] in
lemma op_gen (f : Vec H n → Chains ℤ G m) (v : Vec H n) : op f (gen ℤ v) = f v := by
  rw [op,gen,LinearMap.toAddMonoidHom_coe,linearCombination_single,one_smul]

def paint (f : H → G) : Chains ℤ H n →+ Chains ℤ G n :=
  op fun v => gen ℤ (f ∘ v)

omit [Group G] [Group H] in
lemma paint_gen (f : H → G) (v : Vec H n) : paint f (gen ℤ v) = gen ℤ (f ∘ v) :=
  op_gen _ _

def Small (U : Set G) (v : Vec G n) := Ratios U (List.ofFn (vertices v))
def Close (T : Set (G × G)) (v w : Vec G n) :=
  Ratios T (List.ofFn (fun i => (vertices v i,vertices w i)))

lemma Small.term {v : Vec G n} (h : Small U v) : Hall U n (back G n (gen ℤ v)) :=
  ⟨List.ofFn (vertices v),List.length_ofFn,h,back_gen _⟩

lemma Close.term {v w : Vec G n} (h : Close T v w) :
    Twin T n (back G n (gen ℤ v - gen ℤ w)) := by
  refine ⟨_,List.length_ofFn,h,?_⟩
  rw [map_sub,back_gen,back_gen,twin_value,List.map_ofFn,List.map_ofFn];rfl

omit [Group H] in
lemma paint_single (w : ListOf H n) (f : H → G)
    (h : ∀ a ∈ w, Small U (f ∘ a.2)) :
    Terms (Hall U n) w.length (back G n (paint f (IntegralBar.sum w))) := by
  have h₁ := list_terms (k:=1) w ((back G n).comp (paint (n:=n) f))
    (P:=Hall U n) (fun a ha => by
      rw [AddMonoidHom.comp_apply,paint_gen]
      exact .single (h a ha).term)
  rw [mul_one] at h₁
  exact h₁

omit [Group H] in
lemma paint_pair (w : ListOf H n) (f g : H → G)
    (h : ∀ a ∈ w, Close T (f ∘ a.2) (g ∘ a.2)) :
    Terms (Twin T n) w.length
      (back G n (paint f (IntegralBar.sum w) - paint g (IntegralBar.sum w))) := by
  have h₁ := list_terms (k:=1) w ((back G n).comp (paint (n:=n) f - paint (n:=n) g)) (P:=Twin T n)
      (fun a ha => by
        rw [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,paint_gen,paint_gen]
        exact .single (h a ha).term)
  rw [mul_one,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply] at h₁
  exact h₁

omit [Group G] in
lemma paint_push {K : Type} [Group K] (w : ListOf H n) (f : H →* K) (g : K → G) :
    paint g (push f (IntegralBar.sum w)) = paint (g ∘ f) (IntegralBar.sum w) := by
  induction w with
  | nil => simp [IntegralBar.sum]
  | cons a w ih =>
    obtain ⟨b,v⟩ := a
    rw [IntegralBar.sum,map_add,map_add,map_add,ih]
    split <;> simp only [map_neg,push_gen,paint_gen,Function.comp_assoc]

def mergeAt (j : Fin (n+1)) (v : Vec G (n+1)) : Vec G n := Fin.contractNth j (·*·) v

lemma paint_boundary (w : ListOf H (n+1)) (f : H → G)
    (h : ∀ a ∈ w, ∀ j, Close T (f ∘ mergeAt j a.2) (mergeAt j (f ∘ a.2))) :
    Terms (Twin T n) (w.length * (n+1))
      (back G n (paint f (IntegralBar.d (IntegralBar.sum w)) -
        IntegralBar.d (paint f (IntegralBar.sum w)))) := by
  let F : Chains ℤ H (n+1) →+ Normal G := (back G n).comp
    ((paint (n:=n) f).comp (IntegralBar.d (R:=ℤ) (G:=H) (n:=n)).toAddMonoidHom -
      (IntegralBar.d (R:=ℤ) (G:=G) (n:=n)).toAddMonoidHom.comp (paint (n:=n+1) f))
  refine list_terms (P:=Twin T n) (k:=n+1) w F ?_
  intro a ha
  unfold F
  rw [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,LinearMap.toAddMonoidHom_coe,
    paint_gen,d_gen,d_gen,map_add,paint_gen,map_sum]
  rw [show (f ∘ (fun i : Fin n => a.2 i.succ)) = fun i : Fin n => (f ∘ a.2) i.succ from rfl,
    add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,map_sum]
  simp only [map_zsmul,paint_gen]
  have he : n+1 = (Finset.univ : Finset (Fin (n+1))).card * 1 := by simp
  have aux : ∀ j : Fin (n+1), Terms (Twin T n) 1 (back G n
      ((-1:ℤ)^(j.val+1) • gen ℤ (f ∘ mergeAt j a.2) -
       (-1:ℤ)^(j.val+1) • gen ℤ (mergeAt j (f ∘ a.2)))) := by
    intro j
    rw [← smul_sub,map_zsmul]
    exact sign_term (.single (h _ ha j).term) _
  exact (sum_terms Finset.univ (fun j _ => aux j)).enlarge he.ge

end HaefligerThurston.Prelim
