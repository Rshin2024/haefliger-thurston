import RowsRoute

/-! Insert and remove blanks in the middle of a finite row. Every
transition is supported on two adjacent slots or changes nothing. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
variable {G : Type} [Group G] {A : G → Prop} {R : List Rule}
  {u v z : Word G} {W m n : ℕ}

def Twin (R : List Rule) (A : G → Prop) (W n : ℕ) (u v : Word G) :=
  Route R A W n u v ∧ Route R A W n v u

lemma Twin.join (h : Twin R A W n u v) (k : Twin R A W m v z) :
    Twin R A W (n+m) u z := by
  exact ⟨h.1.append k.1, (k.2.append h.2).mono le_rfl (by omega)⟩

lemma exchange (a : A 1) (p q : Word G) (e : G × G)
    (hp : RowIn A p) (hq : RowIn A q) (he : A e.1 ∧ A e.2)
    (hw : p.length + 2 + q.length ≤ W) :
    Twin R A W 1 (p ++ e :: blank G :: q) (p ++ blank G :: e :: q) := by
  have pre : Safe A W (p ++ e :: blank G :: q) := by
    refine ⟨by simp only [List.length_append,List.length_cons];omega,?_⟩
    exact (clean_cat ..).mpr ⟨hp,(clean_cons ..).mpr ⟨he,(clean_cons ..).mpr ⟨⟨a,a⟩,hq⟩⟩⟩
  have post : Safe A W (p ++ blank G :: e :: q) := by
    refine ⟨by simp only [List.length_append,List.length_cons];omega,?_⟩
    exact (clean_cat ..).mpr ⟨hp,(clean_cons ..).mpr ⟨⟨a,a⟩,(clean_cons ..).mpr ⟨he,hq⟩⟩⟩
  have r := swap_uses he.1 he.2
  constructor
  · apply Route.one a pre post
    have h := local_step (R:=R) (a:=0) (b:=0) (by simp [extra]) r p q rfl rfl
    simpa only [zeros,List.replicate_zero,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append,Prod.mk.eta] using h
  · apply Route.one a post pre
    have h := local_step (R:=R) (a:=0) (b:=0) (by simp [extra]) (reverse_use r) p q rfl rfl
    simpa only [zeros,List.replicate_zero,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append,Prod.mk.eta] using h

theorem one_blank (a : A 1) (p q : Word G) (hp : RowIn A p) (hq : RowIn A q)
    (hw : p.length + 1 + q.length ≤ W) :
    Twin R A W (q.length+1) (p++q) (p++blank G::q) := by
  induction q generalizing p with
  | nil =>
    rw [List.append_nil]
    have pre : Safe A W p := ⟨by omega,hp⟩
    have post : Safe A W (p++[blank G]) := by
      refine ⟨by simp only [List.length_append,List.length_cons,List.length_nil];omega,
        (clean_cat ..).mpr ⟨hp,clean_zeros a 1⟩⟩
    have e (i) : entry (p++[blank G]) i = entry p i := pad_entry p 1 i
    exact ⟨Route.one a pre post (keep a (fun i => (e i).symm)),Route.one a post pre (keep a e)⟩
  | cons e q ih =>
    obtain ⟨he,hq⟩ := (clean_cons ..).mp hq
    rw [List.length_cons] at hw
    have h := ih (p++[e]) ((clean_cat ..).mpr ⟨hp,(clean_cons ..).mpr ⟨he,clean_nil⟩⟩)
      hq (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h
    exact h.join (exchange a p q e hp hq he (by omega))

theorem blanks (a : A 1) (p q : Word G) (hp : RowIn A p) (hq : RowIn A q)
    (hw : p.length + n + q.length ≤ W) :
    Twin R A W (n*(q.length+1)) (p++q) (p++zeros G n++q) := by
  induction n with
  | zero =>
    have h : Safe A W (p++q) := ⟨by rw [List.length_append];omega,(clean_cat ..).mpr ⟨hp,hq⟩⟩
    have e : p ++ zeros G 0 = p := List.append_nil p
    rw [e]
    exact ⟨Route.idle a h,Route.idle a h⟩
  | succ n ih =>
    have j := one_blank (R:=R) (W:=W) a (p++zeros G n) q ((clean_cat ..).mpr ⟨hp,clean_zeros a n⟩) hq
      (by rw [List.length_append,zero_count];omega)
    have h := (ih (by omega)).join j
    rw [Nat.succ_mul]
    simpa only [zeros,List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append]
      using h

end HaefligerThurston.Rows
