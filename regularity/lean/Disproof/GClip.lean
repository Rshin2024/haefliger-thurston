import FiniteDirect.BoxSlabFill

/-! # Keeping the open strip between two blank levels

At a cut the incoming germ is horizontal on an ambient neighborhood.
This makes extension by the identity valid on both sides of each end.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace HTNegative.Reverse

open FiniteOrderTools.Strip
open FiniteTransport FiniteTransport.Box FiniteTransport.Plaque Filter
open scoped Topology

variable {n k j : ℕ} (D : Slab n) {l u a b : ℝ}

private def clipData (a b : ℝ) (T : Data n k) : Data n k :=
  fun p q x => if a < x D.r ∧ x D.r < b then T p q x else x

private lemma clip_in (T : Data n k) (p : Δ k) (x : E n)
    (h : a < x D.r ∧ x D.r < b) : Here (clipData D a b T) T p x := by
  filter_upwards [(Divides.coord_cont k D.r).continuousAt.eventually (lt_mem_nhds h.1),
    (Divides.coord_cont k D.r).continuousAt.eventually (gt_mem_nhds h.2)] with z hl hr
  exact ite_eq_left ⟨hl,hr⟩

private lemma clip_out (s : Germ (D.plain l u) k)
    (ha : Blank s D.r a) (hb : Blank s D.r b)
    (p : Δ k) (x : E n) (hx : x ∈ D.body l u)
    (h : ¬ (a < x D.r ∧ x D.r < b)) :
    Here (clipData D a b (rep s)) (Plaque.constant n k) p x := by
  by_cases he : x D.r = a ∨ x D.r = b
  · have hs : Here (rep s) (Plaque.constant n k) p x :=
      he.elim (ha p x hx) (hb p x hx)
    filter_upwards [hs] with z hz
    unfold clipData
    rw [hz]
    exact ite_self _
  rcases lt_or_gt_of_ne (show x D.r ≠ a from fun e => he (.inl e)) with h₁|h₁
  · filter_upwards [(Divides.coord_cont k D.r).continuousAt.eventually (gt_mem_nhds h₁)]
      with z hz
    exact ite_eq_right (fun e => (not_lt_of_ge (le_of_lt hz)) e.1)
  have h₂ : b < x D.r := lt_of_le_of_ne (le_of_not_gt (fun e => h ⟨h₁,e⟩))
    (fun e => he (.inr e.symm))
  filter_upwards [(Divides.coord_cont k D.r).continuousAt.eventually (lt_mem_nhds h₂)]
    with z hz
  exact ite_eq_right (fun e => (not_lt_of_ge (le_of_lt hz)) e.2)

private lemma clip_valid (hla : l < a) (hbu : b < u)
    (s : Germ (D.plain l u) k) (ha : Blank s D.r a) (hb : Blank s D.r b) :
    Box.Valid (D.region l u True True ∅) (clipData D a b (rep s)) := by
  constructor
  · intro p x hx
    by_cases hi : a < x D.r ∧ x D.r < b
    · obtain ⟨φ,ψ,h⟩ := (valid s).chart p x hx
      exact ⟨φ,ψ,h.congr ((clip_in D (rep s) p x hi).mono fun _ e => e.symm)⟩
    · obtain ⟨φ,ψ,h⟩ := (constant_valid (D.plain l u) k).chart p x hx
      exact ⟨φ,ψ,h.congr ((clip_out D s ha hb p x hx hi).mono fun _ e => e.symm)⟩
  · rintro p x ⟨hx,hm⟩
    by_cases hi : a < x D.r ∧ x D.r < b
    · have hs : D.side x := by
        rcases hm with hs|hl|hu|he
        · exact hs
        · exact False.elim ((not_lt_of_ge hla.le) (hl.2 ▸ hi.1 : a < l))
        · exact False.elim ((not_lt_of_ge hbu.le) (hu.2 ▸ hi.2 : u < b))
        · exact False.elim (Finset.notMem_empty _ he)
      exact ((clip_in D (rep s) p x hi).and ((valid s).fixed p x ⟨hx,.inl hs⟩)).mono
        fun _ e => e.1.trans e.2
    exact clip_out D s ha hb p x hx hi

/-- Keep the part of a germ strictly between the two levels. An inadmissible
generator is sent to the zero chain. -/
def clip (l u a b : ℝ) (k : ℕ) :
    (obj (D.plain l u)).Ch k →ₗ[ℤ] (obj (D.region l u True True ∅)).Ch k := by
  classical
  exact Finsupp.linearCombination ℤ fun s : Germ (D.plain l u) k =>
    if h : l < a ∧ a < b ∧ b < u ∧ Blank s D.r a ∧ Blank s D.r b then
      (obj (D.region l u True True ∅)).gen
        (ofData _ _ (clip_valid D h.1 h.2.2.1 s h.2.2.2.1 h.2.2.2.2))
    else 0

private lemma clip_gen_data (hla : l < a) (hab : a < b) (hbu : b < u)
    (s : Germ (D.plain l u) k) (ha : Blank s D.r a) (hb : Blank s D.r b) :
    clip D l u a b k ((obj (D.plain l u)).gen s) =
    (obj (D.region l u True True ∅)).gen (ofData _ _ (clip_valid D hla hbu s ha hb)) := by
  classical
  erw [clip, Obj.gen, Finsupp.linearCombination_single, one_smul,
    dite_eq_left (show l < a ∧ a < b ∧ b < u ∧ Blank s D.r a ∧ Blank s D.r b from
      ⟨hla,hab,hbu,ha,hb⟩)]

theorem clip_gen (hla : l < a) (hab : a < b) (hbu : b < u)
    (s : Germ (D.plain l u) k) (ha : Blank s D.r a) (hb : Blank s D.r b) :
    ∃ t : Germ (D.region l u True True ∅) k,
      clip D l u a b k ((obj (D.plain l u)).gen s) =
        (obj (D.region l u True True ∅)).gen t ∧
      ∀ p x, x ∈ D.body l u →
        ((a < x D.r ∧ x D.r < b) → Here (rep t) (rep s) p x) ∧
        (¬ (a < x D.r ∧ x D.r < b) → Here (rep t) (Plaque.constant n k) p x) := by
  refine ⟨_,clip_gen_data D hla hab hbu s ha hb,?_⟩
  intro p x hx
  have ht := rep_ofData _ _ (clip_valid D hla hbu s ha hb) p x hx
  exact ⟨fun hi => (ht.and (clip_in D _ p x hi)).mono fun _ e => e.1.trans e.2,
    fun ho => (ht.and (clip_out D s ha hb p x hx ho)).mono fun _ e => e.1.trans e.2⟩

private theorem clip_pull (hla : l < a) (hbu : b < u)
    (s : Germ (D.plain l u) k) (ha : Blank s D.r a) (hb : Blank s D.r b)
    (v : V j → V k) :
    pull v (ofData _ _ (clip_valid D hla hbu s ha hb)) =
      ofData _ _ (clip_valid D hla hbu (pull v s) (blank_pull ha v) (blank_pull hb v)) := by
  rw [pull_ofData]
  apply ofData_eq.mpr
  intro p x hx
  filter_upwards [rep_pull v s p x hx] with z hz
  unfold restrictData FiniteAtlasTools.endpoints clipData at *
  rw [hz]

theorem clip_d (hla : l < a) (hab : a < b) (hbu : b < u)
    (z : (obj (D.plain l u)).Ch (k+1))
    (ha : (gap (D.plain l u) D.r a).Support z)
    (hb : (gap (D.plain l u) D.r b).Support z) :
    (obj (D.region l u True True ∅)).d k (clip D l u a b (k+1) z) =
      clip D l u a b k ((obj (D.plain l u)).d k z) := by
  apply Obj.on_support (((obj (D.region l u True True ∅)).d k).comp
    (clip D l u a b (k+1))) ((clip D l u a b k).comp ((obj (D.plain l u)).d k)) z
  intro s hs
  erw [LinearMap.comp_apply, LinearMap.comp_apply, clip_gen_data D hla hab hbu s (ha s hs)
    (hb s hs), Obj.d_gen, Obj.d_gen, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  have e := clip_gen_data D hla hab hbu (pull i.succAbove s)
    (blank_pull (ha s hs) i.succAbove) (blank_pull (hb s hs) i.succAbove)
  exact congrArg (fun w => (-1:ℤ)^i.val • w)
    ((congrArg (obj (D.region l u True True ∅)).gen
      (clip_pull D hla hbu s (ha s hs) (hb s hs) i.succAbove)).trans e.symm)

end HTNegative.Reverse
