import HigherRealTorusEdges

/-! The section into unnormalized inhomogeneous bars and the return to
right-normalized homogeneous representatives. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Homogeneous IntegralBar Refinement Refinement.Tuples Finsupp

variable {G B : Type} [Group G] [AddCommGroup B] {n : ℕ}

lemma edge_raw_chain (z : Raw G) :
    edgeRaw G n (boundary G z) = IntegralBar.d (edgeRaw G (n+1) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of v =>
    change edgeRaw G n (boundary G (word v)) = IntegralBar.d (edgeRaw G (n+1) (word v))
    rw [boundary_word]
    by_cases h : v.length = n+2
    · obtain ⟨w,rfl⟩ := of_length h
      rw [edgeRaw_on,edgeRaw_faces]
    · rw [show edgeRaw G (n+1) (word v) = 0 from build_off _ _ h,map_zero]
      apply AddSubgroup.mem_bot.mp
      apply map_words _ (faces_words v)
      intro us hu
      exact AddSubgroup.mem_bot.mpr (build_off _ _ (by have := hu.length;omega))
  | add _ _ i j => simp only [map_add,i,j]
  | neg _ i => simp only [map_neg,i]

lemma edge_removed (G : Type) [Group G] (n : ℕ) :
    removed G ≤ ((edgeRaw G n).comp (liftAlt G)).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl|h)
  · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,
      liftAlt_word,alternate]
    exact build_off _ _ (by simp)
  · apply (AddSubgroup.closure_le _).mpr _ h
    rintro _ ⟨xs,hx,rfl⟩
    rw [SetLike.mem_coe,AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,liftAlt_word,
      alt_removed hx,map_zero]

def toBar (G : Type) [Group G] (n : ℕ) : Normal G →+ Chains ℤ G n :=
  QuotientAddGroup.lift (removed G) _ (edge_removed G n)

lemma toBar_q (z : Raw G) : toBar G n (q G z) = edgeRaw G n (liftAlt G z) := rfl

lemma toBar_simplex (v : List G) : toBar G n (simplex v) = edgeRaw G n (alternate v) := by
  rw [simplex,toBar_q,liftAlt_word]

theorem toBar_chain (z : Normal G) :
    toBar G n (Refinement.Tuples.d G z) = IntegralBar.d (toBar G (n+1) z) := by
  obtain ⟨z,rfl⟩ := representative z
  rw [d_q,toBar_q,toBar_q,← alt_chain,edge_raw_chain]

lemma edge_shift_raw (a : G) (z : Raw G) :
    edgeRaw G n (reindex (fun x => x*a) z) = edgeRaw G n z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of v =>
    change edgeRaw G n (reindex _ (word v)) = edgeRaw G n (word v)
    rw [reindex_word]
    by_cases h : v.length = n+1
    · obtain ⟨w,rfl⟩ := of_length h
      rw [List.map_ofFn,edgeRaw_on,edgeRaw_on,edge_shift]
    · exact (build_off _ _ (by rw [List.length_map]; exact h)).trans (build_off _ v h).symm
  | add _ _ i j => simp only [map_add,i,j]
  | neg _ i => simp only [map_neg,i]

theorem toBar_shift (a : G) (z : Normal G) :
    toBar G n (induced (fun x => x*a) z) = toBar G n z := by
  obtain ⟨z,rfl⟩ := representative z
  rw [induced_q,toBar_q,toBar_q]
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of v =>
    change edgeRaw G n (liftAlt G (reindex _ (word v))) = edgeRaw G n (liftAlt G (word v))
    rw [reindex_word,liftAlt_word,liftAlt_word,← alt_natural,edge_shift_raw]
  | add _ _ i j => simp only [map_add,i,j]
  | neg _ i => simp only [map_neg,i]

def back (G : Type) [Group G] (n : ℕ) : Chains ℤ G n →+ Normal G :=
  (Finsupp.linearCombination ℤ (fun v : Vec G n => simplex (List.ofFn (vertices v)))).toAddMonoidHom

lemma back_gen (x : Vec G n) : back G n (gen ℤ x) = simplex (List.ofFn (vertices x)) := by
  rw [back,gen,LinearMap.toAddMonoidHom_coe,linearCombination_single,one_smul]

def Invariant (f : Normal G →+ B) :=
  ∀ (a : G) (v : List G), f (simplex (v.map (fun x => x*a))) = f (simplex v)

lemma Invariant.word {f : Normal G →+ B} (h : Invariant f) (v : List G)
    (e : v.length = n+1) : f (back G n (edgeRaw G n (word v))) = f (simplex v) := by
  obtain ⟨u,rfl⟩ := of_length e
  rw [edgeRaw_on,back_gen,oriented]
  exact h _ _

lemma Invariant.section_id {f : Normal G →+ B} (h : Invariant f) (v : List G)
    (e : v.length = n+1) : f (back G n (toBar G n (simplex v))) = f (simplex v) := by
  rw [toBar_simplex,← alt_section v]
  have ht := alt_packet (S:=Set.univ) (v:=v) (fun _ _ => Set.mem_univ _)
  have he := ht.mem ((f.comp ((back G n).comp (edgeRaw G n)) - f.comp (q G)).ker) (by
    rintro _ ⟨xs,hx,_,rfl⟩
    rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,sub_eq_zero]
    exact h.word xs (hx.trans e))
  exact sub_eq_zero.mp he

lemma Invariant.chain {f : Normal G →+ B} (h : Invariant f)
    (z : Chains ℤ G (n+1)) :
    f (Refinement.Tuples.d G (back G (n+1) z)) = f (back G n (IntegralBar.d z)) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => simp only [map_add,i,j]
  | single x a =>
    have he : f (Refinement.Tuples.d G (back G (n+1) (gen ℤ x))) =
        f (back G n (IntegralBar.d (gen ℤ x))) := by
      rw [back_gen,simplex,d_q,boundary_word]
      have ht : edgeRaw G n (faces (List.ofFn (vertices x))) = IntegralBar.d (gen ℤ x) := by
        rw [edgeRaw_faces,edge_vertices]
      rw [← ht]
      symm
      apply eq_of_span (f:=f.comp ((back G n).comp (edgeRaw G n))) (g:=f.comp (q G))
        _ (faces_words _)
      rintro _ ⟨v,hv,rfl⟩
      exact h.word v (by have := hv.length;rw [List.length_ofFn] at this;omega)
    rw [show Finsupp.single x a = a • gen ℤ x by simp [gen,Finsupp.smul_single]]
    simp only [map_zsmul,he]

end HaefligerThurston.Prelim
