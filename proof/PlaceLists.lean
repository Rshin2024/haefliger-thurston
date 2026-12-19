import PlaceDomain

/-!
# Finite geometric data for repairing one integral chain

A single finite list of labels suffices for each homogeneous chain.
Within the fitting domain one may take a strict common strip at each
slot. For the larger chain, the slots that have to be moved are finite.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Filter Set Metric Real Refinement

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}
  {M : Model} {n : ℕ} {r : I → ℝ}

def span (l : List (M.obj n)) :=
  AddSubgroup.closure {z | ∃ x ∈ l, z = Model.red x}

lemma span_mono {s t : List (M.obj n)} (e : ∀ x ∈ s, x ∈ t) : span s ≤ span t := by
  apply AddSubgroup.closure_mono
  rintro z ⟨x,hx,rfl⟩
  exact ⟨x,e _ hx,rfl⟩

lemma span_list {P : M.obj n → Prop} {z : M.A}
    (h : z ∈ AddSubgroup.closure {y | ∃ x : M.obj n, P x ∧ y = Model.red x}) :
    ∃ l : List (M.obj n), (∀ x ∈ l, P x) ∧ z ∈ span l := by
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨[],by simp,AddSubgroup.zero_mem _⟩
  | mem _ e =>
    obtain ⟨x,hx,rfl⟩ := e
    exact ⟨[x],by simpa using hx,AddSubgroup.subset_closure ⟨x,List.mem_singleton_self _,rfl⟩⟩
  | neg _ _ ih =>
    obtain ⟨l,hl,hz⟩ := ih
    exact ⟨l,hl,AddSubgroup.neg_mem _ hz⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨s,hs,hu⟩ := ih
    obtain ⟨t,ht,hv⟩ := ik
    refine ⟨s++t,?_,?_⟩
    · exact fun x hx => (List.mem_append.mp hx).elim (hs x) (ht x)
    · exact AddSubgroup.add_mem _
        ((span_mono (s:=s) (t:=s++t) (fun _ h => List.mem_append_left _ h)) hu)
        ((span_mono (s:=t) (t:=s++t) (fun _ h => List.mem_append_right _ h)) hv)

lemma grade_list {z : M.A} (h : z ∈ M.grade n) : ∃ l : List (M.obj n), z ∈ span l := by
  have he : M.grade n ≤ AddSubgroup.closure
      {y | ∃ x : M.obj n, True ∧ y = Model.red x} := by
    apply AddSubgroup.closure_mono
    rintro z ⟨x,rfl⟩
    exact ⟨x,trivial,rfl⟩
  obtain ⟨l,_,hl⟩ := span_list (he h)
  exact ⟨l,hl⟩

lemma list_bound (l : List (Simplex a ℝ E n)) :
    ∃ L : ℝ, 0 < L ∧ ∀ σ ∈ l, ∀ i t, Fixes (closedBall 0 L) ((σ.val i).val t) := by
  induction l with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons σ l ih =>
    obtain ⟨w,h⟩ := σ.property
    obtain ⟨R,hr,hR⟩ := h.supports
    obtain ⟨L,hl,he⟩ := ih
    refine ⟨max L R,hl.trans_le (le_max_left ..),?_⟩
    intro x hx i t
    rcases List.mem_cons.mp hx with rfl|hx
    · exact fixes_le (hR i t) ((box_ball (w.nonneg i) hr).trans
        (closedBall_subset_closedBall (le_max_right ..)))
    · exact fixes_le (he _ hx i t) (closedBall_subset_closedBall (le_max_left ..))

lemma fits_list_at (hr : ∀ i, 0 < r i) {l : List (Simplex a ℝ E n)}
    (h : ∀ x ∈ l, Fits r x) (i : I) :
    ∃ b : ℝ, 0 < b ∧ b < r i ∧ ∀ x ∈ l, ∀ t, Fixes (strip E b) ((x.val i).val t) := by
  induction l with
  | nil => exact ⟨r i/2,half_pos (hr i),half_lt_self (hr i),by simp⟩
  | cons x l ih =>
    obtain ⟨b,hb,he,hx⟩ := h x (List.mem_cons_self ..) i
    obtain ⟨c,hc,hf,hl⟩ := ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy))
    refine ⟨max b c,hb.trans_le (le_max_left ..),max_lt he hf,?_⟩
    intro y hy t
    rcases List.mem_cons.mp hy with rfl|hy
    · exact fixes_le (hx t) (fun z h => (show |z.1| ≤ b from h).trans (le_max_left b c))
    · exact fixes_le (hl _ hy t) (fun z h => (show |z.1| ≤ c from h).trans (le_max_right b c))

lemma Window.common (h : Window a r) (l : List (Simplex a ℝ E n)) :
    ∀ᶠ i in cofinite, ∀ x ∈ l, FitsAt r x i := by
  induction l with
  | nil => simp
  | cons x l ih =>
    filter_upwards [h.eventually x,ih] with i hi hj
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hi
    · exact hj _ hy

end HaefligerThurston.Placement.Linear
