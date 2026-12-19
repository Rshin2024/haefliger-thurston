import RapidIndex

/-! Uniform support for every entry of a finite recipe, extracted by
a diagonal argument on ordinary sequences. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Diff E} {a b : ℝ}

omit [NormedSpace ℝ E] in
lemma Inside.enlarge {u : Equiv.Perm E} (h : Inside u a) (e : a ≤ b) : Inside u b :=
  fun p hp => h p (e.trans_lt hp)

def Encloses (w : Word (Diff E → Diff E)) (u : Diff E) (b : ℝ) :=
  ∀ t ∈ w, Inside (t.1 u).val b ∧ Inside (t.2 u).val b

lemma Encloses.mono {w : Word (Diff E → Diff E)} (h : Encloses w u a) (e : a ≤ b) :
    Encloses w u b :=
  fun t ht => ⟨(h t ht).1.enlarge e,(h t ht).2.enlarge e⟩

variable [ProperSpace E]

theorem encloses_series {w : Word (Diff E → Diff E)} {x : ℕ → Diff E}
    (h : (scale E).Allowed w x) : ∃ r, ∀ i, Encloses w (x i) r := by
  induction w with
  | nil => exact ⟨0,fun _ _ h => False.elim (by simp at h)⟩
  | cons s t ih =>
    obtain ⟨r,hr⟩ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    obtain ⟨a,b⟩ := h s (List.mem_cons_self ..)
    obtain ⟨u,hu⟩ := (scale_iff.mp a).2
    obtain ⟨v,hv⟩ := (scale_iff.mp b).2
    refine ⟨max (max u v) r,fun i y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|e
    · exact ⟨(hu i).enlarge ((le_max_left _ _).trans (le_max_left _ _)),
        (hv i).enlarge ((le_max_right _ _).trans (le_max_left _ _))⟩
    · exact (hr i).mono (le_max_right _ _) _ e

theorem uniform_enclosure (W : (scale E).Splitting) (b : ℕ) :
    ∃ R : ℕ, b ≤ R ∧ ∃ m, ∀ x ∈ (scale E).U b m, Encloses W.w x R := by
  by_contra! h
  have k (i : ℕ) : ∃ x ∈ (scale E).U b i, ¬Encloses W.w x (b+i : ℕ) :=
    h (b+i) (by omega) i
  choose x hx hy using k
  obtain ⟨r,hr⟩ := encloses_series (W.preserves x ((scale E).diagonal b x hx))
  obtain ⟨N,hN⟩ := exists_nat_ge r
  exact hy N ((hr N).mono (hN.trans (Nat.cast_le.mpr (by omega))))

end HaefligerThurston.Rapid
