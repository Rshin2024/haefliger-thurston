import RowsArrays

/-! Group pointwise substitutions by a finite index. Auxiliary maps
are masked outside the rows on which their rule is used. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Book} {m : ℕ} {D : Set E} {A : Row → Diff E → Prop} {p : Row → Word (Diff E)}

def later (i : Row) : Row := (i.1,i.2+1)

structure Valid (B : Book) (m : ℕ) (A : Row → Diff E → Prop) (p : Row → Word (Diff E))
    (i : Row) (r : Rule) (s : ℕ) (z : r.Alphabet → Diff E) : Prop where
  limit : s ≤ 2 * room B m i
  aux : ∀ t, A (stageAt B m i) (z t)
  old : ∀ k < r.width, entry (p i) (s+k) = instantiate r.before z k
  new : ∀ k < r.width, entry (p (later i)) (s+k) = instantiate r.after z k
  outside : ∀ j, ¬(s ≤ j ∧ j < s+r.width) → entry (p i) j = entry (p (later i)) j

lemma valid_key {i : Row} (h : Step B.rules (A (stageAt B m i)) (p i) (p (later i)))
    (u : (p i).length ≤ room B m i) (v : (p (later i)).length ≤ room B m i) :
    ∃ k : Fin (extra B.rules).length, ∃ s z, Valid B m A p i ((extra B.rules).get k) s z := by
  obtain ⟨_,r,hr,s,hs,z,a,l,t,e⟩ := h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨j,s,z,by omega,a,l,t,e⟩

variable [ProperSpace E]

theorem by_rule (h : Bounds D A) (r : Rule) (tag : Row → Prop)
    (w : ∀ i, tag i → ∃ s z, Valid B m A p i r s z) :
    Nonempty (RuleAt (tabulate p) tag D) := by
  have a (i : Row) : ∃ s z, tag i → Valid B m A p i r s z := by
    by_cases hi : tag i
    · obtain ⟨s,z,e⟩ := w i hi
      exact ⟨s,z,fun _ => e⟩
    · exact ⟨0,fun _ => 1,fun t => False.elim (hi t)⟩
  choose s z e using a
  refine ⟨{
    rule := r
    s := s
    z := fun q i => z i q
    aux := fun q => h.station (x:=fun i => z i q) (B:=B) (m:=m)
      (fun i hi => (e i hi).limit) (fun i hi => (e i hi).aux q)
    old := fun i hi => (e i hi).old
    new := fun i hi => (e i hi).new
    outside := fun i hi => (e i hi).outside
  }⟩

theorem choose_rules (h : Bounds D A)
    (v : ∀ i, Step B.rules (A (stageAt B m i)) (p i) (p (later i)))
    (l : ∀ i, (p i).length ≤ room B m i)
    (n : ∀ i, (p (later i)).length ≤ room B m i) :
    ∃ key : Row → ℕ, (∀ i, key i < (extra B.rules).length) ∧
      ∀ k < (extra B.rules).length, Nonempty (RuleAt (tabulate p) (fun i => key i = k) D) := by
  choose key s z e using fun i => valid_key (p:=p) (B:=B) (m:=m) (A:=A)
    (v i) (l i) (n i)
  refine ⟨fun i => (key i).val,fun i => (key i).isLt,fun k hk => ?_⟩
  apply by_rule (B:=B) (m:=m) h ((extra B.rules).get ⟨k,hk⟩)
  intro i hi
  have eq : (⟨k,hk⟩ : Fin (extra B.rules).length) = key i := Fin.ext hi.symm
  rw [eq]
  exact ⟨_,_,e i⟩

end HaefligerThurston.Rows
