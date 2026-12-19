import PathsEventsTerms

/-!
# The finite event set of an ordinary column

Pair a target key with one surviving normalized letter. Every pair
carries its signed integer multiplicity. The action is the exact sum
of the resulting restricted single-letter operations.
-/

noncomputable section
namespace HaefligerThurston.Paths.Events
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {N F : ℕ} {E : Alphabet L K} {T : Motion E I N F}
  {q u : Index J K} {π : J → I} {keep : J → Prop}

def introduce (q : Index J K) : (K →₀ ℤ) →+ (Index J K × K) →₀ ℤ :=
  liftAddHom fun k => singleAddHom (q,k)

lemma introduce_one (q : Index J K) (k : K) (m : ℤ) :
    introduce q (single k m) = single (q,k) m := liftAddHom_apply_single _ _ _

lemma introduce_val (q u : Index J K) (k : K) (a : K →₀ ℤ) :
    introduce q a (u,k) = if u=q then a k else 0 := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add j z v _ _ ih =>
    rw [map_add,Finsupp.add_apply,ih,introduce_one,Finsupp.add_apply]
    by_cases e : u=q
    · subst u;simp [Finsupp.single_apply]
    simp [e]

def records (E : Alphabet L K) : Finite J K A →+ (Index J K × K) →₀ ℤ :=
  liftAddHom fun i => (introduce i).comp E.coord

lemma records_one (E : Alphabet L K) (u : Index J K) (a : A) :
    records E (single u a) = introduce u (E.coord a) := liftAddHom_apply_single _ _ _

lemma records_val (E : Alphabet L K) (x : Finite J K A) (u : Index J K) (k : K) :
    records E x (u,k) = E.coord (x u) k := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j z v _ _ ih =>
    rw [map_add,Finsupp.add_apply,ih,records_one,introduce_val,Finsupp.add_apply,map_add,
      Finsupp.add_apply]
    by_cases e : u=j
    · subst j;simp
    rw [Finsupp.single_eq_of_ne e,ite_eq_right e,map_zero,Finsupp.zero_apply]

def labels (E : Alphabet L K) (keep : J → Prop) (q : Index J K) :=
  records E ((matrix E keep).row q)

lemma labels_val (E : Alphabet L K) (keep : J → Prop) (q u : Index J K) (k : K) :
    labels E keep q (u,k) = E.coord ((matrix E keep).row q u) k :=
  records_val _ _ _ _

lemma labels_mem {k : K} :
    (u,k) ∈ (labels E keep q).support ↔ k ∈ (E.coord ((matrix E keep).row q u)).support := by
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,labels_val]

lemma label_cost (g : T.flies π q.2) (e : height E q ≤ N) (keep : J → Prop) :
    Terms (Pos.unit (fun _ => True)) (fee N F) (labels E keep q) := by
  apply (row_terms T π keep g e).change
  rintro _ ⟨u,k,_,_,rfl⟩
  rw [records_one,E.index,introduce_one]
  exact ⟨_,trivial,rfl⟩

lemma count (g : T.flies π q.2) (e : height E q ≤ N) (keep : J → Prop) :
    (labels E keep q).support.card ≤ fee N F := by
  apply Pos.named_count (Q:=fun _ a => a=1)
  apply (label_cost g e keep).relax
  rintro _ ⟨u,_,rfl⟩;exact ⟨u,1,rfl,rfl⟩

lemma multiplicity (g : T.flies π q.2) (e : height E q ≤ N) (keep : J → Prop)
    (v : Index J K × K) : (labels E keep q v).natAbs ≤ fee N F := by
  have a := label_cost g e keep
  generalize h : labels E keep q=z at *
  clear h
  generalize b : fee N F=n at *
  clear b
  induction a with
  | zero => simp
  | single a =>
    obtain ⟨u,_,rfl⟩ := a
    by_cases w : v=u
    · subst v;rw [Finsupp.single_eq_same];exact le_rfl
    rw [Finsupp.single_eq_of_ne w];exact Nat.zero_le _
  | neg _ ih => rwa [Finsupp.neg_apply,Int.natAbs_neg]
  | add _ _ ih ik =>
    rw [Finsupp.add_apply];exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih ik)
  | enlarge _ l ih => exact ih.trans l

def deliver (E : Alphabet L K) (W : Left L M) (z : M) :
    ((Index J K × K) →₀ ℤ) →+ Finite J K M :=
  (Finsupp.linearCombination ℤ (fun v => single v.1 (W.act (E.atom v.2) z))).toAddMonoidHom

lemma deliver_one (E : Alphabet L K) (W : Left L M) (z : M) (v : Index J K × K) (m : ℤ) :
    deliver E W z (single v m) = m • single v.1 (W.act (E.atom v.2) z) := by
  rw [deliver,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single]

lemma deliver_records (E : Alphabet L K) (W : Left L M) (z : M) (v : Finite J K A) :
    deliver E W z (records E v) = W.attach v z := by
  refine each_eq (v:=v) ((deliver E W z).comp (records E)) (W.atCoeff z) ?_
  intro u _
  have h : ((deliver E W z).comp (records E)).comp (singleAddHom u) =
      (W.atCoeff z).comp (singleAddHom u) := by
    apply E.ext
    intro k
    change deliver E W z (records E (single u (E.atom k))) = W.atCoeff z (single u (E.atom k))
    rw [records_one,E.index,introduce_one,deliver_one,one_smul,W.atCoeff_single]
  exact DFunLike.congr_fun h _

theorem events (E : Alphabet L K) (W : Left L M) (keep : J → Prop) (q : Index J K) (z : M) :
    W.run (matrix E keep) (single q z) =
      single q (sign _ (height E q) (W.d z)) +
        ∑ v ∈ (labels E keep q).support,
          labels E keep q v • single v.1 (W.act (E.atom v.2) z) := by
  rw [W.run_single,← deliver_records E W z,← show labels E keep q =
    records E ((matrix E keep).row q) from rfl,each_sum]
  simp only [deliver_one]

end HaefligerThurston.Paths.Events
