import Range.TJoin

/-! Finite Boolean operations and coordinate inequalities for grid addresses. -/
namespace HTRange.Admissible
variable {p B : ℕ}

theorem empty (B : ℕ) : Admissible B (∅ : Set (Addr p)) := by
  simpa using (all (p := p) (B := B)).compl

theorem iInter {ι : Type*} [Finite ι] {S : ι → Set (Addr p)}
    (h : ∀ i, Admissible B (S i)) : Admissible B (⋂ i, S i) := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : Admissible B {a | ∀ i ∈ s, a ∈ S i} := by
    induction s using Finset.induction_on with
    | empty => simpa using (all (p := p) (B := B))
    | insert i s _ ih =>
      exact ((h i).inter ih).congr fun a _ => by simp
  exact (aux Finset.univ).congr fun a _ => by simp

theorem iUnion {ι : Type*} [Finite ι] {S : ι → Set (Addr p)}
    (h : ∀ i, Admissible B (S i)) : Admissible B (⋃ i, S i) := by
  exact (iInter (fun i => (h i).compl)).compl.congr fun a _ => by simp

theorem forall_mem {ι : Type*} [Finite ι] {P : ι → Addr p → Prop}
    (h : ∀ i, Admissible B {a | P i a}) :
    Admissible B {a : Addr p | ∀ i, P i a} :=
  (iInter h).congr fun a _ => by simp

theorem exists_mem {ι : Type*} [Finite ι] {P : ι → Addr p → Prop}
    (h : ∀ i, Admissible B {a | P i a}) :
    Admissible B {a : Addr p | ∃ i, P i a} :=
  (iUnion h).congr fun a _ => by simp

theorem singleton (B : ℕ) (a : Addr p) : Admissible B {a} := by
  have hs := forall_mem (P := fun i (x : Addr p) => x.2 i = a.2 i)
    (fun i => low (B := B) i (a.2 i))
  apply ((depth (B := B) a.1).inter hs).congr
  intro x _
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h => Prod.ext h.1 (funext h.2), fun h => h ▸ ⟨rfl, fun _ => rfl⟩⟩

theorem nat_lt {f : Addr p → ℕ} (hf : ∀ j, Admissible B {a | f a = j}) (k : ℕ) :
    Admissible B {a | f a < k} := by
  apply (exists_mem (P := fun i : Fin k => fun a => f a = i.val)
    (fun i => hf i.val)).congr
  intro a _
  change (∃ i : Fin k, f a = i.val) ↔ f a < k
  exact ⟨fun ⟨i, hi⟩ => hi.symm ▸ i.isLt, fun h => ⟨⟨f a, h⟩, rfl⟩⟩

theorem nat_le {f : Addr p → ℕ} (hf : ∀ j, Admissible B {a | f a = j}) (k : ℕ) :
    Admissible B {a | f a ≤ k} :=
  (nat_lt hf (k+1)).congr fun _ _ => Nat.lt_succ_iff

theorem le_nat {f : Addr p → ℕ} (hf : ∀ j, Admissible B {a | f a = j}) (k : ℕ) :
    Admissible B {a | k ≤ f a} :=
  (nat_lt hf k).compl.congr fun _ _ => by simp

theorem lt_nat {f : Addr p → ℕ} (hf : ∀ j, Admissible B {a | f a = j}) (k : ℕ) :
    Admissible B {a | k < f a} :=
  (nat_le hf k).compl.congr fun _ _ => by simp

theorem depth_lt (B k : ℕ) : Admissible B {a : Addr p | a.1 < k} := nat_lt depth k
theorem depth_le (B k : ℕ) : Admissible B {a : Addr p | a.1 ≤ k} := nat_le depth k
theorem lt_depth (B k : ℕ) : Admissible B {a : Addr p | k < a.1} := lt_nat depth k
theorem le_depth (B k : ℕ) : Admissible B {a : Addr p | k ≤ a.1} := le_nat depth k

theorem low_lt (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | a.2 i < k} := nat_lt (low i) k
theorem low_le (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | a.2 i ≤ k} := nat_le (low i) k
theorem lt_low (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | k < a.2 i} := lt_nat (low i) k
theorem le_low (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | k ≤ a.2 i} := le_nat (low i) k

theorem high_lt (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | B ^ a.1 - a.2 i < k} := nat_lt (high i) k
theorem high_le (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | B ^ a.1 - a.2 i ≤ k} := nat_le (high i) k
theorem lt_high (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | k < B ^ a.1 - a.2 i} := lt_nat (high i) k
theorem le_high (B : ℕ) (i : Fin p) (k : ℕ) :
    Admissible B {a : Addr p | k ≤ B ^ a.1 - a.2 i} := le_nat (high i) k

end HTRange.Admissible
