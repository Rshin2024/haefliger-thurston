import FiniteDirect.AboveCut
import FiniteDirect.AboveRegions

/-!
# A trace on an arbitrary target

One face can be moved to a left slab while the remaining active faces
are moved to a right slab. This uses only changes of representatives
within relative homotopy classes.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur
open scoped Topology unitInterval

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

abbrev Mark (k : ℕ) (y : Y) := {f : C(S k,Y) // Based y f}
abbrev Table (k : ℕ) (y : Y) := Fin (k+2) → Mark k y
abbrev Indices (k : ℕ) := Finset (Fin (k+2))

def blank (k : ℕ) (y : Y) : Mark k y := ⟨ContinuousMap.const _ y,fun _ _ => rfl⟩
def cls (a : Mark k y) : GroupAt k y := record (loop a.property)

lemma cls_eq {a b : Mark k y} : cls a = cls b ↔
    ∃ H : C(I × S k,Y), (∀ t, H (0,t) = a.val t) ∧ (∀ t, H (1,t) = b.val t) ∧
      ∀ r t, Rim t → H (r,t) = y :=
  same_record.trans (Sticks.homotopic_iff a.property b.property)

def mask (a : Table k y) (s : Indices k) (i : Fin (k+2)) : Mark k y :=
  if i ∈ s then a i else blank _ _

def draw (a : Table k y) (s : Indices k) : Cubical k y :=
  loop (trace_based (f:=fun i => (mask a s i).val) fun i => (mask a s i).property)

def value (a : Table k y) (s : Indices k) : GroupAt k y := record (draw a s)

lemma draw_face (a : Table k y) (s : Indices k) (u : B k)
    (i : Fin (k+2)) (z : S k) (h : project k u = insert i z) :
    draw a s u = if i ∈ s then (a i).val z else y := by
  change traceFaces (f:=fun j => (mask a s j).val)
    (fun j => (mask a s j).property) (box k u) = _
  rw [trace_eval _ _ i z h]
  unfold mask
  split <;> rfl

lemma value_eq {a b : Table k y} {s t : Indices k}
    (e : ∀ i, cls (mask a s i) = cls (mask b t i)) : value a s = value b t :=
  same_record.mpr ((Sticks.homotopic_iff _ _).mpr
    (trace_rel (f:=fun i => (mask a s i).val) (g:=fun i => (mask b t i).val)
      (fun i => (mask a s i).property) (fun i => (mask b t i).property)
      (fun i => cls_eq.mp (e i))))

lemma value_change {a b : Table k y} (h : ∀ i, cls (a i) = cls (b i)) (s : Indices k) :
    value a s = value b s := by
  apply value_eq
  intro i
  unfold mask
  split
  · exact h i
  rfl

lemma fit_face (hk : 0 < k) (a : Mark k y) {i : Fin (k+2)} {V : Set (B k)}
    (ho : IsOpen V) (hv : ∃ u, Inside i u ∧ u ∈ V) :
    ∃ b : Mark k y, cls a = cls b ∧
      ∀ u z, project k u = insert i z → u ∉ V → b.val z = y := by
  obtain ⟨u,hi,hu⟩ := hv
  obtain ⟨U,hop,hn,hU⟩ := inside_patch hk hi ho hu
  obtain ⟨f,hf,e,g⟩ := fit_simplex a.property hop hn
  exact ⟨⟨f,hf⟩,same_record.mpr e,fun v z h he => g z fun hz => he (hU v z h hz)⟩

variable [NeZero k]

lemma isolate (a : Table k y) (s : Indices k) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ (c : I) (b : Table k y), (∀ j, cls (a j) = cls (b j)) ∧
      (∀ u z, project k u = insert i z → c ≤ u 0 → (b i).val z = y) ∧
      ∀ j ∈ s.erase i, ∀ u z, project k u = insert j z → u 0 ≤ c → (b j).val z = y := by
  obtain ⟨i,hi,c,hc,hd⟩ := separate s hs
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have ex (j : Fin (k+2)) : ∃ v : Mark k y, cls (a j) = cls v ∧
      (j = i → ∀ u z, project k u = insert j z → c ≤ u 0 → v.val z = y) ∧
      (j ∈ s.erase i → ∀ u z, project k u = insert j z → u 0 ≤ c → v.val z = y) := by
    by_cases h : j = i
    · subst j
      obtain ⟨v,e,hv⟩ := fit_face hk (a i) (V := {u | u 0 < c})
        (isOpen_lt (continuous_apply _) continuous_const) hc
      exact ⟨v,e,fun _ u z e h => hv u z e (not_lt.mpr h),
        fun h => (Finset.notMem_erase _ _ h).elim⟩
    by_cases g : j ∈ s.erase i
    · obtain ⟨v,e,hv⟩ := fit_face hk (a j) (V := {u | c < u 0})
        (isOpen_lt continuous_const (continuous_apply _)) (hd j g)
      exact ⟨v,e,fun e => (h e).elim,fun _ u z e h => hv u z e (not_lt.mpr h)⟩
    exact ⟨a j,rfl,fun e => (h e).elim,fun e => (g e).elim⟩
  choose b hb using ex
  exact ⟨i,hi,c,b,fun j => (hb j).1,(hb i).2.1 rfl,fun j h => (hb j).2.2 h⟩

lemma value_peel (a : Table k y) (s : Indices k) (hs : s.Nonempty) :
    ∃ i ∈ s, value a s = value a (s.erase i) + value a {i} := by
  obtain ⟨i,hi,c,b,e,l,r⟩ := isolate a s hs
  refine ⟨i,hi,?_⟩
  rw [value_change e,value_change e,value_change e]
  have h (u : B k) :
      (u 0 ≤ c → draw b s u = draw b {i} u ∧ draw b (s.erase i) u = y) ∧
      (c ≤ u 0 → draw b s u = draw b (s.erase i) u ∧ draw b {i} u = y) := by
    obtain ⟨j,z,hz⟩ := rim_insert (globe_rim k (box k u))
    have f : project k u = insert j z := hz.symm
    rw [draw_face _ _ _ _ _ f,draw_face _ _ _ _ _ f,draw_face _ _ _ _ _ f]
    by_cases q : j = i
    · subst j
      simpa [hi] using l u z f
    by_cases g : j ∈ s
    · have h₁ := r j (Finset.mem_erase.mpr ⟨q,g⟩) u z f
      simpa [q,g] using h₁
    simp [q,g]
  exact record_cut _ _ _ c (fun u h' => ((h u).1 h').1) (fun u h' => ((h u).2 h').1)
    (fun u h' => ((h u).2 h').2) (fun u h' => ((h u).1 h').2)

lemma value_empty (a : Table k y) : value a ∅ = 0 := by
  have h : draw a ∅ = GenLoop.const := by
    apply GenLoop.ext
    intro u
    obtain ⟨j,z,hz⟩ := rim_insert (globe_rim k (box k u))
    simpa using draw_face a ∅ u j z hz.symm
  rw [value,h]
  rfl

lemma value_sum [Nontrivial (Fin k)] (a : Table k y) (s : Indices k) :
    value a s = ∑ i ∈ s, value a {i} := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      rw [value_empty,Finset.sum_empty]
    obtain ⟨i,hi,he⟩ := value_peel a s ne
    rw [he,ih _ (Finset.erase_ssubset hi)]
    exact Finset.sum_erase_add _ _ hi

end FiniteOrderTools.FiniteGerms.Above
