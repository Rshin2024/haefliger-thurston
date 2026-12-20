import TailNaturalFill

/-!
# Integral spectator coefficients

In free bases a spectator restriction is a family of integer rows.
Every chain uses only finitely many input columns. The same additive
operator works for all input columns, all output rows and all sheets.
-/

namespace HaefligerThurston.Tail.Discrete

open Bar

noncomputable section

variable {E I J B M : Type} [Group E] [AddCommGroup B] [AddCommGroup M]
  (A : Subgroup E) [A.Normal] (H : J → Subgroup E) [∀ j, (H j).Normal]
  {p n : ℕ}

/-- Simultaneous solutions with the same section and the same fiber
operator. There is no nonemptiness requirement on the family here. -/
theorem natural_filling (hd : Disjoint (⨆ j, H j) A) (hp : 0 < p)
    (ha : ∀ i, 0 < i → i < p → Subsingleton (Homology (reduced A) i))
    (hn : n < p) :
    ∃ f : Bar E →+ Bar E, ∃ g : ∀ j, Bar (E ⧸ H j) →+ Bar (E ⧸ H j),
      (∀ z ∈ grade E n, z ∈ compact A → diff E z = 0 →
        f z ∈ grade E (n+1) ∧ f z ∈ compact A ∧ diff E (f z) = z) ∧
      (∀ j z, push (QuotientGroup.mk' (H j)) (f z) = g j (push (QuotientGroup.mk' (H j)) z)) := by
  let S := LeftSection.forQuotient A (⨆ j, H j) hd
  let _ : ∀ t, ((H t).map (QuotientGroup.mk' A)).Normal := fun t => S.image_normal (H t)
  let D (t : J) := S.lower (H t) (le_iSup H t)
  let F (t : J) : S.chart.Square (D t) := S.sheet (H t) (le_iSup H t)
  have hv : Vanishes (QuotientGroup.mk' A).ker p := by
    rw [QuotientGroup.ker_mk']
    exact (vanishes_iff A p).mpr ha
  obtain ⟨T,P⟩ := partial_exists hp hv
  exact ⟨S.chart.solve T n,fun t => (D t).solve T n,
    fun _ hz hs dz => S.chart.solve_spec P hn hz hs dz,
    fun j z => (F j).push_solve T n z⟩

def row (c : I → ℤ) (v : I → B) : List I → B
  | [] => 0
  | i::is => c i • v i + row c v is

lemma map_row (f : B →+ M) (c : I → ℤ) (v : I → B) (is : List I) :
    f (row c v is) = row c (fun i => f (v i)) is := by
  induction is with
  | nil => exact map_zero _
  | cons i is ih => rw [row,map_add,map_zsmul,ih,row]

/-- A family of cycles of finite support admits a family of primitives
with no new support. Every integral linear relation after each quotient
map is preserved, even if a different set of rows is used for every j. -/
theorem spectator_filling (hd : Disjoint (⨆ j, H j) A) (hp : 0 < p)
    (ha : ∀ i, 0 < i → i < p → Subsingleton (Homology (reduced A) i))
    (hn : n < p) (v : I → Bar E)
    (hv : ∀ i, v i ∈ grade E n ∧ v i ∈ compact A ∧ diff E (v i) = 0) :
    ∃ w : I → Bar E,
      (∀ i, w i ∈ grade E (n+1) ∧ w i ∈ compact A ∧ diff E (w i) = v i) ∧
      (∀ i, v i = 0 → w i = 0) ∧
      ∀ j (c : I → ℤ) (is : List I),
        row c (fun i => push (QuotientGroup.mk' (H j)) (v i)) is = 0 →
        row c (fun i => push (QuotientGroup.mk' (H j)) (w i)) is = 0 := by
  obtain ⟨f,g,spec,nat⟩ := natural_filling A H hd hp ha hn
  refine ⟨fun i => f (v i),fun i => spec _ (hv i).1 (hv i).2.1 (hv i).2.2,
    fun i e => (congrArg f e).trans (map_zero f),?_⟩
  intro j c is h
  have e := congrArg (g j) h
  rw [map_row,map_zero] at e
  simp only [nat]
  exact e

end

end HaefligerThurston.Tail.Discrete
