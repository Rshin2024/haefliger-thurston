import TailHomology

/-!
# Discrete comparison for a normal compact mark and actual sheet quotients

The endpoint theorems mention only the input groups, the normal
subgroups, the low homology of the compact mark, and, for injectivity
in the critical degree, the finite cutoff condition. No choice of a
section appears in their statements.
-/

namespace HaefligerThurston.Tail.Discrete

open Bar

noncomputable section

variable {E J : Type} [Group E] (A : Subgroup E) [A.Normal]

def compact := (push (QuotientGroup.mk' A)).ker

def selected (H : J → Subgroup E) [∀ j, (H j).Normal] :=
  compact A ⊓ ⨅ j, (push (QuotientGroup.mk' (H j))).ker

def Cutoff : Prop :=
  ∀ g : E, ∀ xs : List A, ∃ k : A, ∀ a ∈ xs,
    g * (a : E) * g⁻¹ = (k : E) * (a : E) * (k : E)⁻¹

def chart : Chart E A (E ⧸ A) where
  i := A.subtype
  p := QuotientGroup.mk' A
  inj := Subtype.val_injective
  exactness x := by
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact a.property
  s := (LeftSection.forQuotient A ⊥ disjoint_bot_left).s
  ps := (LeftSection.forQuotient A ⊥ disjoint_bot_left).ps
  s_one := (LeftSection.forQuotient A ⊥ disjoint_bot_left).s_one

lemma subtype_relative : reduced A ≤ (compact A).comap (push A.subtype) :=
  (chart A).incl_relative

def inclusion (n : ℕ) : Homology (reduced A) n →+ Homology (compact A) n :=
  onHomology A.subtype (subtype_relative A) n

lemma compact_closed : Closed (compact A) := kernel_closed _

lemma selected_closed (H : J → Subgroup E) [∀ j, (H j).Normal] : Closed (selected A H) := by
  intro z hz
  rw [selected,AddSubgroup.mem_inf,AddSubgroup.mem_iInf] at hz ⊢
  exact ⟨compact_closed _ _ hz.1,fun j => kernel_closed _ _ (hz.2 j)⟩

variable {p n : ℕ}

/-- Ordinary normalized integral chains and an arbitrary family of
normal sheet subgroups. Here `iSup` means the subgroup they generate. -/
theorem selected_vanishes (H : J → Subgroup E) [∀ j, (H j).Normal]
    (hd : Disjoint (⨆ j, H j) A) (hp : 0 < p)
    (ha : ∀ i, 0 < i → i < p → Subsingleton (Homology (reduced A) i))
    (j : J) (hn : n ≤ p) : Subsingleton (Homology (selected A H) n) := by
  let S := LeftSection.forQuotient A (⨆ j, H j) hd
  let : ∀ t, ((H t).map (QuotientGroup.mk' A)).Normal := fun t => S.image_normal (H t)
  let D (t : J) := S.lower (H t) (le_iSup H t)
  let F (t : J) : S.chart.Square (D t) := S.sheet (H t) (le_iSup H t)
  have hv : Vanishes (QuotientGroup.mk' A).ker p := by
    rw [QuotientGroup.ker_mk']
    exact (vanishes_iff A p).mpr ha
  exact Chart.selected_trivial F hp hv j hn

theorem compact_vanishes (hp : 0 < p)
    (ha : ∀ i, 0 < i → i < p → Subsingleton (Homology (reduced A) i))
    (hn : n < p) : Subsingleton (Homology (compact A) n) :=
  (chart A).compact_trivial hp ((vanishes_iff A p).mpr ha) hn

theorem compact_surjects (hp : 0 < p)
    (ha : ∀ i, 0 < i → i < p → Subsingleton (Homology (reduced A) i)) :
    Function.Surjective (inclusion A p) :=
  (chart A).comparison_surjective hp ((vanishes_iff A p).mpr ha)

theorem inclusion_bijective (hp : 0 < p)
    (ha : ∀ i, 0 < i → i < p → Subsingleton (Homology (reduced A) i))
    (hc : Cutoff A) (hn : n ≤ p) : Function.Bijective (inclusion A n) :=
  (chart A).comparison_bijective hp ((vanishes_iff A p).mpr ha) hc hn

def comparisonIso (hp : 0 < p)
    (ha : ∀ i, 0 < i → i < p → Subsingleton (Homology (reduced A) i))
    (hc : Cutoff A) (hn : n ≤ p) : Homology (reduced A) n ≃+ Homology (compact A) n :=
  AddEquiv.ofBijective (inclusion A n) (inclusion_bijective A hp ha hc hn)

end

end HaefligerThurston.Tail.Discrete
