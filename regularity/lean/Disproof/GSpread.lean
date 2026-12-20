import Disproof.GEvaluation
import Disproof.GCollar
import Disproof.GManyTransgression
import Disproof.GMany
import FiniteDirect.BoxCycle
import Disproof.GRelative

/-! # Suspension preserves independence

The two primitives on individual cuts differ by a cycle in the free object.
Relative fragmentation makes any filler live on a finite union of cuts.
Interval evaluation then detects the original marked homology class.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box Set

variable [FiniteDirect.Regularity] {n m : ℕ} (D : Slab n) {l u : ℝ}

private theorem gap_atom {a : ℝ} (ha : a ∈ Ioo l u) (N : ℕ) :
    (gap (D.plain l u) D.r a).AcyclicOn N := by
  apply Part.acyclic_iff.mpr
  rw [←gap_single]
  exact D.common_fills (D.one_cut (Box.free D) ha.1 ha.2 N)

private theorem all_low (hlu : l < u) (low : D.BothEnds m)
    (T : Finset ℝ) (hT : ↑T ⊆ Ioo l u) (hne : T.Nonempty) :
    Acyclic (Part.all (gap (D.plain l u) D.r) T).obj m :=
  D.common_fills (D.many (Box.free D) low hlu hT (.inl hne))

private theorem combo_gaps (hlu : l < u)
    {k : ℕ} (a b : Fin k → ℝ) (ha : ∀ j, a j ∈ Ioo l u) (hb : ∀ j, b j ∈ Ioo l u)
    (y v : Fin k → (obj (D.plain l u)).Ch (m+2))
    (hy : ∀ j, (gap (D.plain l u) D.r (a j)).Support (y j))
    (hv : ∀ j, (gap (D.plain l u) D.r (b j)).Support (v j))
    (c : Fin k → ℤ) (w : (obj (D.plain l u)).Ch (m+3))
    (e : (obj (D.plain l u)).d (m+2) w = ∑ j, c j • (y j - v j)) :
    ∃ (S : Finset ℝ) (q : (obj (D.plain l u)).Ch (m+3)),
      ↑S ⊆ Ioo l u ∧ (∀ j, a j ∈ S) ∧ (∀ j, b j ∈ S) ∧
      (Part.any (gap (D.plain l u) D.r) S).Support q ∧
      (obj (D.plain l u)).d (m+2) q = ∑ j, c j • (y j - v j) := by
  classical
  have bound : ∀ x ∈ ((obj (D.plain l u)).d (m+2) w).support,
      ∃ t ∈ Ioo l u, Blank x D.r t := by
    intro x hx
    by_contra hn
    have zeroY (j) : y j x = 0 := by
      by_contra h
      exact hn ⟨a j,ha j,hy j x (Finsupp.mem_support_iff.mpr h)⟩
    have zeroV (j) : v j x = 0 := by
      by_contra h
      exact hn ⟨b j,hb j,hv j x (Finsupp.mem_support_iff.mpr h)⟩
    apply Finsupp.mem_support_iff.mp hx
    rw [e]
    simp [Finsupp.finsetSum_apply,zeroY,zeroV]
  obtain ⟨q,eq,hq⟩ := relative_fragment (R := D.plain l u) (D.compact l u)
    (fun _ h => h.1) D.r hlu w bound
  choose t ht hs using fun x : q.support => hq x.val x.property
  let S := Finset.univ.image a ∪ Finset.univ.image b ∪ Finset.univ.image t
  refine ⟨S,q,?_,?_,?_,?_,eq.trans e⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
        exact ha j
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
        exact hb j
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact ht j
  · intro j
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · intro j
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · intro x hx
    exact ⟨t ⟨x,hx⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _)), hs ⟨x,hx⟩⟩

private theorem suspend (hlu : l < u)
    (z : (obj (D.region l u True True ∅)).Ch (m+1))
    (hz : (obj (D.region l u True True ∅)).d m z = 0) :
    ∃ a b : ℝ, ∃ y v : (obj (D.plain l u)).Ch (m+2),
      a ∈ Ioo l u ∧ b ∈ Ioo l u ∧
      (gap (D.plain l u) D.r a).Support y ∧
      (gap (D.plain l u) D.r b).Support v ∧
      (obj (D.plain l u)).d (m+1) y = (obj (D.plain l u)).d (m+1) v ∧
      value D l u m a b ((obj (D.plain l u)).d (m+1) y) =
        quotient (obj (D.region l u True True ∅)) m z := by
  let X := obj (D.plain l u)
  let c := (forgetEnds D l u).push (m+1) z
  have hcz : X.d m c = 0 := ((forgetEnds D l u).d_push z).trans (by rw [hz,map_zero])
  obtain ⟨a,b,hla,hab,hbu,ha,hb,ec⟩ := recover_clip D hlu z
  have ai : a ∈ Ioo l u := ⟨hla,hab.trans hbu⟩
  have bi : b ∈ Ioo l u := ⟨hla.trans hab,hbu⟩
  obtain ⟨y,hy,ey⟩ := gap_atom D ai (m+1) m le_rfl c ha hcz
  obtain ⟨v,hv,ev⟩ := gap_atom D bi (m+1) m le_rfl c hb hcz
  refine ⟨a,b,y,v,ai,bi,hy,hv,ey.trans ev.symm,?_⟩
  rw [ey,value_pos D hab]
  exact congrArg (quotient _ _) ec

/-- Each member of the family uses its own two cuts, but each linear
relation needs only a finite set of them. -/
theorem spread (hlu : l < u) (low : D.BothEnds m)
    (h : ManyCycles (obj (D.region l u True True ∅)) m) :
    ManyCycles (obj (D.plain l u)) (m+1) := by
  obtain ⟨z,hz,hind⟩ := h
  choose a b y v ha hb hy hv hd eq using fun i => suspend D hlu (z i) (hz i)
  refine ⟨fun i => y i - v i, ?_, ?_⟩
  · intro i
    rw [map_sub, hd, sub_self]
  intro k t ht w i hi u₀ hu₀
  obtain ⟨S,q,hs,ia,ib,hq,hfill⟩ := combo_gaps D hlu (a ∘ t) (b ∘ t)
    (fun j => ha (t j)) (fun j => hb (t j)) (y ∘ t) (v ∘ t)
    (fun j => hy (t j)) (fun j => hv (t j)) w u₀ hu₀
  have evan := many_transgression (gap (D.plain l u) D.r) S (reduced _)
    (fun T hT => all_low D hlu low T (fun _ h => hs (hT h)))
    (value D l u m)
    (fun _ ha _ hb _ hc => value_add D low (hs ha) (hs hb) (hs hc))
    (fun _ ha _ hb => value_kill D (hs ha) (hs hb))
    (a ∘ t) (b ∘ t) ia ib (y ∘ t) (v ∘ t) (fun j => hy (t j))
    (fun j => hv (t j)) (fun j => hd (t j)) w q hq hfill
  have he : quotient (obj (D.region l u True True ∅)) m
      (∑ j, w j • z (t j)) = 0 := by
    rw [map_sum]
    simpa only [Function.comp_apply,eq,map_zsmul] using evan
  obtain ⟨v',hv'⟩ := quotient_zero.mp he
  exact hind k t ht w i hi v' hv'

end HTNegative.Reverse
