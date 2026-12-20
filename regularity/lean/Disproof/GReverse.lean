import Disproof.GEvaluation
import Disproof.GCollar
import Disproof.GTransgression
import Disproof.GInduction
import Disproof.GRelative

/-! # Recovering marked fillings from unmarked ones

The two primitives on individual cuts differ by a cycle in the free object.
Relative fragmentation makes any filler live on a finite union of cuts.
Interval evaluation then detects the original marked homology class.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box Set

variable [FiniteDirect.Regularity] {n m : ℕ} (D : Slab n) {l u : ℝ}

private theorem single_gap {a : ℝ} (ha : a ∈ Ioo l u) (N : ℕ) :
    (gap (D.plain l u) D.r a).AcyclicOn N := by
  apply Part.acyclic_iff.mpr
  rw [←gap_single]
  exact D.common_fills (D.one_cut (Box.free D) ha.1 ha.2 N)

private theorem low_gaps (hlu : l < u) (low : D.BothEnds m)
    (T : Finset ℝ) (hT : ↑T ⊆ Ioo l u) (hne : T.Nonempty) :
    Acyclic (Part.all (gap (D.plain l u) D.r) T).obj m :=
  D.common_fills (D.many (Box.free D) low hlu hT (.inl hne))

private theorem gap_filler (hlu : l < u)
    (high : Acyclic (obj (D.plain l u)) (m+2))
    {a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (y v : (obj (D.plain l u)).Ch (m+2))
    (hy : (gap (D.plain l u) D.r a).Support y)
    (hv : (gap (D.plain l u) D.r b).Support v)
    (same : (obj (D.plain l u)).d (m+1) y = (obj (D.plain l u)).d (m+1) v) :
    ∃ (S : Finset ℝ) (w : (obj (D.plain l u)).Ch (m+3)),
      ↑S ⊆ Ioo l u ∧ a ∈ S ∧ b ∈ S ∧
      (Part.any (gap (D.plain l u) D.r) S).Support w ∧
      (obj (D.plain l u)).d (m+2) w = y - v := by
  classical
  obtain ⟨z,ez⟩ := high (m+1) le_rfl (y-v) (by rw [map_sub,same,sub_self])
  have hbound : ∀ x ∈ ((obj (D.plain l u)).d (m+2) z).support,
      ∃ t ∈ Ioo l u, Blank x D.r t := by
    rw [ez]
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with h|h
    · exact ⟨a, ha, hy x h⟩
    · exact ⟨b, hb, hv x h⟩
  obtain ⟨w,ew,hw⟩ := relative_fragment (R := D.plain l u) (D.compact l u)
    (fun _ h => h.1) D.r hlu z hbound
  choose t ht hs using fun x : w.support => hw x.val x.property
  let S := insert a (insert b (Finset.univ.image t))
  refine ⟨S,w,?_,Finset.mem_insert_self ..,Finset.mem_insert_of_mem
    (Finset.mem_insert_self ..),?_,ew.trans ez⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ht i
  · intro x hx
    exact ⟨t ⟨x,hx⟩, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hs ⟨x,hx⟩⟩

theorem reverse_step (hlu : l < u) (low : D.BothEnds m)
    (high : Acyclic (obj (D.plain l u)) (m+2)) :
    Acyclic (obj (D.region l u True True ∅)) (m+1) := by
  intro j hj
  rcases lt_or_eq_of_le hj with h|h
  · exact low l u hlu j (by omega)
  have e : j=m := Nat.succ.inj h
  subst j
  intro z hz
  let X := obj (D.plain l u)
  let P := gap (D.plain l u) D.r
  let c := (forgetEnds D l u).push (m+1) z
  have hcz : X.d m c = 0 := ((forgetEnds D l u).d_push z).trans (by rw [hz,map_zero])
  obtain ⟨a,b,hla,hab,hbu,ha,hb,ec⟩ := recover_clip D hlu z
  have ai : a ∈ Ioo l u := ⟨hla,hab.trans hbu⟩
  have bi : b ∈ Ioo l u := ⟨hla.trans hab,hbu⟩
  obtain ⟨y,hy,ey⟩ := single_gap D ai (m+1) m le_rfl c ha hcz
  obtain ⟨v,hv,ev⟩ := single_gap D bi (m+1) m le_rfl c hb hcz
  have same := ey.trans ev.symm
  obtain ⟨S,w,hs,ia,ib,hw,ew⟩ := gap_filler D hlu high ai bi y v hy hv same
  have evan := transgression P S (reduced _)
    (fun T hT => low_gaps D hlu low T (fun _ h => hs (hT h)))
    (value D l u m)
    (fun _ hi _ hj _ hk => value_add D low (hs hi) (hs hj) (hs hk))
    (fun _ hi _ hj => value_kill D (hs hi) (hs hj))
    ia ib y v hy hv same w hw ew
  rw [ey, value_pos D hab] at evan
  unfold c at evan
  rw [ec] at evan
  exact quotient_zero.mp evan

/-- In the plane the two reverse cuts carry the degree-four filling
hypothesis back to degree two in the original joint transport model. -/
theorem transport_of_free
    (h1 : CategoryTheory.Limits.IsZero
      ((FiniteTransport.simplicial 2).homology (ModuleCat.of ℤ ℤ) 1))
    (h : Acyclic (obj (unitRegion 2)) 4) :
    CategoryTheory.Limits.IsZero
      ((FiniteTransport.simplicial 2).homology (ModuleCat.of ℤ ℤ) 2) :=
  by_reverse_step (fun D => reverse_step D) h1 h

end HTNegative.Reverse
