import Range.SRegroup
import Range.PDescent

/-! Integrating the signed facet identity over a finite system of cells. -/

noncomputable section
namespace HTRange.S

variable {p B : ℕ} (S : System p B)

def incoming (top : ∀ s : Cell p B (p+1), (S.D s.val).A) (t : Cell p B p) :
    (S.D t.val).A :=
  collect S.hB (fun t : Cell p B p => (S.D t.val).A)
    (fun s i => (-1 : ℤ)^i.val •
      (S.push (s.facetArrow S.hB i)).linear (faceLin _ p i (top s))) t

theorem incoming_grade (top : ∀ s : Cell p B (p+1), (S.D s.val).A)
    (htop : ∀ s, top s ∈ (S.D s.val).grade (p+1)) (t : Cell p B p) :
    incoming S top t ∈ (S.D t.val).grade p := by
  unfold incoming
  apply collect_mem S.hB _ _ (fun v : Cell p B p => (S.D v.val).grade p)
  intro s i
  exact AddSubgroup.zsmul_mem _ ((S.push (s.facetArrow S.hB i)).grade
    (faceLin_grade i (htop s))) _

theorem sum_incoming (top : ∀ s : Cell p B (p+1), (S.D s.val).A)
    (op : ∀ s, (S.D s).A →+ S.Y.A) :
    (∑ t : Cell p B p, op t.val (incoming S top t)) =
      ∑ s : Cell p B (p+1), ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        op (s.facet S.hB i).val ((S.push (s.facetArrow S.hB i)).linear
          (faceLin _ p i (top s))) := by
  unfold incoming
  rw [sum_collect S.hB _ _ (fun t : Cell p B p => op t.val)]
  simp only [map_zsmul]

/-- Only the distinguished cell remains after the mixed contributions vanish. -/
theorem integrate (op : ∀ s, (S.D s).A →+ S.Y.A)
    (hog : ∀ s : Cell p B (p+1), ∀ x ∈ (S.D s.val).grade (p+1),
      op s.val x ∈ S.Y.grade (p+1))
    (hod : ∀ s : Cell p B (p+1), ∀ x ∈ (S.D s.val).grade (p+1),
      S.Y.d (op s.val x) = ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        op (s.facet S.hB i).val ((S.push (s.facetArrow S.hB i)).linear
          (faceLin _ p i x)))
    (hov : ∀ t : Cell p B p, ∀ x ∈ (S.D t.val).grade p,
      x ∈ S.mixed t.val → op t.val x = 0)
    (top : ∀ s : Cell p B (p+1), (S.D s.val).A)
    (htop : ∀ s, top s ∈ (S.D s.val).grade (p+1))
    (t0 : Cell p B p) (y : (S.D t0.val).A) (hy : y ∈ (S.D t0.val).grade p)
    (h : ∀ t : Cell p B p, incoming S top t -
      sendTo (fun t : Cell p B p => (S.D t.val).A) t0 y t ∈ S.mixed t.val) :
    op t0.val y ∈ S.Y.complex.bounds p := by
  let D := fun t : Cell p B p => (S.D t.val).A
  have eval (t : Cell p B p) :
      op t.val (incoming S top t) = op t.val (sendTo D t0 y t) := by
    have hgrade : sendTo D t0 y t ∈ (S.D t.val).grade p := by
      by_cases ht : t0 = t
      · subst t
        rw [sendTo_self]
        exact hy
      · rw [sendTo_ne D t0 y t ht]
        exact AddSubgroup.zero_mem _
    have hd := hov t _ (AddSubgroup.sub_mem _ (incoming_grade S top htop t) hgrade) (h t)
    rwa [map_sub, sub_eq_zero] at hd
  refine ⟨∑ s : Cell p B (p+1), op s.val (top s),
    AddSubgroup.sum_mem _ (fun s _ => hog s _ (htop s)), ?_⟩
  change S.Y.d (∑ s : Cell p B (p+1), op s.val (top s)) = op t0.val y
  rw [map_sum]
  simp_rw [fun s => hod s _ (htop s)]
  rw [← sum_incoming S top op]
  simp_rw [eval]
  exact sum_sendTo D (fun t => op t.val) t0 y

end HTRange.S
