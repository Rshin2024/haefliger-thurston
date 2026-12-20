import FirstOrder.RBoundary
import FirstOrder.RUnder
import FirstOrder.RInc

/-! Restrict the product boundary to the nonempty faces of the lists that
occur in a mixed positional row. An address in the target list gives a
uniform finite set containing every incoming cell. -/

noncomputable section
namespace HTFirst.R
open FiniteOrderTools
open scoped Classical

variable {G : Type} [AddCommGroup G] {y : Fam G} {a b : Key}

private theorem row_active (h : row y a b ≠ 0) :
    Live y a ∧ a.bd b ≠ 0 := by
  by_cases ha : Live y a
  · exact ⟨ha, by simpa [row, ha] using h⟩
  simp [row, ha] at h

private theorem row_square (y : Fam G) (a b : Key) :
    ∑ c ∈ (row y a).support, row y a c * row y c b = 0 := by
  by_cases ha : Live y a
  · rw [show row y a = a.bd by simp [row,ha]]
    refine Eq.trans (Finset.sum_congr rfl ?_) (Key.sq a b)
    intro c hc
    have ha' := Key.bd_under (Finsupp.mem_support_iff.mp hc)
    have live : Live y c := by
      obtain ⟨a',h',t⟩ := ha
      exact ⟨a',h',Key.under_trans t ha'⟩
    simp [row,live]
  simp [row,ha]

def anchor (a : Key) : Addr := a.l.headD (0,0)

private theorem anchor_mem (h : a.under b) : anchor b ∈ a.l := by
  refine h.2.1.subset ?_
  have hb := h.1
  unfold anchor
  cases e : b.l with
  | nil => exact False.elim (hb e)
  | cons _ _ => simp

theorem horizontal {S : Paths.Pos.Stage (ℕ →₀ G × G)}
    {d r D : ℕ} {M : ℕ → ℕ} (hy : S.Mixed d r D M y) :
    ∃ H : Horizontal Key, H.deg = Key.deg ∧ H.row = row y := by
  obtain ⟨N,hN⟩ := incidence hy
  choose adj card cover using hN
  let H : Horizontal Key := {
    deg := Key.deg
    row := row y
    incoming := fun b => adj (anchor b)
    covers := by
      intro a b h
      obtain ⟨ha,hb⟩ := row_active h
      exact cover _ a ha (anchor_mem (Key.bd_under hb))
    bound := by
      refine ⟨max N (d+1+2), fun b => (card _).trans (le_max_left ..), ?_⟩
      intro a b
      by_cases ha : Live y a
      · rw [show row y a = a.bd by simp [row, ha]]
        exact (Key.bd_bound a b).trans
          ((Nat.add_le_add_right (live_length hy ha) 2).trans (le_max_right ..))
      simp [row,ha]
    step := fun _ _ h => Key.bd_degree (row_active h).2
    sq := row_square y }
  exact ⟨H,rfl,rfl⟩

end HTFirst.R
