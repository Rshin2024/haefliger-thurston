import FiniteDirect.Order
import FiniteDirect.Strip
import FiniteDirect.Fold

/-! Apply finite Mayer–Vietoris to the actual fragmented box germs. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.Strip
open FiniteTransport.Box Set

variable {n N : ℕ} {R : Region n} {a b : ℝ}

def gap (R : Region n) (r : Fin n) (t : ℝ) : Part (obj R) where
  mem x := Blank x r t
  stable v _ h := blank_pull h v

lemma gap_single (R : Region n) (r : Fin n) (t : ℝ) :
    Part.all (gap R r) {t} = gap R r t := by
  apply Part.ext
  intro k x
  simp [Part.all]

/-- The geometric input left after fragmentation is a filling range
for each nonempty collection of prescribed horizontal levels. -/
theorem gap_step (hK : IsCompact R.K) (hB : R.B ⊆ R.K) (r : Fin n) (ab : a < b)
    (h : ∀ T : Finset ℝ, ↑T ⊆ Ioo a b → T.Nonempty →
      Acyclic (Part.all (gap R r) T).obj (if T.card = 1 then N else N-1)) :
    Acyclic (obj R) N := by
  apply Acyclic.fragment_in (gap R r) (Ioo a b) (reduced R)
  · intro t ht
    have e := h {t} (by simpa using ht) (Finset.singleton_nonempty _)
    simpa only [gap_single,Finset.card_singleton,ite_true] using e
  · intro T hT e
    have u := h T hT (Finset.card_pos.mp (by omega))
    rwa [ite_eq_right (by omega : T.card ≠ 1)] at u
  exact fun _ _ z hz => fragment hK hB r ab z hz

end FiniteOrderTools.Strip
