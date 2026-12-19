import FiniteSlotPile

/-!
# Passage from one inner--outer product to the whole finite kernel
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Assembly
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m i p : ℕ} {K : Set E} {P : Sector (slotAction E)}
  {U V : Rooms I E} {z : Col W (slots E M)}

def Exterior.smaller {L R : Set E} (D : Exterior L) (e : R ⊆ L) : Exterior R where
  toSector := D.toSector
  transfer h := D.transfer (h.mono (compl_subset_compl.mpr e))

namespace System

variable [Finite I]
variable {D : System A E J} {H : J → AddSubgroup (FreeAbelianGroup W)}
  {T : Nest U K} {R : Domain (columns W (slots E M))}

theorem computes_pile (h : D.Allows U.total)
    (one : ∀ i, ∀ F : Exterior (T.center i).total,
      Computes R (D.position H F.toSector (T.center i).total) p)
    (m : ℕ) (F : Exterior (T.center m).total) :
    Computes R (D.pile H T F.toSector m) p := by
  induction m with
  | zero => exact one _ _
  | succ m ih =>
    have e : closure (T.center m).total ⊆ (T.center (m+1)).total :=
      T.inc (by omega : 4*m+2 < 4*(m+1)+2)
    let A := F.smaller (subset_closure.trans e)
    have hx := ih A
    have hy := one (m+1) F
    have hc := ih (A.add (T.center (m+1)).total (T.compact _) e)
    rw [pile]
    exact hx.merge hy hc (D.distributive H T h F.toSector m)
      (fun z hz => by rw [columns_zero _ _ z hz,map_zero])

theorem pile_result (h : D.Allows U.total)
    (one : ∀ i, ∀ F : Exterior (T.center i).total,
      Computes R (D.position H F.toSector (T.center i).total) p)
    (m : ℕ) : Computes R (D.pile H T (periodic D.seam) m) p := by
  have hm := h.mono (subset_closure.trans (T.contained (4*m+2)))
  exact computes_pile h one m (Exterior.seams _ D.seam hm.1)

lemma pile_inside (D : System A E J) (H : J → AddSubgroup (FreeAbelianGroup W))
    (T : Nest U K) (m n : ℕ) :
    (D.pile H T (periodic D.seam) m).fit n ≤ (D.full H U.total).fit n := by
  apply D.pile_le H T
  intro i _ z hz
  exact D.gap_full H (T.compact (4*i+2)) (T.contained _) hz

variable [FiniteDimensional ℝ E] [Finite W]

theorem from_products (h : D.Allows U.total)
    (one : ∀ V : Rooms I E, V.enclosed U → IsCompact (closure V.total) →
      ∀ F : Exterior V.total, ∀ j ≤ p,
        Subsingleton ((D.position H F.toSector V.total).C.H j)) (hn : n ≤ p) :
    Subsingleton ((D.full H U.total).C.H n) := by
  apply ((D.full H U.total).C.vanishes n).mpr
  intro z hz
  cases n with
  | zero =>
    rw [columns_zero _ _ z ((D.full H U.total).small _ hz.1)]
    exact AddSubgroup.zero_mem _
  | succ n =>
    obtain ⟨L,T,v,y,hv,hy,he⟩ := reduce_cycle h hz (show n+1 < n+3 by omega)
    let X := D.pile H T (periodic D.seam) (n+2)
    have zero : Subsingleton (X.C.H (n+1)) := by
      apply Computes.vanishes_iff.mp _ _ hn
      exact pile_result h (T:=T) (fun i F => Computes.vanishes_iff.mpr
        (one _ (T.inside (4*i+2)) (T.compact _) F)) _
    have hs : ∑ i, y i ∈ X.fit (n+1) := AddSubgroup.sum_mem _ (fun i _ =>
      D.into_pile H T _ (Nat.le_of_lt_succ i.isLt) _ (hy i))
    have hd : (columns W (slots E M)).d (∑ i, y i) = 0 := by
      have a := (D.full H U.total).C.sq (n+1) v hv
      change (columns W (slots E M)).d ((slots E M).d.comp v) = 0 at a
      rw [he,map_sub,show (columns W (slots E M)).d z = 0 from hz.2,zero_sub,neg_eq_zero] at a
      exact a
    obtain ⟨w,hw,ew⟩ := X.C.fill _ zero hs hd
    refine ⟨v+w,AddSubgroup.add_mem _ hv (D.pile_inside H T (n+2) _ hw),?_⟩
    change X.C.d (v+w) = z
    change X.C.d v = _ at he
    rw [map_add,he,ew,sub_add_cancel]

end System
end HaefligerThurston.FiniteSlot
