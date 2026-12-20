import FiniteDirect.Order
import FiniteDirect.BoxRestrict
import FiniteDirect.StripProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# A marked hyperplane separates the restrictions

Left and right germs are both horizontal along the cut. The piecewise
formula gives a single transport germ there because each input is the
identity on a whole neighborhood in the ambient variables.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip


structure Divides (R L H : Region n) (r : Fin n) (t : ℝ) : Prop where
  left : Sub L R
  right : Sub H R
  scope : ∀ x ∈ R.K, x ∈ L.K ∨ x ∈ H.K
  fixed : ∀ x ∈ R.B, x ∈ L.B ∨ x ∈ H.B
  below : ∀ x ∈ L.K, x r ≤ t
  above : ∀ x ∈ H.K, t ≤ x r
  rim : ∀ x ∈ R.K, x r = t → x ∈ L.B ∧ x ∈ H.B
  lsub : L.B ⊆ L.K
  hsub : H.B ⊆ H.K

namespace Divides
variable {L H : Region n} {r : Fin n} {t : ℝ}

def sides (h : Divides R L H r t) :
    Strip.Map (obj R) ((obj L).prod (obj H)) where
  app u := (h.left.proj u,h.right.proj u)
  natural v u := Prod.ext (h.left.proj_pull v u) (h.right.proj_pull v u)

lemma inj (h : Divides R L H r t) (k : ℕ) : Function.Injective (h.sides.app (k:=k)) := by
  intro u v e
  apply (eq_iff _ _).mpr
  have left := (h.left.proj_eq u v).mp (congrArg Prod.fst e)
  have right := (h.right.proj_eq u v).mp (congrArg Prod.snd e)
  intro a x hx
  exact (h.scope x hx).elim (left a x) (right a x)

def splice (r : Fin n) (t : ℝ) (T U : Data n k) : Data n k :=
  fun a b x => if x r ≤ t then T a b x else U a b x

lemma here_rim (h : Divides R L H r t) (v : Valid L T) (w : Valid H U)
    (a : Δ k) {x : E n} (hx : x ∈ R.K) (he : x r = t) :
    Here (splice r t T U) T a x ∧ Here (splice r t T U) U a x := by
  have ha := h.rim x hx he
  have hu : Here T U a x :=
    ((v.fixed a x ha.1).and (w.fixed a x ha.2)).mono fun _ e => e.1.trans e.2.symm
  constructor
  · filter_upwards [hu] with p hp
    unfold splice
    rw [hp,ite_self]
  · filter_upwards [hu] with p hp
    unfold splice
    rw [hp,ite_self]

lemma coord_cont (k : ℕ) (r : Fin n) :
    Continuous (fun p : Δ k × Δ k × E n => p.2.2 r) := by
  have hc : ContDiff ℝ FiniteDirect.order (fun x : E n => x r) := contDiff_piLp_apply 2
  exact hc.continuous.comp continuous_snd.snd

lemma eq_left (h : Divides R L H r t) (v : Valid L T) (w : Valid H U) :
    EqOn L (splice r t T U) T := by
  intro a x hx
  rcases (h.below x hx).eq_or_lt with he|hl
  · exact (h.here_rim v w a (h.left.domain hx) he).1
  · filter_upwards [(coord_cont k r).continuousAt.eventually (gt_mem_nhds hl)] with p hp
    exact ite_eq_left (le_of_lt hp)

lemma eq_right (h : Divides R L H r t) (v : Valid L T) (w : Valid H U) :
    EqOn H (splice r t T U) U := by
  intro a x hx
  rcases (h.above x hx).eq_or_lt with he|hl
  · exact (h.here_rim v w a (h.right.domain hx) he.symm).2
  · filter_upwards [(coord_cont k r).continuousAt.eventually (lt_mem_nhds hl)] with p hp
    exact ite_eq_right (not_le.mpr hp)

lemma from_piece {Q : Region n} {a : Δ k} {x : E n}
    (v : Valid Q T) (g : EqOn Q W T) (hx : x ∈ Q.K) : ChartAt W a x := by
  obtain ⟨φ,ψ,h⟩ := v.chart a x hx
  exact ⟨φ,ψ,h.congr (g.symm a x hx)⟩

lemma splice_valid (h : Divides R L H r t) (v : Valid L T) (w : Valid H U) :
    Valid R (splice r t T U) := by
  constructor
  · intro a x hx
    exact (h.scope x hx).elim (from_piece v (h.eq_left v w)) (from_piece w (h.eq_right v w))
  · intro a x hx
    rcases h.fixed x hx with hl|hr
    · exact ((h.eq_left v w a x (h.lsub hl)).and (v.fixed a x hl)).mono fun _ e =>
        e.1.trans e.2
    · exact ((h.eq_right v w a x (h.hsub hr)).and (w.fixed a x hr)).mono fun _ e =>
        e.1.trans e.2

lemma surj (h : Divides R L H r t) (k : ℕ) : Function.Surjective (h.sides.app (k:=k)) := by
  rintro ⟨u,v⟩
  let y := ofData R _ (h.splice_valid (valid u) (valid v))
  refine ⟨y,Prod.ext ?_ ?_⟩
  · exact (h.left.of_data _).trans ((ofData_eq.mpr
      (h.eq_left (valid u) (valid v))).trans (ofData_rep u))
  · exact (h.right.of_data _).trans ((ofData_eq.mpr
      (h.eq_right (valid u) (valid v))).trans (ofData_rep v))

lemma fill (h : Divides R L H r t) {N : ℕ}
    (hl : Acyclic (obj L) N) (hh : Acyclic (obj H) N) : Acyclic (obj R) N :=
  pull_vanishing h.sides (fun k => ⟨h.inj k,h.surj k⟩) (hl.prod hh (reduced L))

end Divides

end FiniteTransport.Box
