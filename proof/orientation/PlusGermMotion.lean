import PlusGermBlend
import PlusGermCut
import ReadCutProduct

/-!
# The interleaving formula descends continuously over each live cut
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval Classical
open ReadCut Filter
open Hur (S insert)
variable {n k : ℕ} {L : System n} {r : ℝ} {t : S k} {i : IX k}

lemma System.adjust_local (L : System n) (a : L.D.obj k) (i : IX k) (M : G n) :
    ∀ᶠ b in 𝓝 a, L.adjust b i M = L.adjust a i M := by
  have h (j : IX k) : ∀ᶠ b in 𝓝 a, L.adjust b i M j = L.adjust a i M j := by
    have c : Continuous (fun b => (L.linear.app k b).val i j * M) :=
      ((continuous_apply j).comp ((continuous_apply i).comp
        (L.linear.app k).continuous.subtype_val)).mul continuous_const
    exact (c.tendsto a).eventually (change_local _)
  filter_upwards [eventually_all.mpr h] with q hq
  exact funext hq

namespace Indexed
variable (R : Indexed L)

def stage (r : ℝ) (M : G n) (t : S k) (a : L.D.obj k) (s : I) : L.D.Space :=
  if ∃ i, At t r i then R.blend t a (L.adjust a (pick t r) M) s else L.D.cell t a

lemma stage_at (M : G n) (a : L.D.obj k) (s : I) (h : At t r i) :
    R.stage r M t a s = R.blend t a (L.adjust a i M) s := by
  rw [stage,ite_eq_left (show ∃ j, At t r j from ⟨i,h⟩),pick_eq h]

lemma stage_face (p : IX (k+1)) (M : G n) (a : L.D.obj (k+1)) (s : I) :
    R.stage r M (insert p t) a s = R.stage r M t (L.D.face k p a) s := by
  by_cases h : ∃ j, At t r j
  · obtain ⟨j,hj⟩ := h
    rw [R.stage_at _ _ _ ((at_insert p).mpr hj),R.stage_at _ _ _ hj,R.blend_face]
    have eq : L.adjust a (p.succAbove j) M ∘ p.succAbove =
        L.adjust (L.D.face k p a) j M := by
      funext l
      simp only [Function.comp_apply,System.adjust,L.linear_face]
    rw [eq]
  simp only [stage,exists_insert,ite_eq_right h,Diagram.cell_glue]

def move (r : ℝ) (M : G n) (z : L.D.Space) (s : I) : L.D.Space :=
  Quot.lift (fun p : L.D.Pieces => R.stage r M p.2.1 p.2.2 s)
    (by rintro _ _ h; cases h; exact R.stage_face _ _ _ _) z

lemma move_at (M : G n) (a : L.D.obj k) (s : I) (h : At t r i) :
    R.move r M (L.D.cell t a) s = R.blend t a (L.adjust a i M) s :=
  R.stage_at _ _ _ h

lemma move_cont (M : G n) {z : L.D.Space} (s : I) (h : Live L.D r z) :
    ContinuousAt (fun p : L.D.Space × I => R.move r M p.1 p.2) (z,s) := by
  apply continuousAt_prod_cells (D:=L.D) ((isOpen_live _ r).preimage continuous_fst) _ h
  rintro j p ⟨l,hl⟩
  apply (R.blend_cont (L.adjust p.1.2 l M)).continuousAt.congr_of_eventuallyEq
  have op : ∀ᶠ q in 𝓝 p, At q.1.1 r l :=
    ((at_open r l).preimage continuous_fst.fst).mem_nhds hl
  filter_upwards [op,(continuous_fst.snd.tendsto p).eventually
    (L.adjust_local p.1.2 l M)] with q hq he
  exact (R.move_at _ _ _ hq).trans (congrArg (fun U => R.blend q.1.1 q.1.2 U q.2) he)

lemma move_sign {M N : G n} (e : Positive M ↔ Positive N) {z : L.D.Space} (s : I)
    (h : Live L.D r z) : R.move r M z s = R.move r N z s := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨j,u,a⟩ := p
    obtain ⟨l,hl⟩ := h
    have eq : L.adjust a l M = L.adjust a l N := by
      funext v
      apply change_eq
      rw [positive_iff_mul,positive_iff_mul,e]
    exact (R.move_at M a s hl).trans ((congrArg (fun U => R.blend u a U s) eq).trans
      (R.move_at N a s hl).symm)

lemma move_change {M : ℝ → G n} {z : L.D.Space} (hM : L.Coherent z M) {u : ℝ} (s : I)
    (hr : Live L.D r z) (hu : Live L.D u z) :
    R.move r (M r) z s = R.move u (M u) z s := by
  rw [← hM r u hr hu]
  clear hM
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨j,v,a⟩ := p
    obtain ⟨l,hl⟩ := hr
    obtain ⟨m,hm⟩ := hu
    have eq : L.adjust a m ((L.linear.app _ a).val l m * M r) = L.adjust a l (M r) := by
      funext q
      rw [System.adjust,System.adjust,← mul_assoc,← (L.linear.app _ a).property.product]
    change R.move r _ (L.D.cell v a) s =
      R.move u (edge _ r u ((bar (G n)).cell v (L.linear.app j a)) * M r) (L.D.cell v a) s
    rw [R.move_at _ a s hl,R.move_at _ a s hm,edge_cell (L.linear.app j a) hl hm,eq]

end Indexed
end HaefligerThurston.Geometric.Plus
