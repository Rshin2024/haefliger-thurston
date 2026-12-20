import FiniteDirect.StripStep

/-!
# Products preserve the integral filling range

Evaluate the defect on a universal labelled simplex. The label factor
contracts, so the defect fills. Evaluation along a simplex of Y
preserves the equations and supplies the next homotopy operator.
-/
noncomputable section
namespace FiniteOrderTools.Strip
variable {X Y : Obj} {a : X.simplex 0} {n N : ℕ}

namespace Product
open Map

abbrev universal (x : X.simplex n) :=
  (X.prod (Obj.tuples (V n))).gen (x,id)

lemma Step.advance (S : Step a n) (h : Acyclic X N) (hn : n+1 ≤ N) :
    ∃ L : Operator X (n+1), Natural L ∧
      ∀ Y z, (X.prod Y).d (n+1) (L Y z) = defect a S.K Y z := by
  have e (x : X.simplex (n+1)) := (h.tuples (0 : V (n+1))) n hn _
    (S.closed _ (universal x))
  choose T hT using e
  refine ⟨extend (X:=X) (n:=n+1) T,extend_natural _,?_⟩
  intro Y z
  apply Obj.on_support (((X.prod Y).d (n+1)).comp (extend (X:=X) (n:=n+1) T Y))
    (defect a S.K Y) z
  intro p _
  rw [LinearMap.comp_apply,extend_gen,d_push,hT,←S.natural_defect]
  exact congrArg (defect a S.K Y) (specialize p.1 p.2)

theorem steps (h : Acyclic X N) (e : ∀ x, x = a) (hn : n ≤ N) : Nonempty (Step a n) := by
  induction n with
  | zero => exact ⟨Step.start a e⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨L,hl,eq⟩ := S.advance h hn
    exact ⟨S.next L hl eq⟩

theorem move (h : Acyclic X N) (e : ∀ x, x = a) (hn : n+1 ≤ N)
    (z : (X.prod Y).Ch (n+1)) (hz : (X.prod Y).d n z = 0) :
    ∃ w : (X.prod Y).Ch (n+2), (X.prod Y).d (n+1) w = z - (pin a Y).push (n+1) z := by
  obtain ⟨S⟩ := steps h e (Nat.le_of_succ_le hn)
  obtain ⟨L,_,eq⟩ := S.advance h hn
  exact ⟨L Y z,by rw [eq,defect_apply,hz,map_zero,sub_zero]⟩

end Product

/-- The left factor has only one vertex. The right factor may have many. -/
theorem Acyclic.prod (h : Acyclic X N) (g : Acyclic Y N) (r : X.Reduced) :
    Acyclic (X.prod Y) N := by
  obtain ⟨a,e⟩ := r
  intro n hn z hz
  obtain ⟨w,hw⟩ := Product.move h e hn z hz
  obtain ⟨v,hv⟩ := g n hn ((Map.second X Y).push _ z) (by rw [Map.d_push,hz,map_zero])
  refine ⟨w+(Map.right a Y).push _ v,?_⟩
  rw [map_add,hw,Map.d_push,hv,Map.pin,Map.push_comp,sub_add_cancel]

lemma Obj.Reduced.prod (h : X.Reduced) (g : Y.Reduced) : (X.prod Y).Reduced := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,d⟩ := g
  exact ⟨(a,b),fun x => Prod.ext (e x.1) (d x.2)⟩

end FiniteOrderTools.Strip
