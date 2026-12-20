import GridInclusion

/-! Retraction after normalization and constant right translation. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {G A : Type} [Group G] [Monoid A] {π : G →* A}


lemma select_map (F : Family π Y) (f : X → Y) (z : Raw X) :
    select (F.pull f) z = select F (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change select _ (word l) = select _ (reindex _ (word l))
    rw [select_word,reindex_word,select_word,label_map]

lemma select_move (e : Function.Injective π) (F : Family π X) (g : G) (z : Raw X) :
    select (F.move g) z = select F z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change select _ (word l) = select _ (word l)
    rw [select_word,select_word]
    exact take_move e (F.pull l.get) _

def read (π : G →* A) : Recipe π (Orbit (model G)) where
  run F := (select F).comp (raw _)
  nat F f z := by
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,select_map,raw_maps]

lemma read_draw (F : Family π X) (x : Normal X) :
    (read π).map (draw F x) = select F (raw X x) := (read π).on_draw _ _

lemma read_move (e : Function.Injective π) (g : G) (x : Chains π) :
    (read π).map (x * vertex π g) = (read π).map x := by
  induction x using Diagram.induction with
  | zero => rw [zero_mul]
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | init n F => rw [move_draw,read_draw,read_draw,select_move e]

def retrieve (e : Function.Injective π) : Orbit π →+ Orbit (model G) :=
  descend (read π).map (read_move e)

lemma retrieve_trace (e : Function.Injective π) (F : Family (model G) X) (z : Normal X) :
    retrieve e (Diagram.trace ((inclusion π).send F) z) = Diagram.trace F z := by
  change (read π).map (draw _ _) = _
  rw [read_draw,select_real e,restored]

theorem retract (e : Function.Injective π) (z : Orbit (model G)) :
    retrieve e ((inclusion π).pass z) = z := by
  obtain ⟨t,rfl⟩ := onto _ z
  induction t using Diagram.induction with
  | zero => simp only [map_zero]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init n F =>
    change retrieve e ((inclusion π).pass (Diagram.trace F _)) = _
    rw [Morph.pass_trace,retrieve_trace];rfl

def genuine (π : G →* A) := (inclusion π).pass.range

lemma genuine_face {z : Orbit π} (e : z ∈ genuine π) : face π z ∈ genuine π := by
  obtain ⟨x,rfl⟩ := e
  exact ⟨face _ x,(inclusion π).pass_face _⟩

end HaefligerThurston.Diagram.Grid
