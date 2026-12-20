import FourierRootBar
/-!
# Reconciling the staircase and signed singular normalizations on the same compact simplex
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open Placement.Linear (ordinary linearMap)
open Placement.Linear.Model
open _root_.HaefligerThurston.Vertical (project erases projection)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma project_base (M : Placement.Linear.Model) (hn : 0<n) :
    _root_.HaefligerThurston.Vertical.project M (gen (M.base n))=0 := by
  let f := fun _ : Fin (n+1) => (0 : Fin (n+1))
  have h : Degenerate (List.ofFn f) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .repeated _ _
  have v := erases (degenerate_word h) (M.base n)
  rwa [Placement.Linear.Model.simplex_vector,M.base_pull] at v

lemma project_clean (M : Placement.Linear.Model) (hn : 0<n) {x : M.A} (h : x∈M.block n) :
    _root_.HaefligerThurston.Vertical.project M (M.clean x)=
      _root_.HaefligerThurston.Vertical.project M x := by
  apply eq_of_span (f:=(_root_.HaefligerThurston.Vertical.project M).comp M.clean) _ h
  rintro _ ⟨y,rfl⟩
  rw [AddMonoidHom.comp_apply,clean_gen,red,map_sub,project_base M hn,sub_zero]

lemma insert_normal (x : Plot E n) :
    (ordinary E).insert n (normalizePlots n (atom x))=
      Placement.Linear.Model.simplex (M:=ordinary E) x (sectionRaw _ (n+1) (ordered n)) := by
  have t : standard n = reindex corner (ordered n) := by
    rw [ordered,reindex_word,List.map_ofFn,Function.comp_id]
    rfl
  rw [normalizePlots_atom,t,←section_natural]
  apply eq_of_span
    (f:=((ordinary E).insert n).toAddMonoidHom.comp ((Stairs.draw x n).comp (reindex corner)))
    (g:=Placement.Linear.Model.simplex (M:=ordinary E) x) _ (section_grade _ _ List.length_ofFn)
  rintro _ ⟨l,h,rfl⟩
  obtain ⟨v,rfl⟩ := vector_of_length l h
  change (ordinary E).insert n (Stairs.draw x n (reindex _ (word (List.ofFn v))))=_
  rw [reindex_word,List.map_ofFn,Stairs.draw_vector,Placement.Linear.Model.simplex_vector]
  exact insert_basis _

def reduced (x : Chain E n) := (ordinary E).clean ((ordinary E).insert n x)

lemma project_normal (x : Plot E n) (hn : 0<n) :
    _root_.HaefligerThurston.Vertical.project (ordinary E) (reduced (normalizePlots n (atom x)))=
      _root_.HaefligerThurston.Vertical.project (ordinary E) (gen (M:=ordinary E) x) := by
  rw [reduced,project_clean _ hn (insert_block _),insert_normal]
  have b := erases (section_difference (n+1) (List.ofFn (id : Fin (n+1)→_)) List.length_ofFn.le)
    (M:=ordinary E) x
  rw [map_sub,map_sub,sub_eq_zero] at b
  exact b.trans (congrArg _ (simplex_id (M:=ordinary E) x))

lemma projected (L : Space ι≃L[ℝ]Space ι) (x : (ordinary (Space ι)).A) :
    readAt L x = (Receipt.embed _).linear ((linearMap L).linear
      (_root_.HaefligerThurston.Vertical.project _ x)) := by
  rw [_root_.HaefligerThurston.Vertical.project,
    _root_.HaefligerThurston.Vertical.norm.natural_map,
    _root_.HaefligerThurston.Vertical.norm.natural_map]
  rfl

lemma readAt_normal (L : Space ι≃L[ℝ]Space ι) (x : Plot (Space ι) n) (hn : 0<n) :
    readAt L (reduced (normalizePlots n (atom x)))=readAt L (gen (M:=ordinary (Space ι)) x) := by
  rw [projected,project_normal x hn,projected]


end HaefligerThurston.Fourier.Root
