import PathsEnds

/-! Exact signs, normalized unit symbols and missing endpoints
on the carrier itself. -/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {ν : J} {x : Normal (Actual ι)} {Z : Run τ L ν t R m a x} {q : Z.Key}
open Finsupp (single)

def unitKey (ι : Type) [Fintype ι] := (Plots.unit_letter (Graph.act ι)).choose

lemma unit_symbol (ι : Type) [Fintype ι] :
    (Manual.letters ι).degree (unitKey ι)=0 ∧ (Manual.letters ι).atom (unitKey ι)=1 :=
  (Plots.unit_letter (Graph.act ι)).choose_spec

lemma visible_flags (Z : Run τ L ν t R m a x) (q : Z.Key) :
    Z.visible q.2.1 ↔ Z.flags q=[] := Z.source.visible _

lemma Eligible.point_shape (e : Z.Eligible q) (a : Z.height q=0) :
    ∃ x i, q=Events.point x i ∧ Z.flags q=[] := by
  obtain ⟨x,i,rfl,w⟩ := Events.zero_shape e.live a
  exact ⟨x,i,rfl,(Z.visible_flags _).mp w⟩

theorem Eligible.endpoints (e : Z.Eligible q) (a : Z.height q=1) :
    (∃ x y i, q=([x,y],i,[]) ∧ Z.flags q=[] ∧
      Z.events q = single (Events.point y i,unitKey ι) 1 -
        single (Events.point x i,unitKey ι) 1) ∨
    (∃ x i j k, q=([x],i,[(k,j)]) ∧ Z.visible j ∧ (Manual.letters ι).degree k=0 ∧
      Z.events q = single (Events.point x j,k) 1 -
        if Z.flags q=[] then single (Events.point x i,unitKey ι) 1 else 0) := by
  rcases Events.one_shape e.live a with ⟨x,y,i,rfl,w⟩|⟨x,i,j,k,rfl,w,g⟩
  · exact .inl ⟨x,y,i,rfl,(Z.visible_flags _).mp w,Events.position_labels e.live (unit_symbol ι).2⟩
  right
  refine ⟨x,i,j,k,rfl,w,g,?_⟩
  have v := Events.arrow_labels e.live g (Plots.point_aug k g) (unit_symbol ι).2
  exact v.trans (congrArg (fun z => single (Events.point x j,k) (1:ℤ)-z)
    (if_congr (Z.visible_flags ([x],i,[(k,j)])) rfl rfl))

lemma Eligible.signed_pair (e : Z.Eligible q) (a : Z.height q=1) :
    ∃ p n : Z.Key × Manual.Symbol ι,
      Z.events q = single p 1 - if Z.flags q=[] then single n 1 else 0 := by
  rcases e.endpoints a with ⟨x,y,i,_,b,c⟩|⟨x,i,j,k,_,_,_,c⟩
  · refine ⟨(Events.point y i,unitKey ι),(Events.point x i,unitKey ι),?_⟩
    rw [ite_eq_left b];exact c
  exact ⟨_,_,c⟩

end HaefligerThurston.Paths.Run
