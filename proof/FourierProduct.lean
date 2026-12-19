import FourierPairs
/-!
# Pairwise multiplication at the next clock depth
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G)
    {x y z w : F ι H n} {a b c d : F ι H n × G}

lemma pair_mul (hu : s.Live k) (p : s.Pair k x y) (q : s.Pair k z w) :
    s.Pair (k+1) (x*z) (y*w) := by
  have e := Stage.PairBound.mul le_rfl p q (s.range k) (s.ready hu)
  apply widen_pair (s.rad_mono (Nat.le_succ _)) s.pos.le _ e
  rw [s.bound_next]
  exact (prices ι n (s.range k)).product

lemma formal_mul (p : s.Formal k x y) (q : s.Formal k z w) :
    s.Formal (k+1) (x*z) (y*w) := by
  refine ⟨supported_mul p.left q.left,supported_mul p.right q.right,fun e => ?_⟩
  have he := s.live_mono (Nat.le_succ k) e
  exact s.pair_mul he (p.pair he) (q.pair he)

lemma link_mul {g h : Lifts ι} (hu : s.Live k) (p : s.Link k x g) (q : s.Link k y h) :
    s.Link (k+1) (x*y) (g*h) := by
  have e := ((uniform_product ι n).choose_spec _ _ _ _ (s.range k) (s.gentle hu)
    _ _ _ _ p q).1
  apply widen_map (x:=x*y) (s.rad_mono (Nat.le_succ _)) s.pos.le _ e
  rw [s.bound_next]
  exact (prices ι n (s.range k)).actual

lemma attached_mul (p : s.Attached π k a) (q : s.Attached π k b) :
    s.Attached π (k+1) (a*b) := by
  obtain ⟨g,hg,hc,hp⟩ := p
  obtain ⟨h,hh,hd,hq⟩ := q
  refine ⟨g*h,by rw [map_mul,hg,hh];rfl,commute_mul hc hd,fun e => ?_⟩
  have he := s.live_mono (Nat.le_succ k) e
  exact s.link_mul he (hp he) (hq he)

lemma mixed_mul (p : s.Mixed π k a b) (q : s.Mixed π k c d) :
    s.Mixed π (k+1) (a*c) (b*d) :=
  ⟨s.formal_mul p.formal q.formal,s.attached_mul π p.left q.left,
    s.attached_mul π p.right q.right⟩

lemma actual_mul {u v r l : G} (p : s.ActualPair π k u v) (q : s.ActualPair π k r l) :
    s.ActualPair π (k+1) (u*r) (v*l) := by
  obtain ⟨x,y,hp⟩ := p
  obtain ⟨z,w,hq⟩ := q
  have e := s.mixed_mul π hp hq
  rw [Prod.mk_mul_mk,Prod.mk_mul_mk] at e
  exact ⟨_,_,e⟩

end HaefligerThurston.Fourier.Schedule
