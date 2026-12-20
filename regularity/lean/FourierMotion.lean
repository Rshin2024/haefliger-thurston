import FourierProduct
/-!
# Independent replacements in the two graph prisms

Each input may stay unchanged, replace its actual component by the
flow, or replace its formal component by the projected logarithm.
Both entries of the pair may make independent choices.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G)
    {x y : F ι H n} {a b c d : F ι H n × G} {f : Lifts ι} {g : G}

def viaFlow (x : F ι H n) : F ι H n × G := (x,π.evaluate s.t x)
def viaLog (g : G) : F ι H n × G := (π.sectionAt H n s.t g,g)

structure Move (k : ℕ) (a b : F ι H n × G) : Prop where
  support : supported s.sym b.1
  attached : s.Attached π (k+1) b
  error : s.Live (k+1) →
    Near (s.t^(n+2)*s.bound k^logExp ι n) (Stage.field s.t b.1) (Stage.field s.t a.1)

lemma attached_bound (e : s.Live k) (p : s.Attached π k a) :
    Stage.Bound (n+2) s.t (s.rad k) (s.bound k) a.1 := by
  obtain ⟨_,_,_,h⟩ := p
  exact (h e).fits

lemma link_small (e : s.Live k) (p : s.Link k x f) : SmallLift f := by
  let w : Taylor.Window ι n := ⟨s.t,H.val,s.rad k,s.bound k,s.range k⟩
  exact (w.near_id p).mono (s.chart_bound e)

lemma link_log (e : s.Live k) (p : s.Link k x f) (h : π.ρ f = g) :
    s.Link (k+1) (π.sectionAt H n s.t g) f ∧
      Near (s.t^(n+2)*s.bound k^logExp ι n)
        (Stage.field s.t (π.sectionAt H n s.t g)) (Stage.field s.t x) := by
  rw [π.section_small H n s.t (s.link_small e p) h]
  have v := ((Taylor.uniform ι n).choose_spec _ _ _ _ (s.range k) (s.logs_small e)).1
    _ _ (action_smooth f).continuous p
  refine ⟨?_,v.2.2⟩
  have hr := s.nn k
  have hq : s.bound k^logExp ι n ≤ s.bound (k+1) := by
    rw [s.bound_next]
    linarith [(prices ι n (s.range k)).logs,pow_nonneg hr (logExp ι n)]
  rw [Link,s.rad_next]
  exact Graded.enlarge s.pos.le hq v.1

lemma no_error (k : ℕ) (x : F ι H n) :
    Near (s.t^(n+2)*s.bound k^logExp ι n) (Stage.field s.t x) (Stage.field s.t x) := by
  intro z;rw [sub_self,norm_zero]
  exact mul_nonneg (pow_nonneg s.pos.le _) (pow_nonneg (s.nn k) _)

lemma stay (hs : supported s.sym a.1) (p : s.Attached π k a) : s.Move π k a a :=
  ⟨hs,s.attached_mono π (Nat.le_succ _) p,fun _ => s.no_error k _⟩

lemma flow_move (hs : supported s.sym a.1) (p : s.Attached π k a) :
    s.Move π k a (s.viaFlow π a.1) := by
  have h := s.attached_mono π (Nat.le_succ _) p
  exact ⟨hs,s.attached_flow π hs (fun e => s.attached_bound π e h),fun _ => s.no_error k _⟩

lemma log_move (p : s.Attached π k a) : s.Move π k a (s.viaLog π a.2) := by
  obtain ⟨f,hf,hc,h⟩ := p
  have e := fun u : s.Live (k+1) => s.link_log π (s.live_mono (Nat.le_succ k) u)
    (h (s.live_mono (Nat.le_succ k) u)) hf
  exact ⟨π.section_support H n s.pos s.unit hf hc,
    ⟨f,hf,hc,fun u => (e u).1⟩,fun u => (e u).2⟩

lemma replaced (p : s.Mixed π k a b) (u : s.Move π k a c) (v : s.Move π k b d) :
    s.Mixed π (k+1) c d := by
  refine ⟨⟨u.support,v.support,fun e => ?_⟩,u.attached,v.attached⟩
  have h := p.formal.pair (s.live_mono (Nat.le_succ _) e)
  refine ⟨s.attached_bound π e u.attached,s.attached_bound π e v.attached,?_⟩
  apply (((u.error e).trans h.near).trans (v.error e).symm).mono
  rw [s.bound_next]
  apply le_trans _ (mul_le_mul_of_nonneg_left (prices ι n (s.range k)).logs
    (pow_nonneg s.pos.le _))
  exact le_of_eq (by ring)

end HaefligerThurston.Fourier.Schedule
