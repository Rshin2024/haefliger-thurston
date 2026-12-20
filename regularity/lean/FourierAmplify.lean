import FourierInterpolation
/-!
# A second comparison at higher precision on the same actual word

The Wall calculation stays in its original group and the nominal
radius is unchanged. The auxiliary comparison pads the generated fields
by zero in higher time grades. Its effective radius may be the full H.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Upgrade
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Finset
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m k j l : ℕ}
    {G : Type} [Monoid G] {s : Schedule ι H n} {d : Schedule ι H m}
    {π : Projection ι G} {g h : G} {raw : Set G}

omit [DecidableEq ι] in
lemma pad_field (e : n≤m) (t : ℝ) (x : F ι H n) :
    Stage.field t (Stage.pad e x) = Stage.field t x := by
  have h : Ico 1 (n+2) ⊆ Ico 1 (m+2) := fun a ha =>
    mem_Ico.mpr (by rw [mem_Ico] at ha;omega)
  unfold Stage.field total
  change (∑ a ∈ Ico 1 (m+2), t^a • x.jet a) = _
  exact (Finset.sum_subset h (fun i _ hi => by rw [x.valid.outside i hi,smul_zero])).symm

omit [DecidableEq ι] in
lemma pad_effective {t h R : ℝ} (e : n≤m) (ht : 0≤t) (hr : 0≤R)
    {x : F ι H n} (u : Stage.Bound (n+2) t h R x) :
    Effective t H.val H.val R (m+2) (Stage.pad e x).jet := by
  refine ⟨fun a _ => (Stage.pad e x).valid.regular a,fun i a ha =>
    ⟨?_,?_,((Stage.pad e x).valid.layer a ha).vanish i⟩⟩
  · by_cases hx : a ∈ Ico 1 (n+2)
    · exact (u i a hx).1
    intro q
    change ‖modes (x.jet a) i q‖ ≤ _
    rw [x.valid.outside a hx,modes_zero,norm_zero];exact hr
  · intro q hq
    rw [table,((Stage.pad e x).valid.layer a ha).vanish i q hq,norm_zero];positivity

structure Compatible (s : Schedule ι H n) (k : ℕ) (d : Schedule ι H m) : Prop where
  longer : n ≤ m
  time : d.t = s.t
  full : d.h = H.val
  large : s.bound (k+1) ≤ d.R
  live : d.Live (2^k)

def Traced (d : Schedule ι H m) (π : Projection ι G) (k : ℕ) (g : G) :=
  ∃ f : Lifts ι, π.ρ f = g ∧ ∃ x, d.Link k x f

lemma Traced.mono (u : Traced d π k g) (e : k≤j) : Traced d π j g := by
  obtain ⟨f,hf,x,hx⟩ := u
  exact ⟨_,hf,_,d.link_mono e hx⟩

lemma Traced.mul (u : Traced d π j g) (v : Traced d π j h) (a : d.Live j) :
    Traced d π (j+1) (g*h) := by
  obtain ⟨f,rfl,x,hx⟩ := u;obtain ⟨z,rfl,y,hy⟩ := v
  exact ⟨f*z,map_mul _ _ _,x*y,d.link_mul a hx hy⟩

lemma Traced.one (d : Schedule ι H m) (π : Projection ι G) (k : ℕ) : Traced d π k 1 := by
  have h := d.pair_one k
  refine ⟨flow d.t (1:F ι H m),by rw [flow_one,map_one],1,?_⟩
  exact represented_self d.pos.le (d.nn k) (effective h.left)

lemma Traced.list (w : List G) (a : d.Live w.length) (h : ∀ g ∈ w, Traced d π 0 g) :
    Traced d π w.length w.prod := by
  induction w with
  | nil => exact Traced.one d π 0
  | cons g w ih =>
    have e := d.live_mono (Nat.le_succ w.length) a
    have u := ih e (fun x hx => h x (List.mem_cons_of_mem g hx))
    exact ((h g (List.mem_cons_self ..)).mono (Nat.zero_le _)).mul u e

lemma Compatible.flow_link (u : Compatible s k d) (e : j ≤ k+1)
    {x : F ι H n} (a : Stage.Bound (n+2) s.t (s.rad j) (s.bound j) x) :
    d.Link 0 (Stage.pad u.longer x) (flow s.t x) := by
  have y := (pad_effective u.longer s.pos.le (s.nn j) a).enlarge s.pos.le
    ((s.bound_mono e).trans u.large)
  have t := d.nn 0
  rw [d.bound_zero] at t
  rw [Schedule.Link,d.rad_zero,u.full,d.bound_zero,u.time,action_flow,←pad_field u.longer]
  exact represented_self s.pos.le t y

lemma Compatible.word (u : Compatible s k d)
    (a : ∀ g ∈ raw, Traced d π 0 g) (w : s.Word π raw k g) : Traced d π (2^k) g := by
  obtain ⟨w,hw,hp,rfl⟩ := w
  apply Traced.mono _ hw
  apply Traced.list w (d.live_mono hw u.live)
  intro g hg
  rcases hp g hg with h|⟨x,h,_,rfl⟩
  · exact a _ h
  exact ⟨flow s.t x,rfl,_,u.flow_link (Nat.le_succ _) h⟩

lemma Traced.chosen (u : Traced d π j g) (e : d.Live j) :
    ∃ x, d.Link j x (π.selected g) := by
  obtain ⟨f,hf,x,hx⟩ := u
  rw [π.selected_eq (d.link_small e hx) hf]
  exact ⟨_,hx⟩

end HaefligerThurston.Fourier.Upgrade
