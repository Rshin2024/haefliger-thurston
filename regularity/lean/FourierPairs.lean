import FourierLifts
/-!
# The admissible relations on formal, actual and paired vertices

Every relation tests two entries. The numerical bound is active whenever
the next clock permits the operation. The prescribed symmetries are
enforced even outside the active range.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j : ℕ}
    {G : Type} [Monoid G] {S : Set (Space ι)}
    {x y z w : F ι H n} {g h : Lifts ι}

lemma supported_one (S : Set (Space ι)) : supported S (1 : F ι H n) :=
  fun _ _ _ _ _ => rfl

lemma supported_mul (a : supported S x) (b : supported S y) : supported S (x*y) := by
  obtain ⟨A,hA⟩ := x.valid.bounded
  obtain ⟨B,hB⟩ := y.valid.bounded
  let R := max (max H.val 2) (max A B)
  have e : Graded.Range 1 H.val H.val R := ⟨zero_lt_one,le_rfl,H.property,le_rfl,
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
  have hu := x.valid.effective (R:=R) (fun l hl i m =>
    (hA l hl i m).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hv := y.valid.effective (R:=R) (fun l hl i m =>
    (hB l hl i m).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have he := ((uniform_effective ι n).choose_spec _ _ _ _ e _ _ hu hv).2
  exact fun v h l _ => he v (fun m hm => ⟨a v h _ hm,b v h _ hm⟩) l

omit [DecidableEq ι] in
lemma commute_mul (a : commutes S (action g)) (b : commutes S (action h)) :
    commutes S (action (g*h)) := by
  intro v hv u
  rw [action_mul,Function.comp_apply,b v hv,a v hv,Function.comp_apply]

namespace Schedule
variable (s : Schedule ι H n) (π : Projection ι G)

def Pair (k : ℕ) (x y : F ι H n) :=
  Stage.PairBound (n+2) s.t (s.rad k) (s.bound k) x y

def Link (k : ℕ) (x : F ι H n) (g : Lifts ι) :=
  Represents s.t H.val (s.rad k) (s.bound k) (n+2) x.jet (action g)

structure Formal (k : ℕ) (x y : F ι H n) : Prop where
  left : supported s.sym x
  right : supported s.sym y
  pair : s.Live k → s.Pair k x y

def Attached (k : ℕ) (z : F ι H n × G) :=
  ∃ g, π.ρ g = z.2 ∧ commutes s.sym (action g) ∧ (s.Live k → s.Link k z.1 g)

structure Mixed (k : ℕ) (x y : F ι H n × G) : Prop where
  formal : s.Formal k x.1 y.1
  left : s.Attached π k x
  right : s.Attached π k y

def ActualPair (k : ℕ) (g h : G) :=
  ∃ x y, s.Mixed π k (x,g) (y,h)

lemma pair_mono (e : k≤j) (a : s.Pair k x y) : s.Pair j x y :=
  widen_pair (s.rad_mono e) s.pos.le (s.bound_mono e) a

lemma link_mono (e : k≤j) (a : s.Link k x g) : s.Link j x g :=
  widen_map (s.rad_mono e) s.pos.le (s.bound_mono e) a

lemma formal_mono (e : k≤j) (a : s.Formal k x y) : s.Formal j x y :=
  ⟨a.left,a.right,fun hu => s.pair_mono e (a.pair (s.live_mono e hu))⟩

lemma attached_mono {x : F ι H n × G} (e : k≤j) (a : s.Attached π k x) :
    s.Attached π j x := by
  obtain ⟨g,hg,hc,ha⟩ := a
  exact ⟨g,hg,hc,fun u => s.link_mono e (ha (s.live_mono e u))⟩

lemma mixed_mono {x y : F ι H n × G} (e : k≤j) (a : s.Mixed π k x y) :
    s.Mixed π j x y :=
  ⟨s.formal_mono e a.formal,s.attached_mono π e a.left,s.attached_mono π e a.right⟩

lemma actual_mono {g h : G} (e : k≤j) (a : s.ActualPair π k g h) :
    s.ActualPair π j g h := by
  obtain ⟨x,y,h⟩ := a
  exact ⟨x,y,s.mixed_mono π e h⟩

lemma pair_one (k : ℕ) : s.Pair k 1 1 := by
  have h := Stage.Bound.one H ι n (n+2) s.pos.le (s.rad k) (s.nn k)
  exact ⟨h,h,fun x => by rw [sub_self,norm_zero];exact mul_nonneg (pow_nonneg s.pos.le _) (s.nn k)⟩

lemma formal_one (k : ℕ) : s.Formal k 1 1 :=
  ⟨supported_one _,supported_one _,fun _ => s.pair_one k⟩

lemma attached_flow (hs : supported s.sym x) (u : s.Live k →
    Stage.Bound (n+2) s.t (s.rad k) (s.bound k) x) :
    s.Attached π k (x,π.evaluate s.t x) :=
  ⟨flow s.t x,rfl,commutes_flow hs s.t,fun h =>
    represented_self s.pos.le (s.nn k) (effective (u h))⟩

lemma attached_one (k : ℕ) : s.Attached π k 1 := by
  have e := s.attached_flow π (x:=1) (k:=k) (supported_one _) (fun _ => (s.pair_one k).left)
  rw [Projection.evaluate,flow_one,map_one] at e
  exact e

lemma mixed_one (k : ℕ) : s.Mixed π k 1 1 :=
  ⟨s.formal_one k,s.attached_one π k,s.attached_one π k⟩

lemma actual_one (k : ℕ) : s.ActualPair π k 1 1 :=
  ⟨1,1,s.mixed_one π k⟩

end Schedule
end HaefligerThurston.Fourier
