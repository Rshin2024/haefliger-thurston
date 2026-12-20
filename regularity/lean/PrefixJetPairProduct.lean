import PrefixJetPairs
/-!
# Product control on field tuples at every truncation

The true comparison is in C⁰. The end-of-stage exponent on outliers
is unchanged. Pairwise agreement of the total fields retains the
active precision c even when c<N.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Stage
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N m : ℕ}
  {t h R S : ℝ} {x y z w : Stage ι H m}

def size (ι : Type) [Fintype ι] (m : ℕ) (H t R : ℝ) :=
  t*(loss ι (nominal H (m+2))*((m+2:ℕ):ℝ)*R)

def ready (ι : Type) [Fintype ι] (m : ℕ) (H t R : ℝ) :=
  6*loss ι (nominal H (m+2))*size ι m H t R ≤ 1

lemma Bound.compare (u : Bound N t h R x) (v : Bound N t h R y) (e : Range t H.val h R)
    (hr : gentle ι (m+2) H.val t R) :
    Near (t^(m+2)*R^(uniform_product ι m).choose)
      (omega (field t x) ∘ omega (field t y)) (omega (field t (x*y))) := by
  have a : 0 ≤ R := by linarith [e.large]
  have h' : Range t H.val H.val R := ⟨e.pos,e.unit,H.property,le_rfl,e.allowance,e.large⟩
  exact (((uniform_product ι m).choose_spec t H.val H.val R h' hr _ _ _ _
    (represented_self e.pos.le a (u.active e.pos.le a))
    (represented_self e.pos.le a (v.active e.pos.le a))).1).close

lemma Bound.lip (u : Bound N t h R x) (e : Range t H.val h R)
    (hr : gentle ι (m+2) H.val t R) : Lip (1/2) (field t x) := by
  have a : 0 ≤ R := by linarith [e.large]
  exact (u.active e.pos.le a).gentle_lip e.pos e.unit a H.property (by omega) hr

lemma PairBound.omega_close (u : PairBound N t h R x y) (e : Range t H.val h R)
    (hr : gentle ι (m+2) H.val t R) :
    Near (2*(t^(m+2)*R)) (omega (field t x)) (omega (field t y)) :=
  (regular t x).stable_one (regular t y) (u.right.lip e hr) u.near

lemma PairBound.after_mul (u : PairBound N t h R x y) (v : PairBound N t h R z w)
    (e : Range t H.val h R) (hr : gentle ι (m+2) H.val t R) :
    Near (t^(m+2)*(2*R^(uniform_product ι m).choose+6*R))
      (omega (field t (x*z))) (omega (field t (y*w))) := by
  have he := product_near (regular t y) (u.right.lip e hr)
    (u.omega_close e hr) (v.omega_close e hr)
  exact (((u.left.compare v.left e hr).symm.trans he).trans
    (u.right.compare v.right e hr)).mono (le_of_eq (by ring))

def productPrice (ι : Type) [Fintype ι] [DecidableEq ι] (n m : ℕ) (R : ℝ) :=
  R^(short_product ι n).choose + (4*R^(uniform_product ι m).choose+12*R)

omit [DecidableEq ι] in
lemma size_mono (ι : Type) [Fintype ι] (m : ℕ) (H : Radius) (ht : 0≤t) (he : R ≤ S) :
    size ι m H.val t R ≤ size ι m H.val t S := by
  have hk := (basic ι (zero_le_one.trans (nom_one H.property (show 2 ≤ m+2 by omega)))).1
  unfold size
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) ht

omit [DecidableEq ι] in
lemma gentle_of_ready (ht : 0≤t) (he : R ≤ S) (hr : ready ι m H.val t S) :
    gentle ι (m+2) H.val t R := by
  have hk := (basic ι (zero_le_one.trans (nom_one H.property (show 2 ≤ m+2 by omega)))).1
  apply le_trans (mul_le_mul_of_nonneg_left (size_mono ι m H ht he) (zero_le_one.trans hk))
  unfold ready at hr
  linarith

theorem PairBound.mul (hm : m≤n) (u : PairBound (n+2) t h R x y)
    (v : PairBound (n+2) t h R z w) (e : Range t H.val h R)
    (hr : ready ι m H.val t (R+R^(short_product ι n).choose)) :
    PairBound (n+2) t h (productPrice ι n m R) (x*z) (y*w) := by
  let S := R^(short_product ι n).choose
  have ha : 0≤R := by linarith [e.large]
  have hs : 0≤S := pow_nonneg ha _
  have hb : S ≤ productPrice ι n m R := le_add_of_nonneg_right (by positivity)
  have h₁ := ((short_product ι n).choose_spec H t h R e m hm x z u.left v.left).1
  have h₂ := ((short_product ι n).choose_spec H t h R e m hm y w u.right v.right).1
  have h₀ := gentle_of_ready (H:=H) e.pos.le (le_add_of_nonneg_right hs) hr
  have he := u.after_mul v e h₀
  have actual (a : Stage ι H m) (h : Bound (n+2) t h S a) :
      Cube (nominal H.val (m+2)) (field t a) ∧ Small (size ι m H.val t (R+S)) (field t a) := by
    have h' := h.active e.pos.le hs
    exact ⟨h'.cube (zero_le_one.trans H.property),
      (h'.field e.pos e.unit hs H.property (by omega)).mono
        (size_mono ι m H e.pos.le (le_add_of_nonneg_left ha))⟩
  obtain ⟨hc,hx⟩ := actual _ h₁
  obtain ⟨hd,hy⟩ := actual _ h₂
  refine ⟨h₁.enlarge e.pos.le hb,h₂.enlarge e.pos.le hb,?_⟩
  apply (Cube.close_of_omega (nom_one H.property (by omega)) hc hd hx hy hr he).mono
  have hh : 0 ≤ t^(m+2)*R^(short_product ι n).choose := mul_nonneg (pow_nonneg e.pos.le _) hs
  unfold productPrice
  linarith

end HaefligerThurston.Prefix.Graded.Stage
