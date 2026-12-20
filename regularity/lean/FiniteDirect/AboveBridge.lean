import FiniteDirect.Order
import FiniteDirect.AboveSphere

/-!
# Transfer by local evaluation on subdivisions of a finite filling

The proof uses one subdivision level large enough for the filler and
for both ends of all the comparison prisms. In particular no natural
choice of representatives for every spatial germ is needed.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Strip Hur SphereGlue Filter
open scoped Topology unitInterval

variable {k : ℕ} {X Z : Obj} {Y : Type} [TopologicalSpace Y]

lemma read_cycle (P : Reader X Z) (x : Fin (k+3) → X.simplex (k+1))
    (h : ∀ i, P.Good (x i)) (hz : X.d k (sumFaces X x) = 0) :
    ∀ᶠ q in atTop, Z.d k (P.run (k+1) q (sumFaces X x)) = 0 := by
  filter_upwards [eventually_all.mpr (fun i => P.commutes_gen (x i) (h i))] with q hq
  have e := congrArg (P.run k q) hz
  simp only [sumFaces,map_sum,map_zsmul,map_zero] at e
  simpa only [sumFaces,map_sum,map_zsmul,hq] using e

lemma endpoint_match (b : Bool) (P : Reader Z (sing C(I,Y))) (R : Reader X (sing Y))
    (a : Fin (k+2) → Z.simplex k) (x : Fin (k+2) → X.simplex k)
    (h : ∀ i, Near (fun v : Probe k k => endpoint b (P.read (a i) v) = R.read (x i) v)) :
    ∀ᶠ q in atTop, (movie Y).send b k (P.run k q (sumFaces Z a)) =
      R.run k q (sumFaces X x) := by
  have e (i : Fin (k+2)) := R.run_link P (a i) (x i) ((movie Y).send b k)
    (fun t => by
      filter_upwards [h i t] with v hv
      rw [movie_gen,hv])
  filter_upwards [eventually_all.mpr e] with q hq
  simp only [sumFaces,map_sum,map_zsmul,hq]

lemma pair_refine {A : Type} [AddCommGroup A] {w : X.simplex (k+1) → A}
    (h : Strip.Cocycle X w) (f : Affine X) {z : X.Ch (k+1)}
    (hz : X.d k z = 0) (q : ℕ) :
    pair X w ((reader f).run (k+1) q z) = pair X w z := by
  have e := f.track_d z q
  rw [hz,map_zero,add_zero] at e
  rw [run_reader,← sub_eq_zero,← map_sub,← e]
  exact h.boundary _

theorem invisible_transfer (x : Fin (k+3) → X.simplex (k+1))
    (hx : ∃ b, X.d (k+1) b = sumFaces X x)
    (f : C(Edge (k+1),Y))
    (R : Reader X (sing Y)) (hr : ∀ z : X.simplex (k+2), R.Good z)
    (P : Reader (sing (Edge (k+1))) (sing C(I,Y))) (hp : ∀ i, P.Good (facet i))
    (h₀ : ∀ i, Near (fun v : Probe (k+1) (k+1) =>
      endpoint false (P.read (facet i) v) = R.read (x i) v))
    (h₁ : ∀ i, Near (fun v : Probe (k+1) (k+1) =>
      endpoint true (P.read (facet i) v) = (f.comp (facet i)).comp (affineMap v))) :
    Invisible f := by
  apply invisible_of_pair
  intro A _ w hw
  have H : Strip.Cocycle (sing Y) w := hw
  have ca := read_cycle P facet hp (sphere_cycle k)
  have cb := R.zero_of_bounds w H hr hx
  have cc := endpoint_match false P R facet x h₀
  have cd := endpoint_match true P (reader (singularAffine Y)) facet
    (fun i => f.comp (facet i)) h₁
  obtain ⟨q,hca,hcb,hcc,hcd⟩ := (ca.and (cb.and (cc.and cd))).exists
  have e := movie_pair hw hca
  rw [hcc,hcd,pair_refine H _ (map_sphere_cycle f)] at e
  exact e.trans hcb

end FiniteOrderTools.FiniteGerms.Above
