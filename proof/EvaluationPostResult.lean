import EvaluationPostGate
/-!
# Smoothed letters for all the finite PairTags tests

The unary and binary operations are fixed maps of the original group,
independent of the high envelope and of the auxiliary high predicate.
The tiny-slot test includes a uniform product bound in the base letters.
-/
noncomputable section
namespace HaefligerThurston.Post
open Evaluation Width Smooth Rapid Filter Hopf Evaluation.Slots

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {s₀ s t : ℝ} {N : ℕ} {hs : 0<s₀} {h : s₀<s} {k : s<t} {hN : 4<N}

def Accept (q : Envelope) (a : Radius) (u w : Param) (M : ℕ → ℝ) (r : ℕ)
    (H : GroupOf ι → Prop) :=
  ∀ g : GroupOf ι, Inside g.val (a.val+4*w.val) → gauge g (r+1) ≤ Real.sqrt u.val →
    q.Holds u w M g → H g

def Residue (a : Radius) (u w : Param) (r N J : ℕ)
    (H : GroupOf ι → Prop) (g : GroupOf ι) :=
  Small a u w r N g ∧ Rewrite.Bounded (Base a u w r H) J g

theorem transported (T : Template ι hs h k hN) (he : t ≤ 1) (P : Device (Space ι))
    (I : Finset (Single ι s N)) (K : Finset (Pair ι t N)) (r e : ℕ) :
    ∃ (q : Gate r) (c : Envelope),
    ∀ (a : Radius) (u w : Param), q.Valid u w →
      ∀ (M : ℕ → ℝ) (H : GroupOf ι → Prop), Accept c a u w M r H →
      ∀ x y, Inputs a u q.L e M x y → H x →
        T.plan.PairTags I K (Base a u w r H) (Small a u w r N)
          (a.oneRule u w P (k.le.trans he) N) (a.twoRule u w P he N) x y := by
  let hh := k.le.trans he
  obtain ⟨d,B,hB,event⟩ := (Tagged.build P he T).strengthen (e:=e)
    (by omega)
    (fun i => smooth_boost P N e (Tagged.single_raw hh N (firstArg ι) i).high)
    (fun i => smooth_boost P N e (Tagged.single_raw hh N (nextArg ι) i).high)
    (fun i => smooth_boost P N e (Tagged.single_raw hh N (productArg ι) i).high)
    (fun j => smooth_boost P N e (Tagged.binary_raw he hN j).high) I K r
  obtain ⟨q,hq⟩ := threshold r e event
  obtain ⟨c,_,hc⟩ := front_exists d hB
  refine ⟨q,c,fun a u w ht M H ha x y hin hx => ?_⟩
  have tests := hq a u w ht M x y hin
  apply tests.pairTags (a.out (a.inward u w x y)) _ _ _ _ (Radius.out_original hin.left)
    (a.first u w P x y hh N) (a.second u w P x y hh N)
    (a.product u w P x y hh N hin.left hin.right) (a.binary u w P x y he N)
  · intro z hz
    rcases hz with rfl|hz
    · rw [Radius.out_original hin.left]
      exact Base.original hin q.enough hx w
    · exact radius_strong hz (Gate.fits ht) hin hc ha
  · intro z hz
    exact radius_fine hz (Gate.fits ht)

/-- Choose e=2 to pay for the two-order embedding on the plane.
The high input condition in order r then refers only to gauge (r-2).
The original first operand is handled separately by the caller's H x. -/
theorem pair_tags (T : Template ι hs h k hN) (he : t ≤ 1)
    (I : Finset (Single ι s N)) (K : Finset (Pair ι t N)) (r e : ℕ) :
    ∃ (q : Gate r) (c : Envelope) (J : ℕ), 1 ≤ J ∧
    ∀ (a : Radius) (u w : Param), q.Valid u w →
      ∃ (A : GroupOf ι → Single ι s N → GroupOf ι)
        (B : GroupOf ι → GroupOf ι → Pair ι t N → GroupOf ι),
      ∀ (M : ℕ → ℝ) (H : GroupOf ι → Prop), Accept c a u w M r H →
      ∀ x y, Inputs a u q.L e M x y → H x →
        T.plan.PairTags I K (Base a u w r H) (Residue a u w r N J H) A B x y := by
  obtain ⟨I',K',J,hJ,ew⟩ := error_length T.plan I K
  obtain ⟨q,c,hq⟩ := transported T he (device (Space ι)) I' K' r e
  refine ⟨q,c,J,hJ,fun a u w ht =>
    ⟨a.oneRule u w (device (Space ι)) (k.le.trans he) N,
      a.twoRule u w (device (Space ι)) he N,?_⟩⟩
  exact fun M H ha x y hin hx => ew (hq a u w ht M H ha x y hin hx)

end HaefligerThurston.Post
