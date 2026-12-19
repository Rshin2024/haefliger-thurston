import EvaluationTemplates
/-!
# Evaluation of a finite jet alphabet on uniform families
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Sharp WeightedCE WeightedCE.Grading
variable {ι J : Type} [Fintype ι] [DecidableEq ι]

namespace Poly
variable {B : Type} [CommRing B] [Algebra ℚ B] {D : Chart ι B}
    {S T : Submodule ℚ (ι → B)} (s : Region D S) (t : Region D T) (h : T ≤ S)

lemma pack_inclusion (u : Laurent t) :
    pack s (Laurent.includeSeries s t h u) = pack t u := by
  induction u using Laurent.induction t with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | one k x => rw [Laurent.inc_pure];funext i;rw [pack_pure,pack_pure];rfl

lemma projected {a b M N : ℕ} (hd : b ≤ a) (hn : M ≤ N) (v : Band t a N) :
    Close (Polynomial.X : Polynomial B) M
      (polynomial s b M (Sharp.projected (Laurent.compare s t h) hd hn v)) (polynomial t a N v) := by
  have he := masked s ((Laurent.compare s t h).lower_image (Slice.lower_incl v)) M
  change Close _ _ _ (pack s (Laurent.includeSeries s t h (Slice.incl v))) at he
  rw [pack_inclusion] at he
  exact he

end Poly

namespace Slots
open Hopf Polynomial
attribute [local instance] coeffRing
variable {j a N : ℕ} {s t : ℝ}

abbrev Args (ι J : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) := Fin j × ι → R ι J

def evalP (v : Args ι J j) :
    DiffMap (Poly.poly (D ι j)) (chart ι J) :=
  Poly.extend (substitute (fromWidth ι J) v) (time_flat ι J)

lemma evalP_X (v : Args ι J j) : (evalP v).hom X = time ι J :=
  Poly.extend_X _ _

lemma evalP_C (v : Args ι J j) (f : A ι j) :
    (evalP v).hom (C f) = (substitute (fromWidth ι J) v).hom f :=
  Poly.extend_C _ _ _

lemma evalP_raw (v : Args ι J j) (a : Fin j) (i : ι) :
    (evalP v).hom (raw ι a i) = v (a,i) := by
  rw [raw,evalP_C,substitute_X,multi_zero]

lemma evalP_cut (v : Args ι J j) {s₀ : ℝ} (hs : 0 < s₀) :
    (evalP v).hom (cut ι j hs) = (fromWidth ι J).hom (Input.χ ι hs) := by
  rw [cut,evalP_C,substitute_C]

def gen (s : ℝ) (a N : ℕ) (v : Args ι J j) :
    Jet ι j s a N →ₗ[ℚ] (ι → R ι J) where
  toFun x := (evalP v).hom ∘ packed ι j s a N x
  map_add' x y := by
    funext i
    exact (congrArg (evalP v).hom (congrFun ((packed ι j s a N).map_add x y) i)).trans
      (RingHom.map_add _ _ _)
  map_smul' q x := by
    funext i
    exact (congrArg (evalP v).hom (congrFun ((packed ι j s a N).map_smul q x) i)).trans
      ((evalP v).smul _ _)

lemma gen_support (v : Args ι J j) (x : Jet ι j s a N) (i : ι) :
    gen s a N v x i ∈ region ι J s :=
  Poly.supp (substitute (fromWidth ι J) v) (time_flat ι J)
    (I:=I ι j s) (K:=region ι J s) (fun _ ht => substitution_support v ht)
    (Poly.polynomial_mem (S ι j s) x i)

lemma gen_divisible (v : Args ι J j) (x : Jet ι j s a N) (i : ι) :
    time ι J ^ a ∣ gen s a N v x i := by
  have e := map_dvd (evalP v).hom (Poly.polynomial_low (S ι j s) x i)
  rw [RingHom.map_pow, evalP_X] at e
  exact e

lemma gen_positive (v : Args ι J j) (ha : 1 ≤ a) (x : Jet ι j s a N) (i : ι) :
    time ι J ∣ gen s a N v x i :=
  dvd_trans (by simpa using pow_dvd_pow (time ι J) ha) (gen_divisible v x i)

lemma gen_lie (v : Args ι J j) (x y : Jet ι j s a N) :
    Close (time ι J) N (gen s a N v ⁅x,y⁆) (vfBracket (chart ι J) (gen s a N v x) (gen s a N v y)) := by
  intro i
  have e := (Poly.polynomial_bracket (S ι j s) x y i).map (B:=R ι J) (evalP v).hom
  rw [evalP_X] at e
  change Cong _ _ _ (((evalP v).hom ∘ vfBracket _ _ _) i) at e
  rw [(evalP v).bracket] at e
  exact e

lemma second_close (hs : 0 ≤ s) (h : s < t) (x : Jet ι 2 s 2 (N+1)) :
    Close (X : (A ι 2)[X]) N (packed ι 2 t 1 N (second ι hs h N x))
      (packed ι 2 s 2 (N+1) x) :=
  Poly.projected (S ι 2 t) (S ι 2 s)
    ((Width.system ι).jcollar (Fin 2 × ι) hs h).sub (by decide) (by omega) x

end Slots
end HaefligerThurston.Evaluation
