import FiniteDirect.Order
import FiniteDirect.AboveThick

/-!
# Concatenating two compatible coordinate lists

Both lists are converted to arrows out of zero using a common initial
frame. The second may have entries defined only where their weights
are supported. The first has a coordinate at every parameter vertex.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur Nerve Filter
open scoped Topology unitInterval
open ReadCut (dim head tail extend join)
variable {n k m : ℕ} {X : Type} [TopologicalSpace X] {A : Type}

def append (a : IX k → A) (b : IX m → A) : IX (dim k m) → A :=
  Fin.append (m:=k+1) (n:=m+1) a b

@[simp] lemma append_head (a : IX k → A) (b : IX m → A) (i : IX k) :
    append a b (head m i) = a i := Fin.append_left _ _ _

@[simp] lemma append_tail (a : IX k → A) (b : IX m → A) (i : IX m) :
    append a b (tail k i) = b i := Fin.append_right _ _ _

variable [FiniteDirect.Regularity]

omit [FiniteDirect.Regularity] in
lemma append_extend {l : ℕ} (a : IX k → A) (b : IX m → A) (v : IX l → IX k) :
    append a b ∘ extend m v = append (a ∘ v) b := by
  funext i
  refine ReadCut.split (k:=l) (m:=m) i ?_ ?_ <;> intro j <;> simp

def mixPoint (B : FrameGroup n) (f : IX k → Coord n) (g : IX m → Coord n)
    (u : I) (t : S k) (w : S m) : Framed n :=
  (rooted B (append f g)).point (join u t w)

lemma mix_zero (B : FrameGroup n) (f : IX k → Coord n) (g : IX m → Coord n)
    (t : S k) (w : S m) :
    mixPoint B f g 0 t w = (rooted B f).point t := by
  have e : append f g ∘ head m = f := funext (append_head _ _)
  rw [mixPoint,ReadCut.point_head,rooted_restrict,e]

lemma mix_one (B : FrameGroup n) (f : IX k → Coord n) (g : IX m → Coord n)
    (t : S k) (w : S m) :
    mixPoint B f g 1 t w = (rooted B g).point w := by
  have e : append f g ∘ tail k = g := funext (append_tail _ _)
  rw [mixPoint,ReadCut.point_tail,rooted_restrict,e]

lemma mix_face (B : FrameGroup n) (f : IX (k+1) → Coord n) (g : IX m → Coord n)
    (u : I) (t : S k) (w : S m) (i : IX (k+1)) :
    mixPoint B f g u (insert i t) w = mixPoint B (f ∘ i.succAbove) g u t w := by
  rw [mixPoint,mixPoint,ReadCut.point_extend,rooted_restrict,append_extend]

lemma mix_cont (T : Tube n X) (hT : Diagonal T) (B : FrameGroup n)
    (f : IX k → X → Coord n) (g : IX m → X → Coord n)
    (t : C(X,S k)) (w : C(X,S m)) (V : IX m → Set X)
    (ho : ∀ i, IsOpen (V i)) (hf : ∀ i, Compatible T Set.univ (f i))
    (hg : ∀ i, Compatible T (V i) (g i))
    (hw : ∀ i, closure {x | (w x).val i ≠ 0} ⊆ V i) :
    Continuous (fun x : X × I => mixPoint B (fun i => f i x.1)
      (fun i => g i x.1) x.2 (t x.1) (w x.1)) := by
  let H (j : IX (dim k m)) (x : X × I) :=
    append (fun i => f i x.1) (fun i => g i x.1) j
  let s : C(X × I,S (dim k m)) :=
    ⟨fun x => join x.2 (t x.1) (w x.1),ReadCut.continuous_join continuous_snd
      (t.continuous.comp continuous_fst) (w.continuous.comp continuous_fst)⟩
  let U : IX (dim k m) → Set (X × I) :=
    append (fun _ : IX k => Set.univ) (fun i => Prod.fst ⁻¹' V i)
  refine continuous_rooted B H s U ?_ _ (hT.pull continuous_fst) ?_ ?_
  · intro j
    refine ReadCut.split (k:=k) (m:=m) j ?_ ?_
    · intro i
      simp [U]
    · intro i
      simp only [U,append_tail]
      exact (ho i).preimage continuous_fst
  · intro j
    refine ReadCut.split (k:=k) (m:=m) j ?_ ?_
    · intro i
      have h : H (head m i) = f i ∘ Prod.fst := funext fun _ => append_head _ _ _
      rw [h]
      simp only [U,append_head]
      exact (hf i).pull continuous_fst
    · intro i
      have h : H (tail k i) = g i ∘ Prod.fst := funext fun _ => append_tail _ _ _
      rw [h]
      simp only [U,append_tail]
      exact (hg i).pull continuous_fst
  · intro j
    refine ReadCut.split (k:=k) (m:=m) j ?_ ?_
    · intro i
      simp [U]
    · intro i
      simp only [U,append_tail]
      have e : {x | (s x).val (tail k i) ≠ 0} ⊆
          Prod.fst ⁻¹' {x | (w x).val i ≠ 0} := by
        intro x hx h
        apply hx
        change (join x.2 (t x.1) (w x.1)).val (tail k i) = 0
        rw [ReadCut.join_tail,h,mul_zero]
      exact (closure_mono e).trans ((continuous_fst.closure_preimage_subset _).trans
        (Set.preimage_mono (hw i)))

end FiniteOrderTools.FiniteGerms.Above
