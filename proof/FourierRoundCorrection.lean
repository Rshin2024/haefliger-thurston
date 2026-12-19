import FourierRoundPlan
/-!
# Adding a preliminary boundary without recharging any actor
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Wall.Tuples.Paired
variable {d q M B : ℕ} {t : Bootstrap.Parameters} {T : Bootstrap.Tower t}
    {b y : Col I (Actual ι)} {f : Bool}
    {E : Extension X l} {F' : Set (I × J)}

lemma add_entries (x y : Col I (Actual ι)) :
    Age.entries (x+y) ⊆ Age.entries x ∪ Age.entries y := by
  classical
  let _ : DecidableEq (Actual ι) := Classical.typeDecidableEq _
  rintro _ ⟨t,ht,a,ha,rfl⟩
  exact (Finset.mem_union.mp (pin_union _ _ ht)).imp
    (fun h => ⟨t,h,a,ha,rfl⟩) (fun h => ⟨t,h,a,ha,rfl⟩)

lemma add_ratios (x y : Col I (Actual ι)) :
    Age.ratios (x+y) ⊆ Age.ratios x ∪ Age.ratios y := by
  classical
  let _ : DecidableEq (Actual ι) := Classical.typeDecidableEq _
  rintro _ ⟨t,ht,a,ha,b,hb,rfl⟩
  exact (Finset.mem_union.mp (pin_union _ _ ht)).imp
    (fun h => ⟨t,h,a,ha,b,hb,rfl⟩) (fun h => ⟨t,h,a,ha,b,hb,rfl⟩)

lemma Packet.add (a : Packet T m F h d q f M x) (b : Packet T m F h d q f B y) :
    Packet T m F h d q f (M+B) (x+y) := by
  classical
  let _ : DecidableEq (Actual ι) := Classical.typeDecidableEq _
  exact ⟨a.shape.add b.shape,
    ⟨fun t ht => (Finset.mem_union.mp (pin_union _ _ ht)).elim
      (a.bounds.lifts t) (b.bounds.lifts t),
    fun g hg => (add_entries _ _ hg).elim (a.bounds.actors g) (b.bounds.actors g),
    fun g hg => (add_ratios _ _ hg).elim (a.bounds.low g) (b.bounds.low g),
    fun g hg => (add_ratios _ _ hg).elim (a.bounds.high g) (b.bounds.high g)⟩,
    fun g hg => (add_entries _ _ hg).elim (a.low g) (b.low g)⟩

lemma Pair.correct {c : Col I (Actual ι)} (a : Pair T m E F F' d M y w b)
    (v : classes y-classes x=classes (X.d c)) (z : Packet T m F h d (d+1) false B c) :
    Pair T m E F F' d (M+B) x w (b+c) := by
  refine ⟨a.cycle,?_,a.new.width (Nat.le_add_right _ _),a.link.add z⟩
  rw [map_add,map_add,←v,←a.relation];abel

lemma global_mono (p L : ℕ) (u : M≤B) : globalWidth p M L ≤ globalWidth p B L :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right u _)

lemma Finished.correct {M₀ M₁ k : ℕ} {A' : Finset (I × J)} {mark : Mark E.matrix}
    {c : Col I (Actual ι)}
    (a : Finished T m E mark F A' Z g C p d L (M₀*P.w k) (globalWidth p M₀ L) y w b)
    (v : classes y-classes x=classes (X.d c))
    (z : Packet T m F h d (d+1) false M₁ c) (hk : P.w k ≤ L) :
    Finished T m E mark F A' Z g C p d L ((M₀+M₁)*P.w k) (globalWidth p (M₀+M₁) L) x w (b+c) := by
  refine ⟨a.base,a.count.trans (global_mono _ _ (Nat.le_add_right _ _)),
    (Nat.mul_le_mul_left _ hk).trans (chain_le _ _ _),a.retained,a.compared,?_⟩
  rw [add_mul]
  exact a.pair.correct v (z.width (Nat.le_mul_of_pos_right _ (P.one _)))

end HaefligerThurston.Fourier.Tower.Round
