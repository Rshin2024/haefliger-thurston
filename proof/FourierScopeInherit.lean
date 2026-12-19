import FourierScopeLocal
/-!
# Every common symmetry descends to the new differential and comparison
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Scope
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a b : G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
  {B : Subgroup G} {P : Wall.Price} {F : I → Prop}

open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Center
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {s : Schedule ι H n} {L : Set (Space ι)}

variable {X : Matrix (shape (Actual ι)) h}

def joined (F : I→Prop) (H : Radius) (n : ℕ) (L : Set (Space ι))
    (q : I × (formalResolution ι H n).index) := F q.1 ∧ clean H n L q.2

theorem inherit_rows (s : Schedule ι H n) (e : Closed (group L) F X)
    (q : I × (formalResolution ι H n).index) (a : joined F H n L q) :
    (change X (Mix.contraction s)).compare (node (Actual ι) q) ∈ allowed (group L) F ∧
    (change X (Mix.contraction s)).matrix.row q ∈ allowed (group L) (joined F H n L) := by
  let p := ht h (formalResolution ι H n).height q + 1
  obtain ⟨P,hp,ha,hr⟩ := price (amount X q.1) ι H n p
  have g := local_control s L hp
  have r : (scale (group L) P).Room p := hr
  have y : (Scale.joint (tags X P F) (family H n L)).ok 0 q :=
    ⟨⟨a.1,ha⟩,a.2⟩
  obtain ⟨b,c⟩ := g.change_rows r (rows e P p) (Nat.lt_succ_self _) y
  exact ⟨batch_allowed b (fun _ v => v.1),batch_allowed c (fun _ v => ⟨v.1.1,v.2⟩)⟩

theorem inherit_closed (s : Schedule ι H n) (e : Closed (group L) F X) :
    Closed (group L) (joined F H n L) (change X (Mix.contraction s)).matrix :=
  fun q a => (inherit_rows s e q a).2

def labels (f : I→Finset (ι→ℤ)) (H : Radius) (n : ℕ)
    (q : I × (formalResolution ι H n).index) :=
  f q.1 ∪ (formalResolution ι H n).assigned q.2

lemma rank (f : I→Finset (ι→ℤ)) (H : Radius) (n : ℕ)
    (r : ∀ i, (f i).card ≤ h i) (q : I × (formalResolution ι H n).index) :
    (labels f H n q).card ≤ ht h (formalResolution ι H n).height q :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (r _) ((formalResolution ι H n).rank _))

lemma supports_union (f : I→Finset (ι→ℤ)) (H : Radius) (n : ℕ) (L : Set (Space ι))
    (q : I × (formalResolution ι H n).index) :
    Supports L (labels f H n q) ↔ joined (fun i => Supports L (f i)) H n L q := by
  constructor
  · intro e
    exact ⟨fun k hk => e k (Finset.mem_union_left _ hk),fun k hk => e k (Finset.mem_union_right _ hk)⟩
  · intro e k hk
    exact (Finset.mem_union.mp hk).elim (e.1 k) (e.2 k)

def Symmetric (X : Matrix (shape (Actual ι)) h) (f : I→Finset (ι→ℤ)) :=
  ∀ L : Set (Space ι), Closed (group L) (fun i => Supports L (f i)) X

theorem symmetric (s : Schedule ι H n) {f : I→Finset (ι→ℤ)} (e : Symmetric X f) :
    Symmetric (change X (Mix.contraction s)).matrix (labels f H n) := by
  intro L
  have h : (fun i => Supports L (labels f H n i)) =
      joined (fun i => Supports L (f i)) H n L :=
    funext fun i => propext (supports_union _ _ _ _ i)
  rw [h]
  exact inherit_closed s (e L)

end HaefligerThurston.Fourier.Tower.Scope
