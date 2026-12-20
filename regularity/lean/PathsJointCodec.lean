import PathsJointProjection

/-!
# Bounded integral splitting on every intersection of sheet kernels

One unnormalized section costs 2^n at vertical degree n. The fixed
reference projection costs at most 2^(card ι+1) normalized colored
terms for each output symbol, uniformly in the length of a possibly
repeated exterior list.
-/

noncomputable section
namespace HaefligerThurston.Paths.Joint
open Fourier Fourier.Graph Fourier.Graph.Color Sheets Localize
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Diagram Classical

variable {ι : Type} [Fintype ι] {n m k j p t r : ℕ}
  {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
  {y : Bundle ι} {L : List ι} {D : Gate ι p t} {U : Markers ι p}

def size (ι : Type) [Fintype ι] := 2^(Fintype.card ι+1)

def group (D : Gate ι p t) (k j : ℕ) (U : Markers ι p) (L : List ι) (n : ℕ)
    (y : Bundle ι) := memberOf L y ∧ Terms (Saved D k j U n) (size ι) y

lemma group.grade (e : group D k j U L n y) : y ∈ (W ι).grade n := by
  apply e.2.mem
  rintro _ ⟨F,_,rfl⟩
  exact Diagram.Grid.trace_grade _ List.length_ofFn

lemma group.relax (e : group D k j U L n y) (a : k≤r) : group D r j U L n y :=
  ⟨e.1,e.2.relax fun _ h => Saved.less h Set.Subset.rfl a (Nat.add_le_add_left a _)⟩

def gateProjector (D : Gate ι p t) (r j : ℕ) (U : Markers ι p) (L : List ι) :=
  projector (protect U (tolerance p t) r) (D.bound j r) (D.high r) L

def assign (D : Gate ι p t) (r j : ℕ) (U : Markers ι p) (L : List ι) :
    RawPaint ι →+ Bundle ι →₀ ℤ :=
  FreeAbelianGroup.lift fun s => single (gateProjector D r j U L (.of s)) 1

def encode (D : Gate ι p t) (r j : ℕ) (U : Markers ι p) (L : List ι) :=
  (assign D r j U L).comp (Source.unpack ι (Set ι))

lemma assign_one (a : Color.Source ι (Set ι)) :
    assign D r j U L (.of a) = single (gateProjector D r j U L (.of a)) 1 :=
  FreeAbelianGroup.lift_apply_of _ _

lemma assign_fix (x : RawPaint ι) :
    Pos.linear _ (assign D r j U L x) = gateProjector D r j U L x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add,a,b]
  | neg _ a => simp only [map_neg,a]
  | of a => rw [assign_one,Pos.linear_one,one_smul]

lemma projection_label (l : List ι) {x : RawPaint ι} (e : pallet D r j U n x) :
    group D r j U l n (gateProjector D r j U l x) := by
  refine ⟨projector_valid _,?_⟩
  unfold gateProjector projector
  have g := sieve_price (Terms.single e) (names l) (fun _ => False)
  rw [mul_one] at g
  exact g.enlarge (Nat.pow_le_pow_right (by decide) (names_length l))

lemma assign_price (l : List ι) {x : RawPaint ι} (e : Terms (pallet D r j U n) m x) :
    Terms (Pos.unit (group D r j U l n)) m (assign D r j U l x) := by
  apply e.change
  intro a h
  refine ⟨_,projection_label l h,?_⟩
  obtain ⟨F,_,_,rfl⟩ := h
  rw [assign_one]

lemma encode_price (l : List ι) (e : Terms (Saved D k j U n) m y) (a : k<t) (b : n≤p+2) :
    Terms (Pos.unit (group D (k+1) j U l n)) (m*2^n) (encode D (k+1) j U l y) :=
  assign_price l (Color.unpack e a b)

variable [Nonempty ι]

lemma encode_fix (e : Terms (Saved D k j U n) m y) (a : k<t) (b : n≤p+2) (h : memberOf L y) :
    Pos.linear _ (encode D (k+1) j U L y) = y := by
  rw [encode,AddMonoidHom.comp_apply,assign_fix]
  exact projector_fixes (Color.unpack e a b)
    (e.mem _ (fun _ u => Single.genuine u)) h

lemma extract (e : Terms (Saved D k j U n) m y) (a : k<t) (b : n≤p+2) (h : memberOf L y) :
    Terms (group D (k+1) j U L n) (m*2^n) y := by
  rw [← encode_fix e a b h]
  apply (encode_price L e a b).change
  rintro _ ⟨v,u,rfl⟩
  rw [Pos.linear_one,one_smul];exact u

theorem splits (D : Gate ι p t) (j : ℕ) (U : Markers ι p) (L : List ι) (a : k<t)
    (b : n≤p+2) :
    Pos.Splits (group D k j U L n) (group D (k+1) j U L n) (size ι*2^n) := by
  intro S h
  exact ⟨encode D (k+1) j U L,fun y hy =>
    ⟨encode_fix (h y hy).2 a b (h y hy).1,encode_price L (h y hy).2 a b⟩⟩

end HaefligerThurston.Paths.Joint
