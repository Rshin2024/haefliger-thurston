import FourierCenterLabel
/-!
# Single-frequency probes with linear doubling

At level k each Fourier coefficient costs 2^k times the initial
allowance. This is the only growth within the balanced tensor product.
No power of the allowance is taken at each node of that tree.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {m N k j : ℕ}
  {t h R B : ℝ} {S D : Set (Space ι)}

def amount (R : ℝ) (k : ℕ) := 2^k * R

lemma amount_nn (hr : 0≤R) (k : ℕ) : 0≤amount R k := by unfold amount;positivity
lemma amount_zero (R : ℝ) : amount R 0=R := by simp [amount]
lemma amount_succ (R : ℝ) (k : ℕ) : amount R (k+1)=amount R k+amount R k := by
  unfold amount;rw [pow_succ];ring

lemma amount_mono (hr : 0≤R) : Monotone (amount R) :=
  monotone_nat_of_le_succ fun k => by rw [amount_succ];exact le_add_of_nonneg_right (amount_nn hr k)

def data {i : Key ι H m} (u : Piece ι H m i) : Torus.Field ι := u.toAdd.val

lemma data_cube {i : Key ι H m} (u : Piece ι H m i) :
    Cube (Stage.topRadius H m) (data u) := u.toAdd.property.1

lemma data_product {i : Key ι H m} (u v : Piece ι H m i) : data (u*v) = data u + data v := rfl

def single (N : ℕ) (t h R : ℝ) (S : Set (Space ι)) {i : Key ι H m}
    (k : ℕ) (u v : Piece ι H m i) :=
  Label N (m+1) t H.val h (amount R k) S (data u) (data v)

lemma single_mono {i : Key ι H m} {u v : Piece ι H m i} (ht : 0≤t) (hr : 0≤R)
    (e : k≤j) (a : single N t h R S k u v) : single N t h R S j u v :=
  Label.mono ht (amount_mono hr e) a

lemma single_mul {i : Key ι H m} {u v w z : Piece ι H m i}
    (a : single N t h R S k u v) (b : single N t h R S k w z) :
    single N t h R S (k+1) (u*w) (v*z) := by
  rw [single,amount_succ,data_product,data_product]
  exact Label.add a b (data_cube u).smooth.continuous (data_cube v).smooth.continuous
    (data_cube w).smooth.continuous (data_cube z).smooth.continuous

def probes (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m N : ℕ) (h : ℝ)
    (S : Set (Space ι)) (ht : 0≤t) (hr : 0≤R) : Probes (Piece ι H m) :=
  fun _ => pairCluster (single N t h R S)
    (fun k => Label.zero _ _ _ _ _ ht (amount_nn hr k))
    (fun e a => single_mono ht hr e a) (fun a b => single_mul a b)

lemma probe_iff {i : Key ι H m} {U : Set (Piece ι H m i)} (ht : 0≤t) (hr : 0≤R) :
    (probes ι H m N h S ht hr i).good k U ↔ ∀ u ∈ U, ∀ v ∈ U,
      Label N (m+1) t H.val h (amount R k) S (data u) (data v) := Iff.rfl

lemma probe_change {i : Key ι H m} {U : Set (Piece ι H m i)} (ht : 0≤t)
    (hr : 0≤R) (hb : 0≤B) (e : amount R k ≤ amount B j)
    (a : (probes ι H m N h S ht hr i).good k U)
    (d : ∀ u ∈ U, InSpace D (data u)) :
    (probes ι H m N h D ht hb i).good j U := by
  intro u hu v hv
  exact ⟨d u hu,d v hv,(Label.mono ht e (a u hu v hv)).size⟩

def top (b : Layer ι H m) (z : b.space) := (inject b z).jet (m+1)

lemma top_cube (b : Layer ι H m) (z : b.space) :
    Cube (Stage.topRadius H m) (top b z) := Stage.Last.cube (kernel b z)

lemma top_mul (b : Layer ι H m) (z w : b.space) : top b (z*w) = top b z + top b w := by
  unfold top;rw [map_mul,Stage.mul_jet,(top_product H.property (inject b z).valid
    (inject b w).valid (inject_last b z)).1,Pi.add_apply]

def entries (b : Layer ι H m) (z : b.space) :
    Frequencies.Family ι (Stage.topRadius H m) := fun i => (b.coord i z).toAdd

lemma entries_collect (b : Layer ι H m) (z : b.space) :
    Frequencies.collect (entries b z) = top b z := by
  have e : entries b z = ((Stage.Last.split ι H m) (kernel b z)).toAdd :=
    funext (coordinate_eq b z)
  have a := Stage.Last.split_back (H:=H) (n:=m) (entries b z)
  rw [e] at a
  rw [e,←a]
  change ((Stage.Last.split ι H m).symm (Stage.Last.split ι H m (kernel b z))).val.jet (m+1) = _
  rw [MulEquiv.symm_apply_apply];rfl

lemma data_eq (b : Layer ι H m) (z : b.space) (i : Key ι H m) :
    data (b.coord i z) = Frequencies.isolate i (top b z) := by
  rw [data,coordinate_eq]
  rfl

end HaefligerThurston.Fourier.Center
