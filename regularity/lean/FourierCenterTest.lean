import FourierCenterProbes
/-!
# Passing to and from the balanced central tensor test

A test controls the original top Fourier coefficients, and conversely
a controlled set of coefficients can be admitted by the block test.
The width of the cube enters only on converting coefficients back to
a supremum norm in the upper group.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {m N k j : ℕ}
  {t h R B : ℝ} {S : Set (Space ι)}
  (b : Layer ι H m)

def NearTop (N : ℕ) (t h R : ℝ) (S : Set (Space ι)) (z w : b.space) :=
  Label N (m+1) t H.val h R S (top b z) (top b w)

def Vertex (N : ℕ) (t h R : ℝ) (S : Set (Space ι)) (x y : F ι H m) :=
  supported S x ∧ supported S y ∧ Stage.PairBound N t h R x y

lemma from_entry {z w : b.space} (ht : 0<t) (hr : 0≤R)
    (u : ∀ i : Key ι H m, Label N (m+1) t H.val h R S
      (data (b.coord i z)) (data (b.coord i w))) :
    NearTop b N t h R S z w := by
  have hz (v : Space ι) (hv : v ∈ S) :=
    Frequencies.collect_shift (entries b z) (v:=v) (fun i => (u i).left v hv)
  have hw (v : Space ι) (hv : v ∈ S) :=
    Frequencies.collect_shift (entries b w) (v:=v) (fun i => (u i).right v hv)
  rw [NearTop,←entries_collect,←entries_collect]
  exact ⟨hz,hw,Stage.Last.independent ht hr _ _ (fun i => (u i).size)⟩

lemma to_entry {z w : b.space} (ht : 0≤t) (hr : 0≤R)
    (u : NearTop b N t h R S z w) (i : Key ι H m) :
    Label N (m+1) t H.val h R S (data (b.coord i z)) (data (b.coord i w)) := by
  rw [data_eq,data_eq]
  refine ⟨fun v hv => Frequencies.isolate_inv i (top_cube b z).toRegular (u.left v hv),
    fun v hv => Frequencies.isolate_inv i (top_cube b w).toRegular (u.right v hv),
    fun l => Frequencies.isolate_cut ht hr i l (u.size.1 l),
    fun l => Frequencies.isolate_cut ht hr i l (u.size.2.1 l),fun l a => ?_⟩
  rw [Frequencies.isolate_modes,Frequencies.isolate_modes]
  split
  · exact u.size.2.2 l a
  · rw [sub_self,norm_zero];exact mul_nonneg ht hr

lemma projected_iff (ht : 0<t) (hr : 0≤R) {U : Set b.space} :
    b.projected (probes ι H m N h S ht.le hr) k U ↔
      ∀ z ∈ U, ∀ w ∈ U, NearTop b N t h (amount R k) S z w := by
  constructor
  · intro u z hz w hw
    apply from_entry b ht (amount_nn hr k)
    intro i
    obtain ⟨V,hV,e⟩ := u i
    exact hV _ (e z hz) _ (e w hw)
  · intro u i
    refine ⟨b.coord i '' U,?_,fun z hz => ⟨z,hz,rfl⟩⟩
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    exact to_entry b ht.le (amount_nn hr k) (u _ hz _ hw) i

lemma write (hb : b.Valid j) (ht : 0<t) (hr : 0≤R) {U : Set b.space}
    (u : ∀ z ∈ U, ∀ w ∈ U, NearTop b N t h (amount R k) S z w) :
    ∃ V, (b.test (probes ι H m N h S ht.le hr)).cloud.good k V ∧ U ⊆ V :=
  hb.write _ _ _ ((projected_iff b ht hr).mpr u)

lemma read (hb : b.Valid j) (ht : 0<t) (hr : 0≤R) {U : Set b.space}
    (u : (b.test (probes ι H m N h S ht.le hr)).cloud.good k U) :
    ∀ z ∈ U, ∀ w ∈ U, NearTop b N t h (amount R k) S z w :=
  (projected_iff b ht hr).mp (hb.read _ _ _ u)

lemma support_iff (z : b.space) : supported S (inject b z) ↔ InSpace S (top b z) := by
  constructor
  · exact fun h v hv => h v hv (m+1) (mem_Ico.mpr (by omega))
  · intro h v hv a ha
    by_cases e : a=m+1
    · subst a;exact h v hv
    · rw [inject_apply,Stage.Last.off _ a e];exact fun _ => rfl

lemma inject_vertex {z w : b.space} (ht : 0<t) (hr : 0≤R)
    (u : NearTop b N t h R S z w) :
    Vertex N t h (loss ι (Stage.topRadius H m)*R) S (inject b z) (inject b w) :=
  ⟨(support_iff b z).mpr u.left,(support_iff b w).mpr u.right,
    Stage.Last.recover (x:=kernel b z) (y:=kernel b w) ht hr u.size⟩

lemma read_vertex (hb : b.Valid j) (ht : 0<t) (hr : 0≤R) {U : Set b.space}
    (u : (b.test (probes ι H m N h S ht.le hr)).cloud.good k U) :
    ∀ z ∈ U, ∀ w ∈ U,
      Vertex N t h (loss ι (Stage.topRadius H m)*amount R k) S (inject b z) (inject b w) :=
  fun _ hz _ hw => inject_vertex b ht (amount_nn hr k) (read b hb ht hr u _ hz _ hw)

end HaefligerThurston.Fourier.Center
