import FourierCenterSupport
/-!
# Uniform probes including dormant clock levels

When a level is outside the active chart, every tuple remains subject
to the translation symmetry test. The additive and renaming rules
continue to hold for unbounded clouds at such a level.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N k j r l : ℕ}
  {t h R B : ℝ} {S : Set (Space ι)}

def unrestricted (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ)
    (S : Set (Space ι)) : Probes (Piece ι H m) :=
  fun i => pairCluster (fun _ (x y : Piece ι H m i) => InSpace S (data x) ∧ InSpace S (data y))
    (fun _ => ⟨InSpace.zero _,InSpace.zero _⟩)
    (fun _ a => a) (fun a b => ⟨a.1.add b.1,a.2.add b.2⟩)

lemma unrestricted_write (b : Layer ι H m) (hb : b.Valid j) {U : Set b.space}
    (u : ∀ z ∈ U, InSpace S (top b z)) (k : ℕ) :
    ∃ V, (b.test (unrestricted ι H m S)).cloud.good k V ∧ U ⊆ V := by
  apply hb.write
  intro i
  have e (z) (hz : z ∈ U) : InSpace S (data (b.coord i z)) := by
    rw [data_eq]
    exact fun v h => Frequencies.isolate_inv i (top_cube b _).toRegular (u _ hz v h)
  refine ⟨b.coord i '' U,?_,fun z hz => ⟨_,hz,rfl⟩⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨e _ hx,e _ hy⟩

lemma unrestricted_read (b : Layer ι H m) (hb : b.Valid j) {U : Set b.space}
    (u : (b.test (unrestricted ι H m S)).cloud.good k U) :
    ∀ z ∈ U, InSpace S (top b z) := by
  intro z hz v hv
  rw [←entries_collect]
  apply Frequencies.collect_shift
  intro i
  obtain ⟨W,hW,e⟩ := hb.read _ _ _ u i
  exact (hW _ (e _ hz) _ (e _ hz)).1 v hv

omit [DecidableEq ι] in
lemma widen_cut {g : (ι → ℤ) → ℂ} {a : ℕ} {x y : ℝ} (ht : 0≤t) (e : R≤B) (d : x≤y)
    (u : Witness.Cut t H.val x R N a g) : Witness.Cut t H.val y B N a g := by
  have h := Witness.Cut.enlarge ht e u
  exact ⟨h.1,fun k hk => h.2.1 k
    ((mul_le_mul_of_nonneg_left d (Nat.cast_nonneg a)).trans_lt hk),h.2.2⟩

omit [DecidableEq ι] in
lemma widen_label {F G : Torus.Field ι} {a : ℕ} {x y : ℝ} (ht : 0≤t)
    (e : R≤B) (d : x≤y) (u : Label N a t H.val x R S F G) :
    Label N a t H.val y B S F G :=
  ⟨u.left,u.right,fun i => widen_cut ht e d (u.size.1 i),
    fun i => widen_cut ht e d (u.size.2.1 i),
    fun i k => (u.size.2.2 i k).trans (mul_le_mul_of_nonneg_left e ht)⟩

namespace Plan
variable (s : Schedule ι H N)

open Classical in
def choice (m k : ℕ) (hr : 0≤R) : Probes (Piece ι H m) :=
  if s.Live k then probes ι H m (N+2) (s.rad k) s.sym s.pos.le hr
  else unrestricted ι H m s.sym

lemma on (m : ℕ) (hr : 0≤R) (u : s.Live k) :
    choice s m k hr = probes ι H m (N+2) (s.rad k) s.sym s.pos.le hr := ite_eq_left u

lemma off (m : ℕ) (hr : 0≤R) (u : ¬ s.Live k) :
    choice s m k hr = unrestricted ι H m s.sym := ite_eq_right u

lemma sym (hr : 0≤R) {i : Key ι H m} {U : Set (Piece ι H m i)}
    (u : (choice s m k hr i).good r U) : ∀ z ∈ U, InSpace s.sym (data z) := by
  intro z hz
  by_cases e : s.Live k
  · rw [on s m hr e] at u
    exact (u _ hz _ hz).left
  · rw [off s m hr e] at u
    exact (u _ hz _ hz).1

lemma change (hr : 0≤R) (hb : 0≤B) (e : k≤j)
    (v : amount R r ≤ amount B l) {i : Key ι H m} {U : Set (Piece ι H m i)}
    (u : (choice s m k hr i).good r U) : (choice s m j hb i).good l U := by
  by_cases a : s.Live j
  · rw [on s m hb a]
    rw [on s m hr (s.live_mono e a)] at u
    exact fun _ hx _ hy => widen_label s.pos.le v (s.rad_mono e) (u _ hx _ hy)
  · rw [off s m hb a]
    exact fun z hz w hw => ⟨sym s hr u z hz,sym s hr u w hw⟩

lemma rename (b : Layer ι H m) (v : b.Valid n) (hr : 0≤R) (hb : 0≤B) (e : k≤j)
    (d : amount R r ≤ amount B l) {i : b.index}
    (u : (b.test (choice s m k hr)).label r i) :
    (b.test (choice s m j hb)).label l i :=
  v.rename _ _ _ _ i u (fun _ _ U hU => ⟨U,change s hr hb e d hU,Set.Subset.rfl⟩)

lemma read_support (b : Layer ι H m) (v : b.Valid n) (hr : 0≤R) {U : Set b.space}
    (u : (b.test (choice s m k hr)).cloud.good r U) :
    ∀ z ∈ U, InSpace s.sym (top b z) := by
  intro z hz w hw
  rw [←entries_collect]
  apply Frequencies.collect_shift
  intro i
  obtain ⟨W,hW,e⟩ := v.read _ _ _ u i
  exact sym s hr hW _ (e z hz) w hw

end Plan
end HaefligerThurston.Fourier.Center
