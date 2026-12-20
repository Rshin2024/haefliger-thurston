import Range.RAggData
import Range.RMesh
import TransportCore.PlaceComplexVector
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Sum the local operators over a single dyadic subdivision in ambient
barycentric coordinates. The common mesh commutes with every original flag face. -/
noncomputable section
namespace HTRange.R.WordEval
open FiniteOrderTools FiniteOrderTools.AffinePlot
open Placement.Linear Refinement Refinement.Tuples

variable {p B h k m N : ℕ} {ρ : ℝ} {S : System p B}

private def Fits (p : ℕ) (ρ : ℝ) (N : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ p → (h : ℝ) * (1/2)^N ≤ ρ

private theorem depth_exists (p : ℕ) (hρ : 0 < ρ) : ∃ N, Fits p ρ N := by
  have hp : 0 < (p : ℝ) + 1 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hρ hp)
    (by norm_num : (1 : ℝ)/2 < 1)
  refine ⟨N, fun h hh => ?_⟩
  have he : (h : ℝ) ≤ (p : ℝ) + 1 :=
    (Nat.cast_le.mpr hh).trans (le_add_of_nonneg_right zero_le_one)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans ((lt_div_iff₀ hp).mp hN).le

private theorem vectors (α : Flag p B h) (hh : h ≤ p) (hN : Fits p ρ N) :
    mesh α N ∈ words (fun l => ∃ v : Fin (h+1) → Point (p+1),
      Supported α v ∧ Narrow ρ v ∧ l = List.ofFn v) := by
  apply map_words (f := AddMonoidHom.id _) _ (mesh_words α N)
  rintro l ⟨hlen, hmask, hdist⟩
  obtain ⟨v, rfl⟩ := Stairs.vector_of_length l hlen
  have mem (i : Fin (h+1)) : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i, rfl⟩
  exact word_mem ⟨v, fun i => hmask (v i) (mem i),
    fun i j => (hdist _ (mem i) _ (mem j)).trans (hN h hh), rfl⟩

private theorem on_vectors {A : Type} [AddCommGroup A]
    (α : Flag p B h) (hh : h ≤ p) (hN : Fits p ρ N)
    (f g : Raw (Point (p+1)) →+ A)
    (e : ∀ v : Fin (h+1) → Point (p+1), Supported α v → Narrow ρ v →
      f (word (List.ofFn v)) = g (word (List.ofFn v))) :
    f (mesh α N) = g (mesh α N) := by
  apply eq_of_span _ (vectors α hh hN)
  rintro _ ⟨_, ⟨v, hv, ht, rfl⟩, rfl⟩
  exact e v hv ht

variable (W : WordEval S ρ)

private def raw (α : Flag p B h) : Raw (Point (p+1)) →+ ((S.D α.first).A →+ S.Y.A) :=
  draw (fun _ v => W.eval α v)

private def atInput (α : Flag p B h) (x : (S.D α.first).A) :
    Raw (Point (p+1)) →+ S.Y.A := (AddMonoidHom.eval x).comp (W.raw α)

private theorem at_vector (α : Flag p B h) (x : (S.D α.first).A)
    (v : Fin (k+1) → Point (p+1)) :
    W.atInput α x (word (List.ofFn v)) = W.eval α v x := by
  rw [atInput, AddMonoidHom.comp_apply, raw, draw_vector]
  rfl

private def total (N : ℕ) (α : Flag p B h) : (S.D α.first).A →+ S.Y.A :=
  W.raw α (mesh α N)

private theorem total_point (α : Flag p B 0) :
    W.total N α = W.eval α (fun _ : Fin 1 => corner (α.dim 0)) := by
  rw [total, raw, mesh_singleton]
  have eq : [corner (α.dim 0)] =
      List.ofFn (fun _ : Fin 1 => corner (α.dim 0)) := by simp [List.ofFn_succ]
  rw [eq, draw_vector]

private theorem total_grade (α : Flag p B h) (hh : h ≤ p) (hN : Fits p ρ N)
    {x : (S.D α.first).A} (hx : x ∈ (S.D α.first).grade m) :
    W.total N α x ∈ S.Y.grade (m+h) := by
  change W.atInput α x (mesh α N) ∈ _
  apply map_words _ (vectors α hh hN)
  rintro _ ⟨v, hv, ht, rfl⟩
  rw [at_vector]
  exact W.grade α v hh hh hv ht hx

private theorem total_mixed (α : Flag p B h) (hp : m+h ≤ p) (hN : Fits p ρ N)
    {x : (S.D α.first).A} (hx : x ∈ (S.D α.first).grade m)
    (hm : x ∈ S.mixed α.first) : W.total N α x = 0 := by
  have hh : h ≤ p := by omega
  apply on_vectors α hh hN (W.atInput α x) 0
  intro v hv ht
  rw [at_vector, AddMonoidHom.zero_apply]
  exact W.mixed α v hh hh hv ht hp hx hm

private theorem total_face (α : Flag p B (h+1)) (hh : h+1 ≤ p)
    (hN : Fits p ρ N) (j : Fin (h+2))
    {x : (S.D α.first).A} (hx : x ∈ (S.D α.first).grade m) :
    W.atInput α x (mesh (α.face j) N) =
      W.total N (α.face j) ((S.push (α.front j)).linear x) := by
  have hk : h ≤ p := by omega
  apply on_vectors (α.face j) hk hN (W.atInput α x)
    (W.atInput (α.face j) ((S.push (α.front j)).linear x))
  intro v hv ht
  rw [at_vector, at_vector]
  exact W.natural α j v hh hk hv ht hx

private theorem total_d (α : Flag p B (h+1)) (hh : h+1 ≤ p) (hN : Fits p ρ N)
    {x : (S.D α.first).A} (hx : x ∈ (S.D α.first).grade m) :
    S.Y.d (W.total N α x) =
      (∑ j : Fin (h+2), (-1:ℤ)^j.val • W.total N (α.face j) ((S.push (α.front j)).linear x)) +
      (-1:ℤ)^(h+1) • W.total N α ((S.D α.first).d x) := by
  have hd : S.Y.d (W.atInput α x (mesh α N)) =
      W.atInput α x (boundary _ (mesh α N)) +
      (-1:ℤ)^(h+1) • W.atInput α ((S.D α.first).d x) (mesh α N) := by
    apply on_vectors α hh hN (S.Y.d.comp (W.atInput α x))
      ((W.atInput α x).comp (boundary _) +
        (-1:ℤ)^(h+1) • W.atInput α ((S.D α.first).d x))
    intro v hv ht
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      at_vector, boundary_word, Stairs.vector_faces, map_sum, map_zsmul]
    exact W.succ_d α v hh hh hv ht hx
  rw [mesh_boundary, map_sum] at hd
  refine hd.trans (congrArg (· + _) ?_)
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, W.total_face α hh hN j hx]

theorem corner_supported (α : Flag p B 0) :
    Supported α (fun _ : Fin 1 => corner (α.dim 0)) := by
  intro _ i hi
  refine ⟨0, ?_⟩
  by_contra hn
  exact hi (by simp [Ne.symm hn])

/-- Use one subdivision depth for every flag, including its faces. -/
def aggregate (W : WordEval S ρ) (hρ : 0 < ρ) : Descent S where
  U := W.total (depth_exists p hρ).choose
  grade α _ hm hb hx := W.total_grade α (by omega) (depth_exists p hρ).choose_spec hx
  d_point α _ _ _ hx := by
    rw [W.total_point]
    exact W.zero_d α _ (Nat.zero_le _) (corner_supported α) (Narrow.one _ hρ.le) hx
  d_flag α _ hm hb hx := W.total_d α (by omega) (depth_exists p hρ).choose_spec hx
  vanish α _ _ hb hx hm := W.total_mixed α hb (depth_exists p hρ).choose_spec hx hm

/-- The zero-dimensional operator is exactly evaluation at the given corner. -/
theorem aggregate_point (hρ : 0 < ρ) (α : Flag p B 0) :
    (W.aggregate hρ).U α = W.eval α (fun _ : Fin 1 => corner (α.dim 0)) :=
  W.total_point α

end HTRange.R.WordEval
