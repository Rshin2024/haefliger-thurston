import Family.AGram
import Family.AKey
import Family.AChange
import Family.AFlat
import Family.AProjection

/-! Both colors are read in the closed span of the first family.
Their scalar coordinates use the common Gram matrix of the half-densities. -/
noncomputable section
namespace HTFamily.A
variable {d : ℕ} {Z : Weight d} {T : Fin 2 → Maps d → Probe d}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Frame (Z : Weight d) (T : Fin 2 → Maps d → Probe d)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  p : Key d → H
  v : Fin 2 → Probe d → H
  mem : ∀ i U, v i U ∈ cyc p
  coeff : ∀ i {U}, good U → ∀ k, inner ℝ (v i U) (p k) = tdot U (read T i k)
  gram : ∀ k l, inner ℝ (p k) (p l) = sdot (scan Z k) (scan Z l)

variable [CompleteSpace H]

theorem frame_exists (R : Realization d H) (h : Waves Z T) :
    Nonempty (Frame Z T H) := by
  let r : Fin 2 → Key d → H := fun i k => R.z (read T i k)
  have gram (i j : Fin 2) (k l : Key d) :
      inner ℝ (r i k) (r j l) = if i = j then sdot (scan Z k) (scan Z l) else 0 :=
    (R.inner (read_good h i k) (read_good h j l)).trans (tdot_gram h i j k l)
  have ex (i : Fin 2) (U : Probe d) : ∃ y : H, y ∈ cyc (r 0) ∧
      ∀ k, inner ℝ y (r 0 k) = inner ℝ (R.z U) (r i k) := by
    by_cases hi : 0 = i
    · subst i
      exact represent_self (r 0) (R.z U)
    exact represent (r 0) (r i)
      (fun j k => by simp only [gram, ite_true])
      (fun j k => by simp only [gram, hi, ite_false]) (R.z U)
  choose v hv hp using ex
  refine ⟨⟨r 0, v, hv, ?_, fun k l => by simp only [gram, ite_true]⟩⟩
  intro i U hU k
  exact (hp i U k).trans (R.inner hU (read_good h i k))

namespace Frame
variable (F : Frame Z T H) {U V : Probe d}

lemma add (h : Waves Z T) (i : Fin 2) (hU : good U) (hV : good V) :
    F.v i (U+V) = F.v i U + F.v i V := by
  apply cyc_ext F.p (F.mem _ _) ((cyc F.p).add_mem (F.mem _ _) (F.mem _ _))
  intro k
  rw [inner_add_left, F.coeff i (hU.add hV), F.coeff i hU, F.coeff i hV,
    tdot_add hU hV (read_good h i k)]

lemma kill (h : Waves Z T) (i : Fin 2) (hU : good U) (hf : flat U) :
    F.v i U = 0 := by
  apply cyc_ext F.p (F.mem _ _) ((cyc F.p).zero_mem)
  intro k
  rw [F.coeff i hU, tdot_flat h hU hf, inner_zero_left]

lemma same (h : Waves Z T) (i : Fin 2) (hU : good U) (hV : good V)
    (hf : flat (U - V)) : F.v i U = F.v i V := by
  have ha := F.add h i (hU.sub hV) hV
  rwa [sub_add_cancel, F.kill h i (hU.sub hV) hf, zero_add] at ha

variable [NeZero d]

lemma at_principal (h : Waves Z T) (i j : Fin 2) :
    F.v i (T j 1) = if j = i then F.p (principal d) else 0 := by
  rw [← read_principal T j]
  apply cyc_ext F.p (F.mem _ _)
  · split
    · apply cyc_gen
    · exact (cyc F.p).zero_mem
  intro k
  rw [F.coeff i (read_good h j (principal d)), tdot_gram h]
  split
  · rw [F.gram]
  · rw [inner_zero_left]

omit [CompleteSpace H] in
lemma positive (h : Waves Z T) :
    0 < inner ℝ (F.p (principal d)) (F.p (principal d)) := by
  have he : scan Z (principal d) = Z := by
    change (1 : Weight d) * half 1 Z = Z
    rw [one_mul, half_one]
  rw [F.gram, he]
  exact sdot_pos h

omit [CompleteSpace H] in
lemma move_gram {b : Maps d} (hb : uniformD b) (k l : Key d) :
    inner ℝ (F.p (move hb k)) (F.p (move hb l)) = inner ℝ (F.p k) (F.p l) := by
  have he (j : Key d) : scan Z (move hb j) = half b⁻¹ (scan Z j) := by
    change shift b j.w * half (j.a*b⁻¹) Z = half b⁻¹ (j.w * half j.a Z)
    rw [← half_mul j.actor hb.inv]
    funext n x
    simp only [half, shift, Pi.mul_apply, Pi.inv_apply, mul_left_comm]
  rw [F.gram, F.gram, he k, he l, sdot_half hb.inv]

end Frame
end HTFamily.A
