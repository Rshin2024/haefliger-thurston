import ThinInternalControl

/-!
# The parallel-copy homomorphisms on the actual fixed-rate germs
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter

variable {I D P E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : Weight I} {w : Witness a}

lemma act_inj : Function.Injective (act (E:=E)) :=
  fun _ _ h => Subtype.ext (Equiv.ext (congrFun h))

def agent (u : tails b D P) := Function.surjInv (project_surjective b D P) u

lemma agent_eq (u : tails b D P) : project b (agent u) = u := Function.surjInv_eq _ _

def row (u : fixed w D P) := (fixed_out u).choose

lemma row_over (u : fixed w D P) : Over w (row u) :=
  (fixed_out u).choose_spec.choose

lemma row_eq (u : fixed w D P) : germ (row u) = u.val :=
  congrArg Subtype.val (fixed_out u).choose_spec.choose_spec

lemma row_mul (u v : fixed w D P) : row (u*v) =ᶠ[cofinite] row u * row v := by
  rw [← germ_eq,map_mul,row_eq,row_eq,row_eq]
  rfl

lemma row_at {x : I → Diff (D × P)} (hx : Over w x) :
    row (atRate hx) =ᶠ[cofinite] x := germ_eq.mp (row_eq _)

lemma fixed_ext {u v : fixed w D P} (h : ∀ᶠ i in cofinite, act (row u i) = act (row v i)) :
    u = v := by
  apply Subtype.ext
  rw [← row_eq,← row_eq, germ_eq]
  exact h.mono (fun _ hi => act_inj hi)

namespace Track

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]
  (T : Track a b D) {s t r : I → Finset ℕ}

def assemble (hs : T.Valid s) (x : tails b D P) :=
  atRate (T.realize_copies hs (agent x)).choose_spec.1

theorem assemble_apply (hs : T.Valid s) (x : arrays b D P) :
    ∀ᶠ i in cofinite, act (row (T.assemble hs (project b x)) i) = T.paste i (s i) (x.val i) := by
  let h := T.realize_copies hs (agent (project b x))
  have he := project_eq.mp (agent_eq (project b x))
  filter_upwards [row_at h.choose_spec.1,h.choose_spec.2,he] with i hi hj hk
  change act (row (atRate h.choose_spec.1) i) = _
  rw [hi,hj,hk]

lemma assemble_mul (hs : T.Valid s) (x y : tails b D P) :
    T.assemble hs (x*y) = T.assemble hs x * T.assemble hs y := by
  obtain ⟨x,rfl⟩ := project_surjective b D P x
  obtain ⟨y,rfl⟩ := project_surjective b D P y
  rw [← map_mul]
  apply fixed_ext
  filter_upwards [T.assemble_apply hs (x*y),T.assemble_apply hs x,T.assemble_apply hs y,
    row_mul (T.assemble hs (project b x)) (T.assemble hs (project b y)),
    T.fits x,T.fits y] with i h h₁ h₂ he hx hy
  rw [he,Pi.mul_apply,acts,h₁,h₂,h]
  exact funext (T.paste_after hx hy _)

def copies (hs : T.Valid s) : tails b D P →* fixed T.collar D P where
  toFun := T.assemble hs
  map_one' := by
    have h := T.assemble_mul (P:=P) hs 1 1
    rw [one_mul] at h
    exact (mul_right_cancel (h.symm.trans (one_mul _).symm))
  map_mul' := T.assemble_mul hs

theorem copies_apply (hs : T.Valid s) (x : arrays b D P) :
    ∀ᶠ i in cofinite, act (row (T.copies hs (project b x)) i) = T.paste i (s i) (x.val i) :=
  T.assemble_apply hs x

theorem copies_split (hr : T.Valid r) (hs : T.Valid s) (ht : T.Valid t)
    (h : ∀ i, r i = s i ∪ t i) (hd : ∀ i, Disjoint (s i) (t i)) (x : tails b D P) :
    T.copies hr x = T.copies hs x * T.copies ht x := by
  obtain ⟨x,rfl⟩ := project_surjective b D P x
  apply fixed_ext
  filter_upwards [T.copies_apply hr x,T.copies_apply hs x,T.copies_apply ht x,T.fits x,
    row_mul (T.copies hs (project b x)) (T.copies ht (project b x))] with i hi hj hk hx he
  rw [he,Pi.mul_apply,acts,hi,hj,hk,h]
  exact funext (T.paste_split hx (hd i))

end Track
end HaefligerThurston.ThinArray.Internal
