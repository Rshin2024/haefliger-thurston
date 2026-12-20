import Orbit.MQuiet
import Orbit.MTransfer
import Orbit.AHead

/-! # Isolating one nonzero coefficient by a test in a vacant slot -/
noncomputable section
namespace HTOrbit.M
variable {d : Shape}

def Obstructs (d : Shape) (P : (Fin d.p → Maps d) → Prop) : Prop :=
  ∀ {l k : ℕ} {z : Fin l → ℤ} {w : Fin k → ℤ} {F : Fin l → Fin d.p → Maps d}
    (i : Fin l), z i ≠ 0 → ∀ {f : Fin d.p → Maps d},
    (∀ j t, uniformD (F j t)) → (∀ t, uniformD (f t)) →
    (∀ a b, a ≠ b → ∀ n x, F i a n x = x ∨ F i b n x = x) →
    (∀ t, flat (forms (F i t) - forms (f t))) → P f →
    (∀ j, j ≠ i → ∀ t, flat (forms (F j t))) →
    ArrFills (d:=d) (∑ j, z j • torus (F j)) k w → False

def Stable (d : Shape) (P : (Fin d.p → Maps d) → Prop) : Prop :=
  ∀ {f : Fin d.p → Maps d}, P f → ∀ {φ : ℕ → ℕ}, StrictMono φ → P (fun i => f i ∘ φ)

variable {δ : ℝ} (Z : Batch d δ) {l k : ℕ} {z : Fin l → ℤ} {i : Fin l}
  {N : ℕ} {a : Fin l → Code} {c : Fin l → ℕ → Code}

theorem isolate {P : (Fin d.p → Maps d) → Prop}
    (exp : ∀ s, P (fun b => (Z.A b).f s)) (st : Stable d P) (det : Obstructs d P)
    (hi : z i ≠ 0) (ht : Tracks (a i) N (c i))
    (hq : ∀ j, j ≠ i → Quiet (a j) N (c j))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : Fin k → ℤ} {C : ℕ}
    (he : ∀ n, Fills (d:=d)
      (∑ j, z j • torus (fun t => (Z.A t).patch (c j (φ n)))) k w C) : False := by
  let F : Fin l → Fin d.p → Maps d := fun j t n => (Z.A t).patch (c j n)
  obtain ⟨ψ,hψ,hfill⟩ := transfer (d:=d) (F:=fun j t => F j t ∘ φ) he
  let η := φ ∘ ψ
  have hη : StrictMono η := hφ.comp hψ
  refine det (F:=fun j t => F j t ∘ η) (w:=w) i hi (f:=fun t => (Z.A t).f N ∘ η)
    (fun j t => uniform_sub ((Z.A t).uniform_patch (c j)) η)
    (fun t => uniform_sub ((Z.A t).uniform N) η)
    (fun u v huv n x => Z.separated (c i (η n)) u v huv x) ?_ (st (exp N) hη) ?_ hfill
  · intro t
    obtain ⟨_,_,_,h⟩ := (Z.A t).split ht
    exact (head_sub h hη).flat_sub
  intro j hj t
  obtain ⟨_,_,_,h⟩ := quiet_head (Z.A t) (hq j hj)
  exact (head_sub h hη).flat

end HTOrbit.M
