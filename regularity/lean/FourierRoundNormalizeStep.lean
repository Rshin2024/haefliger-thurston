import FourierRoundPacket
import PairedPermitted
/-!
# Normalizing both parts of a paired change of basis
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

open Wall.Tuples.Paired Real
variable {d q M : ℕ} {f o : Bool} {t : Bootstrap.Parameters} {T : Bootstrap.Tower t}
    {b : Col I (Actual ι)}

structure Pair (T : Bootstrap.Tower t) (m : ℕ)
    (E : Extension X l) (F : Set I) (F' : Set (I × J)) (d M : ℕ)
    (x : Col I (Actual ι)) (w : Col (I × J) (Actual ι)) (b : Col I (Actual ι)) : Prop where
  cycle : classes (E.matrix.d w) = 0
  relation : classes (E.compare w)-classes x=classes (X.d b)
  new : Packet T m F' (ht h l) d d true M w
  link : Packet T m F h d (d+1) false M b

variable [DecidableEq ι] {z : Mix.Profile} {ok : T.Ready m} {θ : ℝ} {e : t.ε≤θ}
    {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}

lemma fine_paths (v : Mix.Permit (schedule n ok e ∅) U z P D p) :
    WalkFine v.guard.scale := v.guard.fine_path

omit [DecidableEq ι] in
lemma permission {R : Scale (Actual ι)} {N : Net (Actual ι)}
    (h : Initial.Accepted R N) (F : Set I) : Permitted (N.paint F) R (tags F) :=
  ⟨fun _ e => e,fun _ e => (h _ e).1,fun _ e => (h _ e).2⟩

theorem normalize_step (u : Mix.Output ok e (Mix.carry t) v₀)
    {E : Extension X l}
    (v : classes (E.matrix.d w) = 0)
    (r : classes (E.compare w)-classes x=classes (X.d b))
    (y : Terms (v₀.guard.scale.slot (Scale.joint (tags F) V) (ht h l)
      (fun _ => true) k false d) M w)
    (b₀ : Terms (v₀.guard.scale.slot (tags F) h (fun _ => false) k false (d+1)) M b)
    (e₁ : w ∈ Wall.low (Normal (Actual ι)) (ht h l) d)
    (e₂ : b ∈ Wall.low (Normal (Actual ι)) h d)
    (hp : d≤p) (hl : k+p*jump p≤D) (hd : k+2≤D) :
    Pair T m E F (retain F h l V p D) d M x
      (normalizer _ _ w) (normalizer _ _ b) := by
  refine ⟨normal_cycle _ v,normal_link (compare_right E) X r,?_,?_⟩
  · exact normalize u y e₁ le_rfl hd (fun _ v a => kept_of (v.trans_le hp) a hl)
  · exact normalize u b₀ e₂ (Nat.le_succ _) hd (fun _ _ a => a)

omit [DecidableEq ι] in
lemma Pair.trim {E : Extension X l} {F' F'' : Set (I × J)}
    (v : Pair T m E F F' d M x w b) (e : ↑(Round.support w) ⊆ F'') :
    Pair T m E F F'' d M x w b :=
  ⟨v.cycle,v.relation,v.new.trim e,v.link⟩

end HaefligerThurston.Fourier.Tower.Round
