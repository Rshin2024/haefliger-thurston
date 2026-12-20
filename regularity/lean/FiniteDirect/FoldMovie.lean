import FiniteDirect.Order
import FiniteDirect.FoldGraph
import FiniteDirect.StripPrism

/-! The graph deformation gives a signed prism on each finite family.
Only the terms used in the chain have to satisfy the transversality bound. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open Plaque Filter FiniteOrderTools Strip
open scoped ContDiff Topology Classical

variable {N k m j n : ℕ} {r : Fin n} {lo hi ε : ℝ} {R : Region n}

lemma Tracks.cancel {u : Germ R m} {v : Germ R k} {w : Germ R j}
    {F : Spot n m → Spot n k} {G : Spot n k → Spot n j}
    (h : Tracks u w (G ∘ F)) (g : Tracks v w G)
    (hf : Continuous F) (hk : ∀ z, z.2 ∈ R.K → (F z).2 ∈ R.K) : Tracks u v F := by
  intro p hp
  have hc : Continuous (fun q : Spot n m × Spot n m => (F q.1,F q.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  exact ((h p hp).and ((hc.tendsto (p,p)).eventually (g _ (hk p hp)))).mono
    fun _ e => e.1.trans e.2.symm

variable (W : Walls N r lo hi) (S : Stair N ε)

def Live (u : Germ R k) : Prop :=
  ∀ {m}, ∀ v : Mark m k, ∃ w : Germ R m, Tracks w u (prism W S v).total

def run (u : Germ R k) (v : Mark m k) : Germ R m :=
  if h : ∃ w : Germ R m, Tracks w u (prism W S v).total then h.choose else zero R m

lemma run_of {u : Germ R k} {v : Mark m k} {w : Germ R m}
    (h : Tracks w u (prism W S v).total) : run W S u v = w := by
  have e : ∃ t : Germ R m, Tracks t u (prism W S v).total := ⟨w,h⟩
  rw [run,dite_eq_left e]
  exact e.choose_spec.unique h

lemma run_tracks {u : Germ R k} (h : Live W S u) (v : Mark m k) :
    Tracks (run W S u v) u (prism W S v).total := by
  obtain ⟨w,hw⟩ := h v
  rw [run_of W S hw]
  exact hw

def movie (R : Region n) : Movie (obj R) (obj R) where
  ok := Live W S
  run := run W S
  face h i v := by
    symm
    apply run_of W S
    rw [← prism_comp]
    exact (tracks_pull i.succAbove _).comp (run_tracks W S h v) (post_cont _) fun _ e => e
  side h i v := by
    apply run_of W S
    have hw := run_tracks W S h (sideMap i ∘ v)
    rw [prism_side] at hw
    exact hw.cancel (tracks_pull _ _) (prism W S v).continuous fun _ e => e

lemma movie_start (u : Germ R k) : (movie W S R).endpoint false u = u := by
  change run W S u (constant k false) = u
  apply run_of W S
  rw [prism_false]
  exact Tracks.refl _

theorem common (hK : IsCompact R.K) (s : Finset (Germ R k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ s, ∀ p : Spot n k, p.2 ∈ R.K → ∀ L : Tilt n k,
      ‖L‖ < δ → Ready (rep u) p L := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨δ,hδ,hd⟩ := ih
    obtain ⟨η,hη,he⟩ := ready_radius hK (valid u)
    refine ⟨min δ η,lt_min hδ hη,fun v hv p hp L hl => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl|g
    · exact he p hp L (lt_min_iff.mp hl).2
    exact hd v g p hp L (lt_min_iff.mp hl).1

theorem exists_movie (hK : IsCompact R.K) (hB : R.B ⊆ R.K)
    (s : Finset (Germ R k)) :
    ∃ (ε : ℝ) (S : Stair N ε), ∀ u ∈ s, Live W S u := by
  obtain ⟨δ,hδ,hd⟩ := common hK s
  obtain ⟨C,hC,hb⟩ := W.bound hK
  let η := δ / (4*C)
  have hη : 0 < η := div_pos hδ (by positivity)
  have hη' : C * (2 * η) < δ := by
    have hh : η * (4*C) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨S⟩ := Stair.exists_stair N hη
  refine ⟨η,S,fun u hu m v => ?_⟩
  apply (prism W S v).exists_pull hK hB
  intro p hp
  apply hd u hu _ hp
  exact lt_of_le_of_lt (prism_slope W S hη v p)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hb _ hp) (by positivity)) hη')

end FiniteTransport.Box.Fold
