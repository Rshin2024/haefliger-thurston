import HigherRealTorusScene

/-! The finite family of required pointwise tests for any two
consecutive torus levels, including the normalized previous faces. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets Prefix.Phase Prelim
open TorusJets.Precision (vars_per)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m j r l : ℕ}
  {P : TorusJets.Precision} {B C : P.Level}

def work (e : Env) : Width.Param := ⟨e.σ^2,pow_pos e.pos _,pow_le_one₀ e.pos.le e.unit⟩

def read (B : P.Level) (n : ℕ) (e : Env) (v : Fin j → Actual ι) (z : B.G (standard ι) j) :=
  (torus ι).ρ (emit n (work e) v z)

set_option maxHeartbeats 300000
theorem test_scope (n r : ℕ) (w : Fin l → B.G (standard ι) j) :
    ∀ᶠ e in request, ∀ x : Fin j → Actual ι, (∀ i, x i ∈ entry ι P.d e) →
      Prelim.Small (goal ι r e) (read B n e x ∘ w) := by
  apply Sample.single
  let a := Sample.a (ι:=ι) (d:=P.d) (j:=j)
  exact eventual_small (a:=fun x : Sample ι P.d j => read B n x.e (a x) ∘ w)
    (fun i => Covered.mark (a:=a) Sample.left n (w i)) r

theorem test_start (r j : ℕ) (hn : n ≤ B.N) (ht : B.N ≤ P.T) (hm : m < 2*n) :
    ∀ᶠ e in request, ∀ x : Fin j → Actual ι, (∀ i, x i ∈ entry ι P.d e) →
      Prelim.Close (aim ι r m e) x (read B n e x ∘
        B.input (standard ι) j ∘ P.tuple (standard ι) j) := by
  apply Sample.single
  let a := Sample.a (ι:=ι) (d:=P.d) (j:=j)
  exact eventual_close (a:=a) (b:=fun x : Sample ι P.d j => read B n x.e (a x) ∘
    B.input (standard ι) j ∘ P.tuple (standard ι) j)
    (fun i => Sample.left.original B hn ht i) r hm

theorem test_product (r : ℕ) (hn : n ≤ B.N) (hm : m < 2*n)
    (w : Fin (l+1) → B.G (standard ι) j) (s : Fin (l+1)) :
    ∀ᶠ e in request, ∀ x : Fin j → Actual ι, (∀ i, x i ∈ entry ι P.d e) →
      Prelim.Close (aim ι r m e) (read B n e x ∘ mergeAt s w)
        (mergeAt s (read B n e x ∘ w)) := by
  apply Sample.single
  let a := Sample.a (ι:=ι) (d:=P.d) (j:=j)
  exact eventual_close (a:=fun x : Sample ι P.d j => read B n x.e (a x) ∘ mergeAt s w)
    (b:=fun x : Sample ι P.d j => mergeAt s (read B n x.e (a x) ∘ w))
    (fun i => product_match (a:=a) Sample.left hn w s i) r hm

theorem test_pair (r : ℕ) (hm : m < 2*n) (w : Fin l → B.G (standard ι) j) :
    ∀ᶠ e in request, ∀ x y : Fin j → Actual ι, (∀ i, (x i,y i) ∈ tight ι P.d e) →
      Prelim.Close (aim ι r m e) (read B n e x ∘ w) (read B n e y ∘ w) := by
  apply Sample.pair
  let a := Sample.a (ι:=ι) (d:=P.d) (j:=j)
  let b := Sample.b (ι:=ι) (d:=P.d) (j:=j)
  exact eventual_close (a:=fun x : Sample ι P.d j => read B n x.e (a x) ∘ w)
    (b:=fun x : Sample ι P.d j => read B n x.e (b x) ∘ w)
    (fun i => Covered.vary (a:=a) (b:=b) Sample.left Sample.right
      (Sample.precise n) (w i)) r hm

def name (h : B.Later C) (ι : Type) [Fintype ι] [DecidableEq ι] (s : Option (Fin (j+1))) :=
  (h.step (standard ι) (j+1)).comp
    (B.send (vars_per (Prelim.face s (P.tuple (standard ι) (j+1)))))

set_option maxHeartbeats 620000 in
theorem test_earlier (r : ℕ) (h : B.Later C) (hn : n ≤ C.N) (ht : C.N ≤ P.T)
    (hm : m < 2*n) (w : Fin l → B.G (standard ι) j) (s : Option (Fin (j+1))) :
    ∀ᶠ e in request, ∀ x : Fin (j+1) → Actual ι, (∀ i, x i ∈ entry ι P.d e) →
      Prelim.Close (aim ι r m e)
        ((read C n e x ∘ name h ι s) ∘ w) (read B n e (Prelim.face s x) ∘ w) := by
  apply Sample.single
  let a := Sample.a (ι:=ι) (d:=P.d) (j:=j+1)
  unfold name
  simp only [← slot_is_face]
  exact eventual_close
    (a:=fun x : Sample ι P.d (j+1) => fun i => read C n x.e (a x)
      (h.step (standard ι) (j+1) (B.send (vars_per
        (actSlot (P.tuple (standard ι) (j+1)) ∘ pickSlot s)) (w i))))
    (b:=fun x : Sample ι P.d (j+1) => read B n x.e (actSlot (a x) ∘ pickSlot s) ∘ w)
    (fun i => Covered.earlier (a:=a) Sample.left h hn ht (pickSlot s) (w i)) r hm

end HaefligerThurston.TorusCalc
