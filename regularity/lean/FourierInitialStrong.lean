import FourierScopeInherit
/-!
# Stronger diameter test used only for the preliminary pairings
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Initial
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Mix

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m L r : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b c d : Actual ι} {f : Bool} {z : Profile} {P : Wall.Price}
  {h : I → ℕ} {x : I →₀ Normal (Actual ι)} {δ ε : ℝ}

structure Strong (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) (δ : ℝ)
    (a b : Actual ι) : Prop where
  left : Entry s U k K a
  right : Entry s U k K b
  close : Near δ (action (Mix.pick a)) (action (Mix.pick b))

lemma Strong.symm (h : Strong s U k K δ a b) : Strong s U k K δ b a :=
  ⟨h.right,h.left,h.close.symm⟩

lemma Strong.refl (h : Entry s U k K a) (hd : 0≤δ) : Strong s U k K δ a a :=
  ⟨h,h,fun _ => by rw [sub_self,norm_zero];exact hd⟩

lemma Strong.mono (h : Strong s U k K δ a b) (e : k≤j) (p : K≤M) (q : δ≤ε) :
    Strong s U j M ε a b :=
  ⟨h.left.mono e p,h.right.mono e p,h.close.mono q⟩

lemma Strong.trans (u : Strong s U k K δ a b) (v : Strong s U k K ε b c) :
    Strong s U k K (δ+ε) a c :=
  ⟨u.left,v.right,u.close.trans v.close⟩

lemma Strong.mul (x : Strong s U k K δ a b) (y : Strong s U k K δ c d)
    (w : Safe s U k (2*K)) : Strong s U k (2*K) (3*δ) (a*c) (b*d) := by
  obtain ⟨p,e⟩ := x.left.mul y.left w le_rfl le_rfl
  obtain ⟨q,h⟩ := x.right.mul y.right w le_rfl le_rfl
  refine ⟨p,q,?_⟩
  rw [e,h]
  have f := w _ (x.left.word.mono le_rfl (by omega))
  exact mul_close (f.trans (by norm_num)) x.close y.close

lemma Strong.inv (x : Strong s U k K δ a b) (signed : Signed U) (w : Safe s U k K) :
    Strong s U k K (2*δ) a⁻¹ b⁻¹ := by
  obtain ⟨p,e⟩ := x.left.inv signed w le_rfl le_rfl
  obtain ⟨q,h⟩ := x.right.inv signed w le_rfl le_rfl
  refine ⟨p,q,?_⟩
  rw [e,h]
  exact inv_close ((w _ x.left.word).trans (by norm_num)) x.close

lemma Strong.face (x : Strong s U k K δ a b) (y : Strong s U k K δ c d)
    (signed : Signed U) (w : Safe s U k (2*K)) :
    Strong s U k (2*K) (6*δ) (a*c⁻¹) (b*d⁻¹) := by
  have e := x.mono le_rfl le_rfl (by linarith [x.close.nn] : δ ≤ 2*δ)
  exact (e.mul (y.inv signed (w.mono le_rfl (by omega))) w).mono le_rfl le_rfl
    (le_of_eq (by ring))

lemma Strong.translate (x : Strong s U k K δ a b)
    (u : Entry s U k K c) (v : Entry s U k K d)
    (signed : Signed U) (w : Safe s U k (4*K)) :
    Strong s U k (4*K) (9*δ) (c*a*d⁻¹) (c*b*d⁻¹) := by
  have h := w.mono le_rfl (by omega : 2*K≤4*K)
  have y := (Strong.refl u x.close.nn).mul x h
  have t := (v.inv signed h le_rfl (by omega)).1
  rw [show 4*K=2*(2*K) by omega] at w ⊢
  exact (y.mul (Strong.refl t y.close.nn) w).mono le_rfl le_rfl (le_of_eq (by ring))

lemma Strong.walk (u : Entry s U k K a) (v : Walk (Strong s U k K δ) a b m) :
    Strong s U k K (m*δ) a b := by
  induction v with
  | nil x => exact refl u (by rw [Nat.cast_zero,zero_mul])
  | @next x y w l a _ ih =>
    have q := a.elim id Strong.symm
    exact (q.trans (ih q.right)).mono le_rfl le_rfl (le_of_eq (by push_cast;ring))

lemma enter (u : Guard s U z P D) (x : Strong s U k K δ a b)
    (e : k≤z.level 0) (p : K≤z.len 0) (q : δ ≤ s.t^(n+2)) :
    u.scale.near 0 true a b :=
  (u.active (Nat.zero_le _)).mpr ⟨x.left.mono e p,x.right.mono e p,x.close.mono
    (q.trans (le_mul_of_one_le_right (pow_nonneg s.pos.le _) (by linarith [s.big (z.level 0)])))⟩

end HaefligerThurston.Fourier.Tower.Initial
