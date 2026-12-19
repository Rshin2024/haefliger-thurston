import PathsWeightTower

/-!
# Numerical profile independent of the old coefficient groups

The position cost uses only the reach and single-face fee of the
stage differential. A common profile therefore applies to arrays
whose object and slot types vary arbitrarily across the outer index.
-/

noncomputable section
namespace HaefligerThurston.Paths

structure Profile where
  reach : ℕ
  fee : ℕ

namespace Profile
open Pos
variable {A : Type} [AddCommGroup A] (P : Profile)

def advance (M : ℕ → ℕ) (k : ℕ) := (P.fee+1)*Pos.Stage.neighbors P.reach M k

def next (D : ℕ) := (2*P.reach+1)*(P.fee*D)
def one (q D : ℕ) := Cube.incidence q (P.fee*D)

def radius : ℕ → ℕ → ℕ
  | 0,R => R
  | r+1,R => R + radius r (P.reach+R)

def visits : ℕ → ℕ → ℕ → ℕ
  | 0,q,D => P.one q D
  | r+1,q,D => P.one q D + visits r (q+1) (P.next (P.one q D))

def bound (q R D : ℕ) (M : ℕ → ℕ) (k : ℕ) := Pos.cap q P.fee R D (M k)

def budgets : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0,q,R,D,M => P.bound q R D M
  | r+1,q,R,D,M => P.bound q R D M +
      budgets r (q+1) (P.reach+R) (P.next (P.one q D)) (P.advance (P.bound q R D M))

def stageRadius (r : ℕ) := P.radius r P.reach
def stageHits (r D : ℕ) := 1+P.visits r 0 (D+P.next 1)
def stageWidth (r D : ℕ) (M : ℕ → ℕ) :=
  M + P.budgets r 0 P.reach (D+P.next 1) (Pos.Stage.given D + P.advance M)

lemma advance_poly {f : (ℕ → ℕ) → ℕ → ℕ} (a : Pos.Poly f) : Pos.Poly (fun M => P.advance (f M)) :=
  (Pos.Poly.constant _).mul (a.neighbors _)

lemma budgets_poly (r q R D : ℕ) {f : (ℕ → ℕ) → ℕ → ℕ} (a : Pos.Poly f) :
    Pos.Poly (fun M => P.budgets r q R D (f M)) := by
  induction r generalizing q R D f with
  | zero => exact a.cap _ _ _ _
  | succ r ih => exact (a.cap _ _ _ _).add (ih _ _ _ (P.advance_poly (a.cap _ _ _ _)))

lemma stage_poly (r D : ℕ) : Pos.Poly (P.stageWidth r D) :=
  Pos.Poly.start.add (P.budgets_poly _ _ _ _
    ((Pos.Poly.constant _).add (P.advance_poly Pos.Poly.start)))

def ofStage (S : Pos.Stage A) := Profile.mk S.reach S.fee

variable (S : Pos.Stage A)

lemma radius_eq (r R : ℕ) : (ofStage S).radius r R = S.radius r R := by
  induction r generalizing R with
  | zero => rfl
  | succ r ih => rw [radius,Pos.Stage.radius,ih];rfl

lemma visits_eq (r q D : ℕ) : (ofStage S).visits r q D = S.visits r q D := by
  induction r generalizing q D with
  | zero => rfl
  | succ r ih => rw [visits,Pos.Stage.visits,ih];rfl

lemma budgets_eq (r q R D : ℕ) (M : ℕ → ℕ) :
    (ofStage S).budgets r q R D M = S.budgets r q R D M := by
  induction r generalizing q R D M with
  | zero => rfl
  | succ r ih => rw [budgets,Pos.Stage.budgets,ih];rfl

lemma stage_radius (r : ℕ) : (ofStage S).stageRadius r = S.reachCost r := radius_eq _ _ _

lemma stage_hits (r D : ℕ) : (ofStage S).stageHits r D = S.hitCost r D := by
  rw [stageHits,visits_eq];rfl

lemma stage_width (r D : ℕ) (M : ℕ → ℕ) :
    (ofStage S).stageWidth r D M = S.cost r D M := by
  rw [stageWidth,budgets_eq];rfl

end Profile

namespace Launch
open scoped Diagram

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {p t k b : ℕ} {D : Localize.Gate ι p t}
  {R : DiagramFilling (Sheets.W ι) p} {C : Localize.Control D R}
  {J : R.Index → List ι} {f : ℕ → ℕ} {s : Schedule}
  {v : k+Paths.reserve p ≤ t} {h : p≤Fintype.card ι}

def profile (ι : Type) [Fintype ι] (p : ℕ) : Profile :=
  ⟨2*(1*(p+1)), (2*(p+1)+2)*Manual.price ι p⟩

def radius (ι : Type) [Fintype ι] (p : ℕ) := (profile ι p).stageRadius p
def incidence (ι : Type) [Fintype ι] (p b : ℕ) := (profile ι p).stageHits p (b*2^p)
def allowance (ι : Type) [Fintype ι] (p b : ℕ) := (profile ι p).stageWidth p (b*2^p)

lemma profile_eq (C : Localize.Control D R) (J : R.Index → List ι)
    (v : k+Paths.reserve p≤t) (s : Schedule) (h : p≤Fintype.card ι) :
    Profile.ofStage (program C J k v s h) = profile ι p := rfl

lemma Output.radius_eq (Y : Output C J k b f v s h) : Y.radius = Launch.radius ι p :=
  (Profile.stage_radius (program C J k v s h) p).symm

lemma Output.hits_eq (Y : Output C J k b f v s h) : Y.hits = Launch.incidence ι p b :=
  (Profile.stage_hits (program C J k v s h) p _).symm

lemma Output.limit_eq (Y : Output C J k b f v s h) :
    Y.limit = allowance ι p b (baseCost C s f) :=
  (Profile.stage_width (program C J k v s h) p _ _).symm

end Launch
end HaefligerThurston.Paths
