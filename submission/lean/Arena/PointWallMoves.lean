import Arena.PointWallBounded

/-! Three finite tests on the strict comparison sets. The first lowers
the height, the second either raises it or exits through the side, and
the third is required to exit through that side outright. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

def DrainStep (H f : Signed) (m : Int) (X Y : Site) (M : Int) (n : Nat) : Prop :=
  ∀ x, H x < f x + m → projection X x ≤ M ∧ (projection Y x ≤ M ∨
    Finds (fun w => H w < f w + m) (fun u v => projection Y v < projection Y u) n x)

def SpillStep (H f : Signed) (m : Int) (X Y : Site) (i A L : Int) (n : Nat) : Prop :=
  ∀ x, f x + m < H x → L ≤ projection Y x →
    Finds (fun w => f w + m < H w ∧ A ≤ projection Y w)
      (fun u v => projection X v ≤ i ∨ projection Y u < projection Y v) n x

def CrossStep (H f : Signed) (m : Int) (X Y : Site) (i A L : Int) (n : Nat) : Prop :=
  ∀ x, f x + m < H x → L ≤ projection Y x →
    Finds (fun w => f w + m < H w ∧ A ≤ projection Y w)
      (fun _ v => projection X v ≤ i) n x

variable {b c a : Field} {H h f : Signed} {P Q : Site → Prop}
  {X Y z : Site} {i j M A m K L : Int} {n N p q D J d R : Nat} {dx dy : Bool}

theorem DrainStep.drain (step : DrainStep H f m X Y M n) (x) (hx : H x < f x + m) :
    BoxReach (fun w => H w < f w + m) X Y M x := by
  suffices ∀ k : Nat, ∀ z, H z < f z + m → projection Y z ≤ M+k →
      BoxReach (fun w => H w < f w + m) X Y M z from
    this (projection Y x-M).toNat x hx (by omega)
  intro k
  induction k with
  | zero =>
    intro z hz lo
    exact .here hz (step _ hz).1 (by omega)
  | succ k ih =>
    intro z hz lo
    obtain ⟨left,low|up⟩ := step z hz
    · exact .here hz left low
    obtain ⟨t,r,lt⟩ := up.reach
    obtain ⟨s,a,b,c⟩ := ih t r.finish (by omega)
    exact ⟨s,a,b,c.trans r.symm⟩

theorem SpillStep.spills (step : SpillStep H f m X Y i A L n) :
    Spills H f m X Y i A L := by
  intro x hx high K
  let P (w) := f w + m < H w ∧ A ≤ projection Y w
  have many (k : Nat) : ∃ y, Reach P x y ∧
      (projection X y ≤ i ∨ projection Y x+k ≤ projection Y y) := by
    induction k with
    | zero =>
      obtain ⟨y,r,e⟩ := (step x hx high).reach
      exact ⟨y,r,by omega⟩
    | succ k ih =>
      obtain ⟨y,r,e|big⟩ := ih
      · exact ⟨y,r,.inl e⟩
      obtain ⟨v,q,a⟩ := (step y r.finish.1 (by omega)).reach
      exact ⟨v,r.trans q,by omega⟩
  obtain ⟨y,path,finish⟩ := many (K-projection Y x).toNat
  exact ⟨y,path,by omega⟩

theorem CrossStep.crosses (step : CrossStep H f m X Y i A L n) :
    Crosses H f m X Y i A L := by
  intro x hx high
  obtain ⟨y,r,e⟩ := (step x hx high).reach
  exact ⟨y,r.mono (fun _ h => ⟨by have := h.1; unfold Crest; omega,h.2⟩),e⟩

theorem DrainStep.later (step : DrainStep H f m X Y M n) (le : M ≤ L) :
    DrainStep H f m X Y L n := by
  intro x hx
  obtain ⟨side,low|r⟩ := step x hx
  · exact ⟨by omega,.inl (by omega)⟩
  · exact ⟨by omega,.inr r⟩

theorem SpillStep.later (step : SpillStep H f m X Y i A L n) (le : L ≤ K) :
    SpillStep H f m X Y i A K n :=
  fun x hx high => step x hx (by omega)

theorem CrossStep.later (step : CrossStep H f m X Y i A L n) (le : L ≤ K) :
    CrossStep H f m X Y i A K n :=
  fun x hx high => step x hx (by omega)

end Arena.Pinned
