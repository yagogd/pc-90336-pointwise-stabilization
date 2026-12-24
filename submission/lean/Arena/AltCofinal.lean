import Arena.AltBasis

/-! A finite list of bounded coordinates stabilises along a cofinal
subfamily. Used for the normalised shadow, never as a decision procedure. -/
namespace Arena.Alt
open Arena.Slope

def Often {I : Type} (P : I → Nat → Prop) : Prop :=
  ∀ n : Nat, ∃ i r, n ≤ r ∧ P i r

namespace Often
variable {I J : Type} {P : I → Nat → Prop}

theorem select (h : Often P) (l : List J) (v : I → J)
    (bound : ∀ i r, P i r → v i ∈ l) :
    ∃ a : J, Often (fun i r => P i r ∧ v i = a) := by
  apply Classical.byContradiction
  intro neg
  have stop (a : J) : ∃ n : Nat, ∀ r ≥ n, ∀ i, P i r → v i ≠ a := by
    apply Classical.byContradiction
    intro no
    apply neg
    refine ⟨a,?_⟩
    intro n
    apply Classical.byContradiction
    intro none
    exact no ⟨n,fun r hr i hi e => none ⟨i,r,hr,hi,e⟩⟩
  obtain ⟨n,hn⟩ := finite_sync (fun a r => ∀ i, P i r → v i ≠ a) stop l
  obtain ⟨i,r,hr,hi⟩ := h n
  exact hn r hr (v i) (bound i r hi) i hi rfl

theorem coord (h : Often P) (B : Nat) (v : I → Int)
    (bound : ∀ i r, P i r → (v i).natAbs ≤ B) :
    ∃ a, Often (fun i r => P i r ∧ v i = a) := by
  refine h.select ((List.range (2*B+1)).map fun n : Nat => (n:Int)-B) v ?_
  intro i r hi
  have := bound i r hi
  exact List.mem_map.mpr ⟨(v i+B).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem table (h : Often P) (l : List Site) (B : Nat) (v : I → Signed)
    (bound : ∀ i r, P i r → ∀ x ∈ l, (v i x).natAbs ≤ B) :
    ∃ a : Signed, Often (fun i r => P i r ∧ ∀ x ∈ l, v i x = a x) := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    intro n
    obtain ⟨i,r,hr,hi⟩ := h n
    exact ⟨i,r,hr,hi,by simp⟩
  | cons x l ih =>
    obtain ⟨a,ha⟩ := ih (fun i r hi z hz => bound i r hi z (List.mem_cons_of_mem _ hz))
    obtain ⟨b,hb⟩ := ha.coord B (fun i => v i x)
      (fun i r hi => bound i r hi.1 x (by simp))
    refine ⟨fun y => if y = x then b else a y,?_⟩
    intro n
    obtain ⟨i,r,hr,⟨hi,eq⟩,atX⟩ := hb n
    refine ⟨i,r,hr,hi,?_⟩
    intro y hy
    dsimp only
    split
    next e => rw [e]; exact atX
    next e => exact eq y ((List.mem_cons.mp hy).resolve_left e)

theorem affine {Q : (Int × Signed) → Nat → Prop} (h : Often Q) (f : Face)
    (l : List Int) (B : Nat)
    (data : ∀ i r, Q i r → i.1 ∈ l ∧
      Affine f.p f.q (times i.1 f.indexY) i.2 ∧
      ∀ x ∈ residuesBox f.p f.q, (i.2 x).natAbs ≤ B) :
    ∃ i, ∀ n : Nat, ∃ r, n ≤ r ∧ Q i r := by
  obtain ⟨e,he⟩ := h.select l Prod.fst (fun i r h => (data i r h).1)
  obtain ⟨a,ha⟩ := he.table (residuesBox f.p f.q) B Prod.snd
    (fun i r h => (data i r h.1).2.2)
  obtain ⟨i,r,_,⟨hi,ei⟩,ai⟩ := ha 0
  refine ⟨i,?_⟩
  intro n
  obtain ⟨j,s,hs,⟨hj,ej⟩,aj⟩ := ha n
  have eq : i = j := by
    apply Prod.ext (show i.1 = j.1 from ei.trans ej.symm)
    funext x
    have mem := repOf_mem f.hp f.hq x
    rw [((data i r hi).2.1).expand f.hp f.hq x,((data j s hj).2.1).expand f.hp f.hq x,
      ai _ mem,aj _ mem,ei,ej]
  exact ⟨s,hs,eq.symm ▸ hj⟩

end Often
end Arena.Alt
