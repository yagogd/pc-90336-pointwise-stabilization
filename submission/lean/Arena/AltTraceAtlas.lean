import Arena.AltTraceLimit

/-! Clipped projections give a multiple-period trace. Constancy in
the adjacent sectors recovers the basic period at its two ends. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {ns : List Site} {u : Field} {f h g : Signed} {P B D : Nat} {d X Y n x : Site}

def AlongSide (D : Nat) (d n x : Site) :=
  projection n d = 0 ∨
    (0 < projection n d ∧ D ≤ projection n x) ∨
    (projection n d < 0 ∧ projection n x ≤ -(D:Int))

theorem along_side (ns : List Site) (D : Nat) (d x : Site) :
    ∃ T : Nat, ∀ i ≥ T, ∀ n ∈ ns, AlongSide D d n (shift x (times i d)) := by
  apply Slope.finite_sync (fun n i => AlongSide D d n (shift x (times i d)))
  intro n
  rcases Int.lt_trichotomy (projection n d) 0 with neg'|eq|pos
  · obtain ⟨N,hN⟩ := far (X:=neg n) (d:=d) (by rw [projection_neg]; omega) x D
    refine ⟨N,fun i hi => .inr (.inr ⟨neg',?_⟩)⟩
    have := hN i hi; rw [projection_neg] at this; omega
  · exact ⟨0,fun _ _ => .inl eq⟩
  · obtain ⟨N,hN⟩ := far pos x D
    exact ⟨N,fun i hi => .inr (.inl ⟨pos,hN i hi⟩)⟩

theorem residue_step (x a : Int) (P : Nat) (i : Int) :
    residue (x+i*(P*a)) P = residue x P := by
  rw [show i*(P*a) = i*a*P by grind]
  simp only [residue,Int.add_mul_emod_self_right]

theorem atlas_along (table : Atlas ns P P D u) (cy : Cyl X f) :
    ∃ g, Along (fun x => f x - u x) g (times P X) := by
  let d := times P X
  have stop (x : Site) : ∃ v : Int, ∃ T : Nat, ∀ i ≥ T,
      f (shift x (times i d)) - u (shift x (times i d)) = v := by
    obtain ⟨T,ht⟩ := along_side ns D d x
    let x' (j : Nat) := shift x (times j d)
    have fd : Cyl d f := cy.multiple P
    refine ⟨f x - u (x' T),T,?_⟩
    intro i hi
    rw [fd.multiple]
    congr 2
    apply table
    refine ⟨?_,?_,?_⟩
    · simp only [shift,x',d,times,residue_step]
    · simp only [shift,x',d,times,residue_step]
    · intro n hn
      have a := ht i hi n hn
      have b := ht T (Nat.le_refl _) n hn
      by_cases orth : projection n d = 0
      · change clip D (dot n (shift x (times i d))) = clip D (dot n (shift x (times T d)))
        change dot n d = 0 at orth
        rw [dot_shift,dot_shift,dot_times n d i,dot_times n d T,orth,Int.mul_zero,Int.mul_zero]
      · unfold AlongSide at a b
        unfold x' clip
        omega
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice stop
  exact ⟨g,hg⟩

theorem sector_ends (sectors : Sectors ns B u) (thin : ThinList ns) (cy : Cyl X f)
    (pk : 0 < P) (nx : X ≠ O) (orth : projection Y X = 0)
    (a : Along (fun x => f x - u x) g (times P X)) :
    ∀ x, radius Y*B < (projection Y x).natAbs → g (shift x X) = g x := by
  intro x out
  let d := times P X
  obtain ⟨T,ht⟩ := along_side ns B d x
  obtain ⟨S,hs⟩ := a x
  obtain ⟨R,hr⟩ := a (shift x X)
  let i := T + S + R
  let z := shift x (times i d)
  have eq : u z = u (shift z X) := by
    apply sectors
    intro n hn
    have side := ht i (by unfold i; omega) n hn
    change AlongSide B d n z at side
    have ds : projection n d = (P:Int) * projection n X := projection_sc n _ _
    have pos : 0 < (P:Int) := by omega
    unfold Aligned
    rw [projection_shift n z X]
    rcases side with e|⟨a,c⟩|⟨a,c⟩
    · have zero := (Int.mul_eq_zero.mp (ds.symm.trans e)).resolve_left (Int.ne_of_gt pos)
      have par : determinant Y n = 0 := by
        apply Classical.byContradiction
        intro det
        exact nx (projection_injective (x:=X) (y:=O) det
          (by simpa [projection,O] using orth) (by simpa [projection,O] using zero))
      have zy : projection Y z = projection Y x := by
        change dot Y (shift x (times i (times P X))) = dot Y x
        change dot Y X = 0 at orth
        rw [dot_shift,dot_times,dot_times,orth,Int.mul_zero,Int.mul_zero,Int.add_zero]
      have big : B < (projection n z).natAbs := by
        apply Nat.lt_of_not_ge
        intro small
        have h := Nat.le_trans (parallel_cost (thin _ hn) par z) (Nat.mul_le_mul_left _ small)
        rw [zy] at h; omega
      omega
    · have := Int.le_of_mul_le_mul_left (show (P:Int)*0 ≤ (P:Int)*projection n X by
        rw [Int.mul_zero,← ds]; omega) pos
      omega
    · have := Int.le_of_mul_le_mul_left (show (P:Int)*projection n X ≤ (P:Int)*0 by
        rw [Int.mul_zero,← ds]; omega) pos
      omega
  have e : shift (shift x X) (times i d) = shift z X := by
    unfold z; rw [shift_assoc,shift_assoc,shift_comm X]
  rw [← hs i (by unfold i; omega),← hr i (by unfold i; omega)]
  change f (shift (shift x X) (times i d)) - u (shift (shift x X) (times i d)) = f z - u z
  rw [e,cy,eq]

end Arena.Alt.Trace
