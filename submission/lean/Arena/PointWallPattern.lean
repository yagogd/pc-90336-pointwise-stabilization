import Arena.PointWallStable

/-! Comparing a physical competitor to an affine phase has a prescribed
period in any fixed strip. The eventual agreement threshold may vary. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {b : Field} {H f f₀ h : Signed} {P Q : Site → Prop}
  {X Y z t : Site} {i j M L A K m : Int} {d R J p q W D : Nat} {ns : List Site}

theorem tail_held (det : determinant X Y ≠ 0)
    (per : Period b t) (cy0 : Cyl t f₀) (cy : Cyl t f)
    (dtx : determinant t X ≠ 0) (orth : projection X t = 0) (pos : 0 < projection Y t)
    (tails : Tails b f₀ h) (pk : 0 < p) (m : Int) :
    ∃ Q, Tail (fun x => h x ≤ f x+m) Q X Y (times p t) := by
  obtain ⟨G,_,cG,ag⟩ := tails t X per cy0 dtx orth
  have a : Along h G t := by
    simpa only [Int.natCast_one,times_one] using ag.along (k:=1)
      (by simpa only [Int.natCast_one,times_one] using cG) (by decide) dtx orth
  have ax : projection X (times p t) = 0 := by
    rw [show projection X (times p t) = _ from projection_sc X _ _,orth,Int.mul_zero]
  have ay : 0 < projection Y (times p t) := by
    rw [show projection Y (times p t) = _ from projection_sc Y _ _]
    exact Int.mul_pos (by omega) pos
  refine ⟨fun x => G x ≤ f x+m,det,ax,ay,
    fun x => by rw [cG.multiple,cy.multiple],?_⟩
  intro B
  obtain ⟨T,eq⟩ := a.bands (det_swap det) orth pos B
  exact ⟨T,fun x hx tx => by rw [eq x hx tx]⟩

theorem WallData.tail (data : WallData H f m X Y i j M L R d)
    (add : Raised H h f m X Y i j M (Added H h f m X Y M))
    (det : determinant X Y ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (hu : Finite.Uniform ns p q D (fun x => decide (H x ≤ f x+m)))
    (per : Period b t) (cy0 : Cyl t f₀) (cy : Cyl t f)
    (dtx : determinant t X ≠ 0) (orth : projection X t = 0) (pos : 0 < projection Y t)
    (tails : Tails b f₀ h) :
    ∃ Q, Tail (Added H h f m X Y M) Q X Y (times (p*q : Nat) t) := by
  obtain ⟨U,old⟩ := Tail.of_uniform hp hq hu det orth pos
  obtain ⟨V,new⟩ := tail_held det per cy0 cy dtx orth pos tails (Nat.mul_pos hp hq) m
  let P (x) := max (H x) (h x) ≤ f x+m
  have eq : P = (fun x => H x ≤ f x+m ∧ h x ≤ f x+m) := by
    funext x; apply propext; unfold P; omega
  have tP : Tail P (fun x => U x ∧ V x) X Y (times (p*q : Nat) t) := by
    rw [eq]; exact old.inter new
  obtain ⟨K,bad⟩ := add.cap
  apply tP.added (B:=i.natAbs+K.natAbs)
  intro w r
  have off : P w := r.at_end
  have lo := (data.inside w (by unfold P at off; omega)).1
  have hi := bad w ⟨off,fun e => e.2 r⟩
  omega

theorem Tail.agree (tail : Tail P Q X Y (times p t))
    (dtx : determinant t X ≠ 0) (orth : projection X t = 0)
    (pk : 0 < p) (div : p*(projection t t).natAbs ∣ W) {x y : Site}
    (con : Alt.Congruent W x y) (row : projection X x = projection X y) :
    Q x ↔ Q y := by
  classical
  let g (z) : Int := if Q z then 1 else 0
  have cy : Cyl (times p t) g := by intro z; unfold g; rw [tail.inv]
  have eq := cyl_agree dtx orth cy pk div con row
  have ex (z) : g z = 1 ↔ Q z := by simp [g]
  exact (ex x).symm.trans (eq ▸ ex y)

end Arena.Pinned
