import Arena.PointStripData

/-!
Contacts need only be arbitrarily high, possibly on different physical
fields. A high contact blocks any path of strict inequality from a
prescribed low level to a sufficiently high level.
-/
namespace Arena.Point

open Arena.Slope

def BelowWall (Y : Site) (F g : Signed) (m R L : Int) : Prop :=
  ∀ x y, Reach (fun z => g z < F z + m) x y →
    projection Y x ≤ R → projection Y y ≤ L

structure SidePeak (Y : Site) (F H : Signed) (m : Int) (r : Nat) : Prop where
  ceiling : Ceiling (Side Y) F H r m
  often : ∀ R : Int, ∃ z, Contact (Side Y) F H r m z ∧ R < projection Y z

variable {b c a : Field} {p q r : Nat} {X Y z : Site} {xs : List (Site × Nat)}
    {H F g h : Signed} {m R L : Int}

theorem BelowWall.mono (wall : BelowWall Y F g m R L) (le : ∀ x, g x ≤ h x) :
    BelowWall Y F h m R L := by
  intro x y path low
  exact wall x y (path.mono (fun z hz => by have := le z; omega)) low

theorem pin_projection (xs : List (Site × Nat)) (n : Site) (x : Site) (hx : x ∈ Finite.sources xs) :
    (projection n x).natAbs ≤ radius n * Finite.sourceRadius xs :=
  dot_bound n x (Finite.sources_bound hx)

namespace SideInfo

variable (s : SideInfo b p q X Y H)

theorem peak : ∃ m r, SidePeak Y s.F H m r := by
  obtain ⟨B,hB⟩ := s.high
  obtain ⟨A,hA⟩ := s.low
  let P (m : Int) := ∀ M : Int, ∃ x, M < projection Y x ∧ m ≤ H x - s.F x
  have nonempty : P (-(A:Int)) := by
    intro M
    obtain ⟨x,hx⟩ := unbounded_dot (det_nz (det_swap s.det)) M
    exact ⟨x,hx,hA x⟩
  have top (m : Int) (hm : P m) : m ≤ B := by
    obtain ⟨x,hx,e⟩ := hm 0
    exact Int.le_trans e (hB x (Int.le_of_lt hx))
  obtain ⟨m,hm,best⟩ := intMax P id _ nonempty B top
  have no : ¬ P (m+1) := fun h => by have : m+1 ≤ m := best _ h; omega
  obtain ⟨U,hu⟩ := Classical.not_forall.mp no
  let r := U.natAbs + 1
  have ceiling : Ceiling (Side Y) s.F H r m := by
    intro x hx
    apply Int.le_of_not_gt
    intro gt
    exact hu ⟨x,by unfold Side r at hx; omega,by omega⟩
  refine ⟨m,r,ceiling,?_⟩
  intro R
  obtain ⟨x,hx,high⟩ := hm (max R r)
  have inside : Side Y r x := by unfold Side; omega
  exact ⟨x,⟨inside,Int.le_antisymm (ceiling x inside) high⟩,by omega⟩

theorem wall (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (peak : SidePeak Y s.F H m r) (R : Int) (large : r ≤ R) :
    ∃ (L : Int) (g : Signed), Physical b g ∧ (∀ x, g x ≤ H x) ∧ BelowWall Y s.F g m R L := by
  obtain ⟨z,hit,high⟩ := peak.often (R + 1 + armBudget p q Y)
  obtain ⟨g,phys,fit⟩ := env.localize (Finite.sourceRadius xs + radius z)
  have le : ∀ x, g x ≤ H x := by
    apply env.major g phys
    intro x hx
    rw [fit x (Nat.le_trans (Finite.sources_bound hx) (Nat.le_add_right ..))]
    exact env.ceiling x hx
  have ceiling : Ceiling (Side Y) s.F g r m :=
    fun x hx => Int.le_trans (Int.sub_le_sub_right (le x) _) (peak.ceiling x hx)
  let T := Contact (Side Y) s.F g r m
  have root : T z := ⟨hit.1,by rw [fit z (Nat.le_add_left ..)]; exact hit.2⟩
  have quota := s.phase.side_quota phys.1 ceiling
  have deny : ¬ SideExit T Y R := by
    intro exit
    by_cases zero : s.a = 0
    · exact (s.zero zero).exclusion s.phase.hp s.phase.hq s.phase.stable s.phase.per s.det
        quota exit large (Int.le_of_lt high) root
    have pos : 0 < s.a := by omega
    obtain ⟨_,_,_,one,two⟩ := s.pos pos
    have cap := (s.coercive pos).contacts (side_nested Y) phys.2 r m
    exact side_exclusion s.phase.per s.phase.hp s.phase.hq s.det one two quota cap exit large
      (Int.le_of_lt high) root
  obtain ⟨L,stop⟩ := Classical.not_forall.mp deny
  refine ⟨L,g,phys,le,?_⟩
  intro x y path low
  apply Int.le_of_not_gt
  intro far
  exact stop ⟨x,y,path.mono (fun w hw t => by have := t.2; omega),low,far⟩

end SideInfo

end Arena.Point
