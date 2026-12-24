import Arena.FinitePins
import Arena.PointArms
import Arena.PointDecline

/-! Local maximality for pinned envelopes, in a form that can use two
different finite crossing paths to isolate one component of a deficit.
We use oblique integer coordinates without any unimodularity hypothesis. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g f : Signed}
  {X Y x y z : Site} {i j M k : Int} {P Q : Site → Prop}

theorem isolated (env : Finite.PinnedEnvelope b (Finite.sources xs) a H) (gg : Good b g)
    (root : H x < g x)
    (small : ∃ K : Nat, ∀ y, Reach (fun w => H w < g w) x y → radius y ≤ K)
    (avoid : ∀ y, Reach (fun w => H w < g w) x y → y ∉ Finite.sources xs) : False := by
  classical
  let C := Reach (fun w => H w < g w) x
  have loc := env.localize.splice (U:=C) gg small (fun v w hv e hn =>
    Int.le_of_not_gt (fun larger => hn (hv.step e larger)))
  have cap : Finite.Capped (Finite.sources xs) a (fun y => if C y then max (H y) (g y) else H y) := by
    intro y hy
    dsimp only
    rw [ite_eq_right (show ¬C y from fun e => avoid _ e hy)]
    exact env.ceiling y hy
  have := env.major_local loc cap x
  rw [ite_eq_left (show C x from Reach.base root)] at this
  omega

def Arc (P : Site → Prop) (X Y : Site) (i j M : Int) : Prop :=
  ∃ s t, Reach (fun w => P w ∧ (M + radius X ≤ projection X w ∨ M < projection Y w)) s t ∧
    projection X s ≤ i ∧ projection Y t ≤ j

def Arcs (P : Site → Prop) (X Y : Site) (i j : Int) : Prop :=
  ∀ M : Int, Arc P X Y i j M

theorem Arcs.swap (h : Arcs P X Y i j) : Arcs P Y X j i := by
  intro M
  obtain ⟨s,t,r,u,v⟩ := h (M+radius Y+1)
  refine ⟨t,s,r.symm.mono ?_,v,u⟩
  rintro z ⟨hz,hz'⟩
  exact ⟨hz,by omega⟩

theorem Arcs.widen (h : Arcs P X Y i j) (hi : i ≤ k) : Arcs P X Y k j := by
  intro M
  obtain ⟨s,t,r,u,v⟩ := h M
  exact ⟨s,t,r,Int.le_trans u hi,v⟩

theorem Arc.bound (det : determinant X Y ≠ 0) (arc : Arc P X Y i j M)
    (sep : ∀ w, Q w → ¬P w) (inside : ∀ w, Q w → i < projection X w ∧ j < projection Y w) :
    ∃ R : Nat, ∀ x y, projection X x ≤ M → projection Y x ≤ M →
      Reach Q x y → radius y ≤ R := by
  obtain ⟨s,t,path,left,low⟩ := arc
  obtain ⟨L,hL⟩ := Planar.finite_path path X Y
  let K := L.natAbs + i.natAbs + j.natAbs
  refine ⟨(radius X+radius Y)*K,?_⟩
  intro x y a b r
  have short : projection X y ≤ L ∧ projection Y y ≤ L := by
    apply Classical.byContradiction
    intro no
    have far : Planar.Far X Y
        (fun w => (P w ∧ (M + radius X ≤ projection X w ∨ M < projection Y w)) ∧
         projection X w ≤ L ∧ projection Y w ≤ L) y := by
      by_cases fy : L < projection X y
      · exact .inl (fun w hw => Int.lt_of_le_of_lt hw.2.1 fy)
      · exact .inr (fun w hw => Int.lt_of_le_of_lt hw.2.2 (by omega))
    obtain ⟨w,hw,hq⟩ := Planar.barrier det hL r
      (fun z hz => by have := hz.1.2; omega) far
      (fun w hw => Int.lt_of_le_of_lt left (inside w hw).1)
      (.inl (fun w hw => Int.lt_of_le_of_lt low (inside w hw).2))
    exact sep _ hq hw.1.1
  apply NearBox.radius_bound det
  have := inside _ r.finish
  unfold NearBox K
  omega

theorem pin_box (xs : List (Site × Nat)) (X Y : Site) :
    ∃ M : Int, ∀ x ∈ Finite.sources xs, projection X x ≤ M ∧ projection Y x ≤ M := by
  obtain ⟨R,hr⟩ := bound_list
    (fun x => (projection X x).natAbs + (projection Y x).natAbs) (Finite.sources xs)
  exact ⟨R,fun x hx => by have := hr x hx; omega⟩

theorem Arcs.protect (arc : Arcs P X Y i j)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H) (gg : Good b g)
    (det : determinant X Y ≠ 0) (sep : ∀ w, H w < g w → ¬P w)
    (inside : ∀ w, H w < g w → i < projection X w ∧ j < projection Y w) :
    ∃ R : Nat, ∀ w, R < radius w → g w ≤ H w := by
  obtain ⟨M,box⟩ := pin_box xs X Y
  obtain ⟨R,hr⟩ := (arc M).bound det sep inside
  refine ⟨R,fun w hw => Int.le_of_not_gt (fun gap => ?_)⟩
  obtain ⟨T,ht⟩ := (arc (max (projection X w) (projection Y w))).bound det sep inside
  apply isolated env gg gap ⟨T,fun y r => ht w y (Int.le_max_left ..) (Int.le_max_right ..) r⟩
  intro y path pin
  exact Nat.not_le_of_lt hw (hr y w (box y pin).1 (box y pin).2 path.symm)

end Arena.Pinned
