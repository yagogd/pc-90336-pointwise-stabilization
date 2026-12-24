import Arena.PinFinite
import Arena.PinAsym
import Arena.FinitePolar
import Arena.PointTubeEscape

/-!
For finite seeds on a stable periodic table, unbounded binary growth is
equivalent to a finite pump. A two-point form of Dickson's lemma avoids
passing to a limiting real direction.
-/

namespace Arena.Work
open Slope Point Pinned

variable {b : Field} {p q : Nat} {A P : Site → Prop} {X Y : Site}

/-- Thin a cofinal set so that, from any of its points, one can go
arbitrarily far without increasing any of the listed linear forms. -/
theorem thin (ns : List Site) (freq : Often P (projection Y))
    (bounds : ∀ n ∈ ns, ∃ M : Int, ∀ x, P x → projection n x ≤ M) :
    ∃ Q : Site → Prop, (∀ x, Q x → P x) ∧ Often Q (projection Y) ∧
      ∀ x, Q x → ∃ R : Int, ∀ y, Q y → R ≤ projection Y y →
        ∀ n ∈ ns, projection n y ≤ projection n x := by
  induction ns with
  | nil => exact ⟨P,fun _ h => h,freq,fun _ _ => ⟨0,by simp⟩⟩
  | cons n ns ih =>
    obtain ⟨Q,sub,high,drop⟩ := ih (fun m h => bounds m (by simp [h]))
    by_cases persist : ∃ L : Int, Often (fun x => Q x ∧ L ≤ projection n x) (projection Y)
    · obtain ⟨L,ab⟩ := persist
      obtain ⟨M,above⟩ := bounds n (by simp)
      obtain ⟨a,exactly,_⟩ := often_max (g := projection n) (i := L) (m := M)
        ab (fun x h => above x (sub x h.1)) (fun _ h => h.2)
      refine ⟨_,fun x h => sub x h.1.1,exactly,?_⟩
      intro x hx
      obtain ⟨R,hr⟩ := drop x hx.1.1
      refine ⟨R,fun y hy far m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | mem
      · exact Int.le_of_eq (hy.2.trans hx.2.symm)
      · exact hr y hy.1.1 far m mem
    · refine ⟨Q,sub,high,?_⟩
      intro x hx
      obtain ⟨R,hr⟩ := drop x hx
      have fail : ¬ Often (fun y => Q y ∧ projection n x + 1 ≤ projection n y)
          (projection Y) := fun h => persist ⟨_,h⟩
      obtain ⟨T,ht⟩ := Classical.not_forall.mp fail
      refine ⟨max R T,fun y hy far m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | mem
      · exact Int.le_of_not_gt (fun h => ht ⟨y,⟨hy,by omega⟩,by omega⟩)
      · exact hr y hy (by omega) m mem

theorem axis (large : ¬ Exterior.Bounded P) : ∃ Y, Often P (projection Y) := by
  apply Classical.byContradiction
  intro no
  have cap (n : Site) : ∃ T : Int, ∀ x, P x → projection n x < T := by
    obtain ⟨T,h⟩ := Classical.not_forall.mp (show ¬ Often P (projection n)
      from fun g => no ⟨_,g⟩)
    exact ⟨T,fun x hx => Int.lt_of_not_ge (fun e => h ⟨x,hx,e⟩)⟩
  obtain ⟨a,ha⟩ := cap (1,0)
  obtain ⟨b,hb⟩ := cap (-1,0)
  obtain ⟨c,hc⟩ := cap (0,1)
  obtain ⟨d,hd⟩ := cap (0,-1)
  apply large
  refine ⟨a.natAbs + b.natAbs + c.natAbs + d.natAbs,fun x hx => ?_⟩
  have aa := ha x hx
  have bb := hb x hx
  have cc := hc x hx
  have dd := hd x hx
  simp [projection] at aa bb cc dd
  unfold radius
  omega

/-- A translated full front blocks the binary closure beyond a finite cut. -/
theorem cut (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (small : Exterior.Bounded A) (ff : FullFront b X) :
    ∃ M : Int, ∀ x, Fire (fun z => b z) A x → projection X x ≤ M := by
  by_cases ne : X = O
  · subst X
    exact ⟨0,fun _ _ => by simp [projection,O]⟩
  obtain ⟨R,hr⟩ := small
  let K : Int := (radius X * R : Nat)
  obtain ⟨F,L,U,fort,lo,hi⟩ := ff
  obtain ⟨v,hv⟩ := unbounded_dot (full_ne hp hq ne) (K-L)
  let w := neg v
  have offset : projection X (disp p q w) < L-K := by
    change dot X (lattice p q (neg v)) < L-K
    rw [physical_as_index]
    have eq : dot (fullSlope p q X) (neg v) = -dot (fullSlope p q X) v := by
      simp only [dot,neg,Int.mul_neg]; omega
    omega
  let P (x : Site) := F (moveBy p q w x) = true
  have avoid (x) (hx : P x) (a : A x) : False := by
    have low := lo _ hx
    rw [projection_move] at low
    have le : (projection X x).natAbs ≤ radius X * R := dot_bound X x (hr x a)
    unfold K at *
    omega
  have quota (x) (hx : P x) (_ : True) : SQuota (fun z => b z) P x := by
    have h : Quota b P x := (quota_fort fort hx).move per
    unfold Quota at h
    change (b x : Int) + (incoming (off P) x : Int) ≤ 3
    omega
  refine ⟨U - projection X (disp p q w),fun x hx => Int.le_of_not_gt (fun gt => ?_)⟩
  exact hx P avoid quota (hi _ (by rw [projection_move]; omega))

theorem escape (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (small : Exterior.Bounded A) :
    (¬ Exterior.Bounded (Fire (fun z => b z) A)) ↔ ∃ Y, Shoots (fun z => b z) A Y := by
  constructor
  · intro large
    obtain ⟨Y,freq⟩ := axis large
    obtain ⟨Q,_,high,drop⟩ := thin (Finite.fullNormals b p q) freq (fun n mem =>
      cut per hp hq small ((Finite.fullFrontTest_iff per hb hp hq n).mp
        (List.mem_filter.mp mem).2))
    obtain ⟨x,hx,_⟩ := high 0
    obtain ⟨T,ht⟩ := drop x hx
    obtain ⟨y,hy,far⟩ := high (max T (projection Y x + 1))
    have pol : Polar b (vec x y) := by
      apply (Finite.polar_iff per hb hp hq _).mpr
      intro n hn
      rw [projection_vec]
      have := ht y hy (by omega) n hn
      omega
    obtain ⟨R,hr⟩ := small
    refine ⟨Y,shoots_of_reach (r := (radius Y * R : Nat) + (1:Int)) hp hq per hb
      (fun _ _ => rfl) pol (by rw [projection_vec]; omega) ?_ ?_⟩
    · intro z hz
      have : (projection Y z).natAbs ≤ radius Y * R := dot_bound Y z (hr z hz)
      omega
    · intro L
      obtain ⟨z,hz,g⟩ := freq (L+1)
      exact ⟨z,hz,by omega⟩
  · rintro ⟨Y,h⟩ ⟨R,hr⟩
    obtain ⟨x,hx,high⟩ := h.high (radius Y * R : Nat)
    exact Nat.not_lt_of_ge (hr x hx) (far_site Y R x high)

end Arena.Work
