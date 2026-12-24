import Arena.AltTraceBorder
import Arena.PinShield

/-! Hypotheses on the two ends of a true zero-cost ray. A positive
end has a finite guard. A flat end has a physical global lower profile
outside a disk. These hypotheses concern only the base field. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

def Carries (F a : Signed) (X Y : Site) : Prop :=
  ∃ R : Nat, ∀ x, (R:Int) ≤ projection Y x →
    ∃ T : Nat, ∀ j ≥ T, F (shift x (times j X)) = a x

def Positive (b : Field) (F : Signed) (X Y : Site) : Prop :=
  High F Y ∧ ∃ a, Carries F a X Y ∧ ∃ w, ∀ r, Guard b a X Y r w

def Base (b : Field) (F : Signed) (X Y : Site) : Prop :=
  ∃ a, Physical b a ∧ Cyl X a ∧ Exterior (fun x => a x ≤ F x) ∧ Carries F a X Y

structure Ready (b : Field) (V : List Site) (F : Signed) (f : Face) (hi : Bool) : Prop where
  per : Axial b f.p f.q
  zero : Null V f.T
  rear : Rear F f.T (faceAxis f hi)
  top : Positive b F f.T (faceAxis f hi)
  bottom : Positive b F f.T (neg (faceAxis f hi)) ∨ Base b F f.T (neg (faceAxis f hi))

variable {b c : Field} {a h F Q U V W : Signed} {p q r w k D A : Nat}
    {t v X Y Z : Site} {hi : Bool} {f : Face} {m : Int}

theorem Carries.fixed (eq : Pinned.Fixed F a m Z Y) (cy : Cyl X a)
    (orth : projection Y X = 0) (pos : 0 < projection Z X) :
    Carries F (fun x => a x + m) X Y := by
  obtain ⟨R,hR⟩ := eq
  refine ⟨R,?_⟩
  intro x hx
  obtain ⟨T,ht⟩ := far pos x R
  refine ⟨T,?_⟩
  intro j hj
  have above : (R:Int) ≤ projection Y (shift x (times j X)) := by
    rw [projection_shift,show projection Y (times j X) = _ from projection_sc Y _ _,
      orth,Int.mul_zero,Int.add_zero]
    exact hx
  have := hR _ ⟨ht j hj,above⟩
  rw [cy.multiple] at this
  dsimp only
  omega

theorem Carries.trace (e : Carries F a X Y) (pk : 0 < k) (ag : Along F V (times k X)) :
    ∃ R : Nat, ∀ x, (R:Int) ≤ projection Y x → V x = a x := by
  obtain ⟨R,hR⟩ := e
  refine ⟨R,?_⟩
  intro x hx
  obtain ⟨T,ht⟩ := hR x hx
  obtain ⟨N,hn⟩ := ag x
  let j := T+N
  have low : T ≤ j*k := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_mul_of_pos_right j pk)
  have ex := ht (j*k) low
  rw [show times (j*k : Nat) X = times j (times k X) by
    simp only [times,Int.natCast_mul,Int.mul_assoc],hn j (by unfold j; omega)] at ex
  exact ex

theorem Along.above (ag : Along F V (times k X)) (pk : 0 < k) (nx : X ≠ O)
    (cy : Cyl X a) (le : Exterior (fun x => a x ≤ F x)) : ∀ x, a x ≤ V x := by
  intro x
  obtain ⟨N,hN⟩ := ag x
  obtain ⟨B,hB⟩ := le
  have pos : 0 < projection X (times k X) := by
    rw [show projection X (times k X) = _ from projection_sc X _ _]
    exact Int.mul_pos (by omega) (self_pos nx)
  obtain ⟨T,hT⟩ := far pos x ((radius X*B : Nat)+1)
  let j := T+N
  have ne : B < radius (shift x (times j (times k X))) := by
    apply Nat.lt_of_not_ge
    intro low
    have := Nat.le_trans (dot_radius X _) (Nat.mul_le_mul_left _ low)
    have := hT j (by unfold j; omega)
    change _ ≤ dot X _ at this
    omega
  have atj := hB _ ne
  dsimp only at atj
  have c' : Cyl (times k X) a := cy.multiple _
  rw [c'.multiple,hN j (by unfold j; omega)] at atj
  exact atj

theorem Positive.border (e : Positive b F X Y) (pk : 0 < k)
    (ag : Along F V (times k X)) (A : Nat) :
    ∃ r w : Nat, A < r ∧ Border b V X Y r w := by
  obtain ⟨_,a,cap,w,g⟩ := e
  obtain ⟨R,eq⟩ := cap.trace pk ag
  exact ⟨A+R+1,w,by omega,.inl ((g _).congr (fun x hx => eq _ (by omega)))⟩

theorem Base.border (e : Base b F X Y) (pk : 0 < k) (nx : X ≠ O)
    (ag : Along F V (times k X)) (A : Nat) :
    ∃ r w : Nat, A < r ∧ Border b V X Y r w := by
  obtain ⟨a,ph,cy,le,cap⟩ := e
  obtain ⟨R,eq⟩ := cap.trace pk ag
  exact ⟨A+R+1,0,by omega,.inr ⟨a,ph,cy,ag.above pk nx cy le,
    fun x hx => eq _ (by omega)⟩⟩

theorem Base.flat (e : Base b F X (neg Y)) (pk : 0 < k) (ag : Along F V (times k X))
    (q : OnBands Q W X Y) (nx : X ≠ O) (orth : projection Y X = 0)
    (eq : ∀ x, A < (projection Y x).natAbs → W x = V x) :
    Flat F Q X Y := by
  obtain ⟨a,_,cy,le,cap⟩ := e
  obtain ⟨R,same⟩ := cap.trace pk ag
  refine ⟨a,(A:Int)+R,cy,le,?_⟩
  intro x low
  obtain ⟨U,hu⟩ := q (projection Y x).natAbs
  obtain ⟨T,ht⟩ := far (self_pos nx) x U
  refine ⟨T,?_⟩
  intro j hj
  have row : projection Y (shift x (times j X)) = projection Y x := by
    rw [projection_shift,show projection Y (times j X) = _ from projection_sc Y _ _,
      orth,Int.mul_zero,Int.add_zero]
  rw [hu _ (by rw [row]) (ht j hj),eq _ (by rw [row]; omega),
    same _ (by rw [projection_neg,row]; omega),cy.multiple]

end Arena.Alt.Trace
