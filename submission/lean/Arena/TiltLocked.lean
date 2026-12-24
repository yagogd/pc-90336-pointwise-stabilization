import Arena.TiltKeys
import Arena.TiltStop

/-! A one-dimensional section of a cell always has an upper
supporting value. For present purposes it suffices to find a point
where the tight equalities themselves forbid motion to the right. -/
namespace Arena.Slope

def Locked (p q : Nat) (t : Site) (l : Template) (F : Signed) (k : Int) : Prop :=
  ∀ a H, 0 < a → Affine p q (times a (normal t)) H → FixedOn l k F H → False

variable {b : Field} {p q D : Nat} {s t x y v w : Site} {F H : Signed} {l l' : Template}
  {a n k d : Int}

theorem Frame.nonzero (fr : Frame p q t s) (ha : 0 < a) : times a (normal t) ≠ O := by
  intro eq
  have hh : dot (times a (normal t)) s = 0 := by rw [eq,dot_symm,dot_zero]
  rw [dot_left,normal_dot,fr.det,Int.mul_one] at hh
  omega

theorem scalar_mix (t : Site) (n a M N : Int) :
    shift (times M (times n (normal t))) (times N (times a (normal t))) =
      times (M*n+N*a) (normal t) := by
  simp only [shift,times]; grind

theorem Member.lock (mem : Member p q l (times n (normal t)) k)
    (fr : Frame p q t s) (pl : TPeriodic p q l) (hk : 0 < k) (hn : 0 ≤ n) :
    ∃ a c F, 0 < c ∧ 0 ≤ a ∧ n*c ≤ a*k ∧ Affine p q (times a (normal t)) F ∧
      Fits l c F ∧ Locked p q t l F c := by
  obtain ⟨f,af,lf⟩ := mem
  let P := fun (z : Int × Int × Signed) =>
    0 < z.2.1 ∧ 0 ≤ z.1 ∧ n*z.2.1 ≤ z.1*k ∧
      Affine p q (times z.1 (normal t)) z.2.2 ∧ Fits l z.2.1 z.2.2
  let u := fun (z : Int × Int × Signed) => freeCount p q l z.2.1 z.2.2
  obtain ⟨⟨a,c,F⟩,⟨hc,ha,ge,ag,lg⟩,low⟩ := min_at P u (n,k,f) ⟨hk,hn,Int.le_refl _,af,lf⟩
  dsimp only [u,P] at *
  refine ⟨a,c,F,hc,ha,ge,ag,lg,?_⟩
  intro j H hj ah same
  obtain ⟨M,N,hM,hN,fit,lt⟩ := step_to_wall fr.hp fr.hq pl ag lg ah (fr.nonzero hj) same
  have good := ag.wall ah M N
  rw [scalar_mix] at good
  have adv : n*(M*c) ≤ (M*a+N*j)*k := by
    have le := Int.mul_le_mul_of_nonneg_left ge (Int.le_of_lt hM)
    have add := Int.mul_pos (Int.mul_pos hN hj) hk
    calc
      _ = M*(n*c) := by grind
      _ ≤ M*(a*k) := le
      _ = M*a*k := by grind
      _ ≤ _ := by rw [Int.add_mul]; omega
  have pos : 0 ≤ M*a+N*j := by
    have := Int.mul_nonneg (Int.le_of_lt hM) ha
    have := Int.mul_pos hN hj
    omega
  exact Nat.not_le_of_gt lt (low (_,_,_) ⟨Int.mul_pos hM hc,pos,adv,good,fit⟩)

structure Mark (b : Field) (p q : Nat) (t : Site) (n k : Int) (l : Template) (F : Signed)
    : Prop where
  pos : 0 < k
  nonneg : 0 ≤ n
  periodic : TPeriodic p q l
  valid : Valid b l
  aff : Affine p q (times n (normal t)) F
  fit : Fits l k F
  band : Band b p q t (fun x => F x/k)
  lock : Locked p q t l F k

theorem Mark.attain (mk : Mark b p q t n k l F) (hp : 0 < p) (hq : 0 < q) :
    Attain b p q t n k := ⟨_,mk.band,(mk.aff.rate hp hq).floor mk.pos⟩

theorem Mark.compare (mk : Mark b p q t n k l F) (other : Mark b p q t a d l' H)
    (hp : 0 < p) (hq : 0 < q) (grad : GradientBound b D)
    (eq : key p q D l k F = key p q D l' d H) : a*k ≤ n*d := by
  have bd := mk.band.local.slope grad
  have same := key_fixed mk.periodic other.periodic hp hq mk.aff other.aff mk.fit mk.pos bd eq
  have aff := (other.aff.scale k).add (mk.aff.scale (-d))
  rw [scalar_mix] at aff
  apply Int.le_of_not_gt; intro bad
  apply mk.lock _ _ _ aff same
  rw [Int.neg_mul,Int.mul_comm k a,Int.mul_comm d n]; omega

theorem Pass.mark (pass : Pass b p q t n k) (fr : Frame p q t s) (hb : Stable b)
    (hk : 0 < k) (hn : 0 ≤ n) (atn : Attain b p q t n k) :
    ∃ a c l F, Mark b p q t a c l F ∧ n*c < a*k := by
  obtain ⟨j,d,l,pl,vl,hd,hj,gap,mem,out,att⟩ := pass.improve hb fr.hp fr.hq hk hn atn
  obtain ⟨a,c,F,hc,ha,le,af,fl,lock⟩ := out.lock fr pl hd hj
  have gt : n*c < a*k := by
    apply Int.lt_of_not_ge; intro h
    exact Int.not_le_of_gt gap (fraction_trans hd hc hk le h)
  obtain ⟨f,al,ll⟩ := mem
  have bf := att.before hb fr.hp fr.hq al ll vl hk hd hn gap
  have bg := bf.propagate_floor fr.hp fr.hq al af ll fl vl hk hc ha gt
  exact ⟨a,c,l,F,⟨hc,ha,pl,vl,af,fl,bg,lock⟩,gt⟩

end Arena.Slope
