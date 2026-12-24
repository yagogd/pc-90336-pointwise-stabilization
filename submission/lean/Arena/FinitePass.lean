import Arena.FiniteMember
import Arena.TiltRise

/-! Exact decision of the cylinder pass condition for a fixed rational
rate. The two orientations use one and the same base profile. The auxiliary
rates and profiles have no prescribed denominator. -/

namespace Arena.Finite

open Slope

variable {b : Field} {p q : Nat} {t v : Site} {n k e : Int} {l m : Template}

def roomRows (t : Site) (n k e : Int) : Linear.System :=
  Linear.eq (Linear.var 0) (Linear.scale (normal t).1 (Linear.var 2)) ++
  Linear.eq (Linear.var 1) (Linear.scale (normal t).2 (Linear.var 2)) ++
  [Linear.le (Linear.const 0) (Linear.var 2),
   Linear.lt (Linear.const 0) (Linear.scale e (Linear.sub
     (Linear.scale k (Linear.var 2)) (Linear.const n)))]

theorem roomRows_spec (t : Site) (n k e : Int) :
    Encodes (roomRows t n k e) (fun d v a =>
      v = times a (normal t) ∧ 0 ≤ a ∧ 0 < e*(a*k-n*d)) := by
  intro d u
  unfold roomRows
  rw [Linear.holds_append,Linear.holds_append,Linear.holds_eq,Linear.holds_eq]
  simp [speed,times,Int.mul_comm (u 2),and_assoc]

def Stretch (b : Field) (p q : Nat) (t : Site) (n k e : Int) (l : Template) : Prop :=
  Valid b l ∧ ∃ a c : Int, 0 < c ∧ 0 ≤ a ∧ 0 < e*(a*k-n*c) ∧ Member p q l (times a (normal t)) c

def stretchTest (b : Field) (p q : Nat) (t : Site) (n k e : Int) (l : Template) : Bool :=
  validTest b p q l && memberTest p q l (roomRows t n k e)

theorem stretchTest_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hl : TPeriodic p q l) (t : Site) (n k e : Int) :
    stretchTest b p q t n k e l = true ↔ Stretch b p q t n k e l := by
  rw [stretchTest,Bool.and_eq_true,validTest_iff hp hq per hl,
    memberTest_iff hp hq hl (roomRows_spec t n k e)]
  constructor
  · rintro ⟨hl,d,w,a,hd,⟨rfl,ha,ge⟩,mem⟩
    exact ⟨hl,a,d,hd,ha,ge,mem⟩
  · rintro ⟨hl,a,d,hd,ha,ge,mem⟩
    exact ⟨hl,d,_,a,hd,⟨rfl,ha,ge⟩,mem⟩

theorem Stretch.room {f : Signed} (h : Stretch b p q t n k e l)
    (hl : TPeriodic p q l) (hf : Fits l k f) : Room b p q t f n k e := by
  obtain ⟨valid,a,c,hc,ha,side,mem⟩ := h
  exact ⟨l,a,c,hl,valid,hf,hc,ha,side,mem⟩

theorem Stretch.transfer (h : Stretch b p q t n k e l) (same : SameEdges l m) :
    Stretch b p q t n k e m := by
  obtain ⟨valid,a,c,hc,ha,side,mem⟩ := h
  exact ⟨same.valid valid,a,c,hc,ha,side,same.member mem⟩

theorem room_scan {D : Nat} {f : Signed} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (ha : Affine p q v f) (hv : (radius v : Int) ≤ k*D)
    (room : Room b p q t f n k e) {test : Template → Bool}
    (ok : ∀ l, TPeriodic p q l → Stretch b p q t n k e l → Fits l k f → test l = true) :
    templateScan p q (Scaled.limit p q D) test = true := by
  obtain ⟨l,a,c,hl,valid,fit,hc,pa,side,mem⟩ := room
  have st : Stretch b p q t n k e l := ⟨valid,a,c,hc,pa,side,mem⟩
  exact templateScan_full hp hq hk ha hv hl valid fit
    (fun m per same => ok m per (st.transfer same) (same.fits fit))

def passTest (b : Field) (p q : Nat) (t : Site) (n k : Int) : Bool :=
  let v := times n (normal t)
  let B := Scaled.limit p q (radius v)
  templateScan p q B fun l =>
    stretchTest b p q t n k 1 l &&
    if n = 0 then commonTest p q v k l l else
      templateScan p q B fun m =>
        stretchTest b p q t n k (-1) m && commonTest p q v k l m

theorem passTest_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (t : Site) (n : Int) (hk : 0 < k) : passTest b p q t n k = true ↔ Pass b p q t n k := by
  let v := times n (normal t)
  have bd : (radius v : Int) ≤ k * radius v := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg (radius v))
    rwa [Int.one_mul] at this
  unfold passTest
  constructor
  · intro test
    obtain ⟨l,hl,result⟩ := templateScan_sound test
    rw [Bool.and_eq_true,stretchTest_iff hp hq per hl] at result
    obtain ⟨stretch,rest⟩ := result
    split at rest
    · rename_i hn
      obtain ⟨f,ha,fit,_⟩ := (commonTest_iff hp hq hl hl _ _).mp rest
      exact ⟨f,ha,stretch.room hl fit,.inl hn⟩
    · obtain ⟨m,hm,part⟩ := templateScan_sound rest
      rw [Bool.and_eq_true,stretchTest_iff hp hq per hm,commonTest_iff hp hq hl hm] at part
      obtain ⟨other,f,ha,fl,fm⟩ := part
      exact ⟨f,ha,stretch.room hl fl,.inr (other.room hm fm)⟩
  · rintro ⟨f,ha,up,down⟩
    refine room_scan hp hq hk ha bd up ?_
    intro l hl st fl
    rw [Bool.and_eq_true,stretchTest_iff hp hq per hl]
    refine ⟨st,?_⟩
    split
    · exact (commonTest_iff hp hq hl hl _ _).mpr ⟨f,ha,fl,fl⟩
    · rename_i ne
      refine room_scan hp hq hk ha bd (down.resolve_left ne) ?_
      intro m hm st' fm
      rw [Bool.and_eq_true,stretchTest_iff hp hq per hm,commonTest_iff hp hq hl hm]
      exact ⟨st',f,ha,fl,fm⟩

end Arena.Finite
