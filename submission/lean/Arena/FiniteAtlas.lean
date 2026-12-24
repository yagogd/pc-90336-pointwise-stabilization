import Arena.AltAtlasBound
import Arena.FinitePinsOracle

/-! Clipped projections and periodic residues define a finite partition
of the plane. Table lookup is total even for inconsistent or incomplete
tables. A larger clipping depth resolves every one-step query. -/

namespace Arena.Finite

open Alt

variable {ns : List Site} {p q P Q D M : Nat} {b v : Field} {x y : Site}

def sameTest (ns : List Site) (P Q D : Nat) (x y : Site) : Bool :=
  decide (residue x.1 P = residue y.1 P) && decide (residue x.2 Q = residue y.2 Q) &&
    ns.all (fun n => decide (clip D (projection n x) = clip D (projection n y)))

theorem sameTest_iff : sameTest ns P Q D x y = true ↔ Same ns P Q D x y := by
  simp only [sameTest,Same,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]

def atlasRead (ns : List Site) (P Q D : Nat) (t : List (Site × Nat)) : Field :=
  fun x => t.foldr (fun r k => bif sameTest ns P Q D x r.1 then r.2 else k) 0

theorem atlasRead_atlas (ns : List Site) (P Q D : Nat) (t : List (Site × Nat)) :
    Atlas ns P Q D (atlasRead ns P Q D t) := by
  intro x y h
  induction t with
  | nil => rfl
  | cons a t ih =>
    have eq : sameTest ns P Q D x a.1 = sameTest ns P Q D y a.1 := by
      apply Bool.eq_iff_iff.mpr
      rw [sameTest_iff,sameTest_iff]
      exact ⟨fun k => h.symm.trans k,fun k => h.trans k⟩
    change (bif sameTest ns P Q D x a.1 then a.2 else atlasRead ns P Q D t x) =
      (bif sameTest ns P Q D y a.1 then a.2 else atlasRead ns P Q D t y)
    rw [eq,ih]

theorem atlasRead_complete (h : Atlas ns P Q D v) (s : List Site)
    (matchAt : ∃ y ∈ s, Same ns P Q D x y) :
    atlasRead ns P Q D (s.map (fun y => (y,v y))) x = v x := by
  induction s with
  | nil => simp at matchAt
  | cons a s ih =>
    change (bif sameTest ns P Q D x a then v a else
      atlasRead ns P Q D (s.map (fun y => (y,v y))) x) = v x
    cases e : sameTest ns P Q D x a with
    | true => exact (h x a (sameTest_iff.mp e)).symm
    | false =>
      obtain ⟨y,hy,k⟩ := matchAt
      rcases List.mem_cons.mp hy with rfl|hy
      · exact False.elim (Bool.false_ne_true (e.symm.trans (sameTest_iff.mpr k)))
      · exact ih ⟨y,hy,k⟩

def atlasAll (ns : List Site) (P Q D : Nat) (test : Site → Bool) : Bool :=
  (fortSquare (atlasBound ns P Q D)).all test

theorem atlasEvery (hP : 0 < P) (hQ : 0 < Q) {prop : Site → Prop}
    (inv : ∀ x y, Same ns P Q D x y → prop y → prop x) :
    (∀ x ∈ fortSquare (atlasBound ns P Q D), prop x) ↔ ∀ x, prop x := by
  constructor
  · intro test x
    obtain ⟨y,small,same⟩ := representative ns hP hQ D x
    apply inv x y same
    exact test y ((mem_fortSquare ..).mpr (by unfold radius at small; omega))
  · exact fun h x _ => h x

theorem atlasAll_iff (hP : 0 < P) (hQ : 0 < Q) {test : Site → Bool}
    (inv : ∀ x y, Same ns P Q D x y → test x = test y) :
    atlasAll ns P Q D test = true ↔ ∀ x, test x = true := by
  rw [atlasAll,List.all_eq_true]
  exact atlasEvery hP hQ (fun x y h hy => (inv x y h).trans hy)

theorem residue_translate {a b : Int} (hp : 0 < p) (h : residue a p = residue b p) (z : Int) :
    residue (a+z) p = residue (b+z) p := by
  have eq (w : Int) : residue (w+z) p = residue ((residue w p : Int)+z) p := by
    conv => lhs; arg 1; rw [← residue_expand w hp, Int.add_right_comm]
    simp only [residue,Int.add_mul_emod_self_right]
  rw [eq,eq b,h]

theorem residue_refine {a b : Int} (hP : 0 < P) (div : p ∣ P) (h : residue a P = residue b P) :
    residue a p = residue b p := by
  obtain ⟨k,hk⟩ := div
  have eq (w : Int) : residue w p = residue (residue w P) p := by
    have e : (P:Int) = (k:Int)*p := by rw [hk,Nat.mul_comm,Int.natCast_mul]
    conv =>
      lhs; arg 1
      rw [← residue_expand w hP,e,← Int.mul_assoc]
    simp only [residue,Int.add_mul_emod_self_right]
  rw [eq,eq b,h]

theorem projection_size (n z : Site) :
    (projection n z).natAbs ≤ radius n * radius z := by
  have h := Int.natAbs_add_le (n.1*z.1) (n.2*z.2)
  rw [Int.natAbs_mul,Int.natAbs_mul] at h
  unfold projection radius
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

end Arena.Finite

namespace Arena.Alt

open Finite

variable {ns : List Site} {p q P Q D M : Nat} {b v : Field} {x y : Site}

theorem Atlas.to_table (h : Atlas ns P Q D v) (hP : 0 < P) (hQ : 0 < Q) :
    ∃ t, v = atlasRead ns P Q D t := by
  let s := fortSquare (atlasBound ns P Q D)
  refine ⟨s.map (fun y => (y,v y)),?_⟩
  funext x
  obtain ⟨y,small,same⟩ := representative ns hP hQ D x
  exact (atlasRead_complete h s
    ⟨y,(mem_fortSquare ..).mpr (by unfold radius at small; omega),same⟩).symm

theorem Same.divide (h : Same ns P Q D x y) (hP : 0 < P) (hQ : 0 < Q)
    (dp : p ∣ P) (dq : q ∣ Q) : Same ns p q D x y :=
  ⟨residue_refine hP dp h.1,residue_refine hQ dq h.2.1,h.2.2⟩

theorem Same.background (h : Same ns P Q D x y) (hP : 0 < P) (hQ : 0 < Q)
    (per : Axial b P Q) : b x = b y := by
  rw [← per.reduce hP hQ x,← per.reduce hP hQ y,h.1,h.2.1]

theorem Same.translate (h : Same ns P Q M x y) (hP : 0 < P) (hQ : 0 < Q)
    (z : Site) (bound : D + atlasSize ns * radius z ≤ M) :
    Same ns P Q D (shift x z) (shift y z) := by
  refine ⟨residue_translate hP h.1 z.1,residue_translate hQ h.2.1 z.2,?_⟩
  intro n hn
  have k := h.2.2 n hn
  have size := Nat.le_trans (projection_size n z)
    (Nat.mul_le_mul_right _ (atlasSize_le hn))
  rw [projection_shift,projection_shift]
  unfold clip at k ⊢
  omega

theorem Same.incomes (h : Same ns P Q (D + atlasSize ns) x y)
    (hP : 0 < P) (hQ : 0 < Q) (av : Atlas ns P Q D v) :
    incoming v x = incoming v y := by
  have atStep (z : Site) (unit : radius z = 1) :
      v (shift x z) = v (shift y z) :=
    av _ _ (h.translate hP hQ z (by rw [unit,Nat.mul_one]; exact Nat.le_refl _))
  have a : v (E x) = v (E y) := by simpa [shift,E,O] using atStep (E O) (by decide)
  have c : v (W x) = v (W y) := by
    simpa [shift,W,O,Int.sub_eq_add_neg] using atStep (W O) (by decide)
  have d : v (N x) = v (N y) := by simpa [shift,N,O] using atStep (N O) (by decide)
  have e : v (S x) = v (S y) := by
    simpa [shift,S,O,Int.sub_eq_add_neg] using atStep (S O) (by decide)
  rw [incoming,incoming,a,c,d,e]

theorem Atlas.stabilizer_iff (av : Atlas ns P Q D v) (hP : 0 < P) (hQ : 0 < Q)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) :
    (∀ x ∈ fortSquare (atlasBound ns (P*p) (Q*q) (D+atlasSize ns)),
      b x + incoming v x ≤ 4*v x+3) ↔ Stabilizer b v := by
  have pp := Nat.mul_pos hP hp
  have qq := Nat.mul_pos hQ hq
  apply atlasEvery pp qq
  intro x y same test
  have base := (same.divide pp qq (Nat.dvd_mul_left p P) (Nat.dvd_mul_left q Q)).background hp hq per
  have inside := same.divide pp qq (Nat.dvd_mul_right P p) (Nat.dvd_mul_right Q q)
  have center := av x y (inside.weaken (fun _ hx => hx) (Nat.le_add_right ..))
  rw [base,inside.incomes hP hQ av,center]
  exact test

end Arena.Alt
