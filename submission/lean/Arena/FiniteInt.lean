import Arena.Effective

/-! Primitive recursion on the very integer coding used by the PC query.
No change of Primcodable instances is required. -/

namespace Arena.Finite

open Encodable

private theorem codeP (n : Nat) : encode (Int.ofNat n) = 2*n := rfl
private theorem codeN (n : Nat) : encode (Int.negSucc n) = 2*n+1 := rfl

theorem cast_pr : Primrec (fun n : Nat => (n : Int)) :=
  Primrec.encode_iff.mp Primrec.nat_double

theorem pos_pr : Primrec Int.toNat := by
  have hc : Primrec (fun x : Int => encode x) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp hc (Primrec.const 2))
      (Primrec.const 0)).of_eq ?_
  intro x
  split <;> cases x <;> simp only [codeP, codeN] at * <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at * <;> omega

theorem negPart_pr : Primrec (fun x : Int => (-x).toNat) := by
  have hc : Primrec (fun x : Int => encode x) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2))
      (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.nat_div.comp hc (Primrec.const 2)))).of_eq ?_
  intro x
  split <;> cases x <;> simp only [codeP, codeN] at * <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at * <;> omega

theorem abs_pr : Primrec Int.natAbs :=
  (Primrec.nat_add.comp pos_pr negPart_pr).of_eq (fun _ => by omega)

theorem diff_pr : Primrec₂ (fun x y : Nat => (x:Int) - y) := by
  apply Primrec₂.encode_iff.mp
  unfold Primrec₂
  refine (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.nat_double.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.pred.comp (Primrec.nat_double.comp
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))).of_eq ?_
  rintro ⟨x,y⟩
  dsimp only
  cases h : (x : Int) - y <;> simp only [codeP, codeN, Nat.pred_eq_sub_one] <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h <;> split <;> omega

theorem neg_pr : Primrec (fun x : Int => -x) :=
  (diff_pr.comp negPart_pr pos_pr).of_eq fun _ => by omega

theorem add_pr : Primrec₂ (fun x y : Int => x + y) := by
  unfold Primrec₂
  refine (diff_pr.comp
    (Primrec.nat_add.comp (pos_pr.comp Primrec.fst) (pos_pr.comp Primrec.snd))
    (Primrec.nat_add.comp (negPart_pr.comp Primrec.fst) (negPart_pr.comp Primrec.snd))).of_eq ?_
  intro z
  dsimp only
  omega

theorem sub_pr : Primrec₂ (fun x y : Int => x - y) :=
  (add_pr.comp₂ Primrec₂.left (neg_pr.comp₂ Primrec₂.right)).of_eq fun _ _ => by omega

theorem mul_pr : Primrec₂ (fun x y : Int => x * y) := by
  unfold Primrec₂
  refine (diff_pr.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_pr.comp Primrec.fst) (pos_pr.comp Primrec.snd))
      (Primrec.nat_mul.comp (negPart_pr.comp Primrec.fst) (negPart_pr.comp Primrec.snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_pr.comp Primrec.fst) (negPart_pr.comp Primrec.snd))
      (Primrec.nat_mul.comp (negPart_pr.comp Primrec.fst) (pos_pr.comp Primrec.snd)))).of_eq ?_
  rintro ⟨x,y⟩
  have parts (t : Int) : (t.toNat : Int) - (-t).toNat = t := by omega
  have h := congrArg₂ (fun u v : Int => u * v) (parts x) (parts y)
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_sub, Int.sub_mul] at h ⊢
  omega

theorem le_pr : PrimrecRel (fun x y : Int => x ≤ y) := by
  refine (Primrec.eq.comp₂ (pos_pr.comp₂ sub_pr) (Primrec₂.const 0)).of_eq ?_
  intro x y
  omega

theorem lt_pr : PrimrecRel (fun x y : Int => x < y) := by
  refine (le_pr.swap.not).of_eq ?_
  intro x y
  simp [Function.swap]

theorem residue_pr : Primrec₂ residue := by
  unfold Primrec₂
  refine (Primrec.nat_mod.comp
      (Primrec.nat_add.comp (pos_pr.comp Primrec.fst)
        (Primrec.nat_mul.comp (negPart_pr.comp Primrec.fst)
          (Primrec.pred.comp Primrec.snd))) Primrec.snd).of_eq ?_
  rintro ⟨x,(_|p)⟩
  · simp [residue]
  · have eq : ((x.toNat + (-x).toNat * p : Nat) : Int) =
        x + ((-x).toNat : Int) * ((p+1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
    dsimp only [residue, Nat.pred_succ]
    have h := congrArg (fun z : Int => (z % ((p+1 : Nat) : Int)).toNat) eq
    simpa only [Int.add_mul_emod_self_right, ← Int.natCast_emod, Int.toNat_natCast] using h

theorem east_pr : Primrec E :=
  (add_pr.comp Primrec.fst (Primrec.const 1)).pair Primrec.snd
theorem west_pr : Primrec W :=
  (sub_pr.comp Primrec.fst (Primrec.const 1)).pair Primrec.snd
theorem north_pr : Primrec N :=
  Primrec.fst.pair (add_pr.comp Primrec.snd (Primrec.const 1))
theorem south_pr : Primrec S :=
  Primrec.fst.pair (sub_pr.comp Primrec.snd (Primrec.const 1))

theorem radius_pr : Primrec radius :=
  Primrec.nat_add.comp (abs_pr.comp Primrec.fst) (abs_pr.comp Primrec.snd)

theorem toll_pr : Primrec₂ toll := by
  have h : Primrec₂ (fun (_ : Nat × Nat) (k : Nat) => 4*k+3) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const 3)
  refine (Primrec.nat_iterate Primrec.fst Primrec.snd h).of_eq ?_
  rintro ⟨n,m⟩
  change (fun k : Nat => 4*k+3)^[n] m = toll n m
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, toll]

end Arena.Finite
