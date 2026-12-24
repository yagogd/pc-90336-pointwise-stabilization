import Arena.TiltStrip

/-! A one-sided trace at infinity. No eventual periodicity of the input is assumed. -/
namespace Arena.Slope

/-- An upper trace records a limit superior for each translated sequence. -/
structure Trace (h : Signed) (t : Site) (g : Signed) : Prop where
  stop : ∀ x, ∃ n : Nat, ∀ k : Nat, n ≤ k → h (shift x (times k t)) ≤ g x
  hit : ∀ x, ∀ n : Nat, ∃ k : Nat, n ≤ k ∧ h (shift x (times k t)) = g x

variable {b : Field} {h g : Signed} {t : Site} {D : Nat}

theorem finite_limsup (a : Nat → Int) (L K : Int) (lo : ∀ i, L ≤ a i) (hi : ∀ i, a i ≤ K) :
    ∃ c : Int, (∃ n : Nat, ∀ i ≥ n, a i ≤ c) ∧ ∀ n : Nat, ∃ i ≥ n, a i = c := by
  have mx (n : Nat) := intMax (fun i => n ≤ i) a n (Nat.le_refl _) K (fun i _ => hi i)
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice mx
  obtain ⟨n,_,min⟩ := min_at (fun _ : Nat => True) (fun j => (a (f j)-L).toNat) 0 trivial
  refine ⟨a (f n),⟨n,(hf n).2⟩,fun j => ?_⟩
  let k := max j n
  have hk := (hf k).1
  have le := (hf n).2 (f k) (by unfold k at *; omega)
  have := min k trivial
  have := lo (f n); have := lo (f k)
  exact ⟨f k,by unfold k at *; omega,by omega⟩

theorem trace_exists {L K : Int} (lo : ∀ x, L ≤ h x) (hi : ∀ x, h x ≤ K) (t : Site) :
    ∃ g, Trace h t g := by
  have ex (x : Site) := finite_limsup (fun i => h (shift x (times i t))) L K
    (fun _ => lo _) (fun _ => hi _)
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ex
  exact ⟨g,fun x => (hg x).1,fun x => (hg x).2⟩

theorem Trace.upper (ht : Trace h t g) {x : Site} {K : Int}
    (hK : ∃ n : Nat, ∀ k : Nat, n ≤ k → h (shift x (times k t)) ≤ K) : g x ≤ K := by
  obtain ⟨n,hn⟩ := hK
  obtain ⟨k,hk,e⟩ := ht.hit x n
  rw [← e]; exact hn k hk

theorem Trace.eq_of_hit (ht : Trace h t g) (x : Site) {K : Int}
    (hK : ∀ n : Nat, ∃ k : Nat, n ≤ k ∧ K ≤ h (shift x (times k t))) : K ≤ g x := by
  obtain ⟨n,hn⟩ := ht.stop x
  obtain ⟨k,hk,e⟩ := hK n
  exact Int.le_trans e (hn k hk)

theorem Trace.period (ht : Trace h t g) : Cyl t g := by
  intro x
  have eq (k : Nat) : shift (shift x t) (times k t) = shift x (times (↑(k+1)) t) := by
    rw [shift_assoc,Int.natCast_succ,times_add,times_one,shift_comm t]
  apply Int.le_antisymm
  · obtain ⟨n,hn⟩ := ht.stop x
    exact ht.upper ⟨n,fun k hk => by rw [eq]; exact hn _ (by omega)⟩
  · apply ht.eq_of_hit
    intro n
    obtain ⟨k,hk,e⟩ := ht.hit x (n+1)
    refine ⟨k-1,by omega,?_⟩
    rw [eq,show k-1+1=k by omega,e]
    exact Int.le_refl _

theorem Trace.on_ball (ht : Trace h t g) (r : Nat) :
    ∃ n : Nat, ∀ k : Nat, n ≤ k → ∀ x, radius x ≤ r → h (shift x (times k t)) ≤ g x :=
  finite_sync_ball (fun x k => h (shift x (times k t)) ≤ g x) ht.stop r

theorem Trace.good (ht : Trace h t g) (hb : Period b t) (hh : Good b h) : Good b g := by
  intro x
  obtain ⟨n,hn⟩ := ht.on_ball (radius x+1)
  obtain ⟨k,hk,e⟩ := ht.hit x n
  exact ((hh.move (period_multiple hb k)) x).lift e.symm
    (fun y he => hn k hk y (radius_adj he))

theorem Trace.physical (ht : Trace h t g) (hb : Period b t) (hh : Physical b h) :
    Physical b g := by
  obtain ⟨K,hK⟩ := hh.2
  exact ⟨ht.good hb hh.1,K,fun _ => ht.upper ⟨0,fun _ _ => hK _⟩⟩

theorem Trace.slope (ht : Trace h t g) (hh : SlopeBound h D) : SlopeBound g D := by
  intro x y he
  obtain ⟨n,hn⟩ := ht.stop x
  apply ht.upper
  exact ⟨n,fun k hk => Int.le_trans (hh _ _ (adj_shift he _)) (Int.add_le_add_right (hn k hk) _)⟩

theorem Cyl.neg (hc : Cyl t h) : Cyl (-t.1,-t.2) h := by
  intro x
  simpa only [times,Int.neg_mul,Int.one_mul] using hc.multiple (-1) x

theorem Cyl.plus (hc : Cyl t h) (c : Int) : Cyl t (fun x => h x + c) :=
  fun x => congrArg (· + c) (hc x)

theorem Cyl.hold (hc : Cyl t h) : Cyl t (fun x => h x - h O) :=
  fun x => congrArg (· - h O) (hc x)

end Arena.Slope
