import Arena.Axes
namespace Arena

/-- Starting with forced counts, repair any violated local inequality by one emission.
This is an obstacle solver and is not the physical history of a pile with grains added. -/
def relax (b g : Field) : Nat → Field
  | 0 => g
  | t+1 => step b (relax b g t)

def Majorant (b g v : Field) : Prop := Stabilizer b v ∧ ∀ x, g x ≤ v x
def LeastMajorant (b g u : Field) : Prop :=
  Majorant b g u ∧ ∀ v, Majorant b g v → ∀ x, u x ≤ v x

theorem relax_mono (b g : Field) {s t : Nat} (h : s ≤ t) (x : Site) :
    relax b g s x ≤ relax b g t x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    rw [relax]
    unfold step
    split <;> omega

theorem relax_le {b g v : Field} (hv : Majorant b g v) (t : Nat) (x : Site) :
    relax b g t x ≤ v x := by
  induction t generalizing x with
  | zero => exact hv.2 x
  | succ t ih =>
    have h := step_mono (b:=b) (c:=b) (fun z => Nat.le_refl (b z)) ih x
    have hn : ¬enabled b v x := by
      have := hv.1 x
      unfold enabled
      omega
    simpa only [relax,step,ite_eq_right hn] using h

theorem relax_attained {b g v : Field} (hv : Majorant b g v) (x : Site) :
    ∃ t, ∀ i, relax b g i x ≤ relax b g t x := by
  obtain ⟨t,_,h⟩ := min_at (fun _ : Nat => True) (fun i => v x - relax b g i x) 0 trivial
  exact ⟨t,fun i => by have := h i trivial; have := relax_le hv t x; have := relax_le hv i x; omega⟩

theorem least_obstacle {b g v : Field} (hv : Majorant b g v) :
    ∃ u, LeastMajorant b g u ∧ ∀ x, ∃ t, u x = relax b g t x := by
  obtain ⟨T,ht⟩ := Classical.axiomOfChoice (relax_attained hv)
  let u : Field := fun x => relax b g (T x) x
  have reached : ∀ z r, T z ≤ r → relax b g r z = u z :=
    fun z r hr => Nat.le_antisymm (ht z r) (relax_mono b g hr z)
  refine ⟨u,⟨⟨?_,fun x => relax_mono b g (Nat.zero_le (T x)) x⟩,
    fun _ hw x => relax_le hw _ x⟩,fun x => ⟨T x,rfl⟩⟩
  intro x
  let r := max (T x) (max (max (T (E x)) (T (W x))) (max (T (N x)) (T (S x))))
  have hx := reached x r (by unfold r; omega)
  have hi : incoming (relax b g r) x = incoming u x := by
    unfold incoming
    rw [reached (E x) r (by unfold r; omega), reached (W x) r (by unfold r; omega),
        reached (N x) r (by unfold r; omega), reached (S x) r (by unfold r; omega)]
  have he : ¬ enabled b (relax b g r) x := by
    intro he
    have hh : relax b g (r+1) x ≤ u x := ht x (r+1)
    rw [relax,step,ite_eq_left he] at hh
    omega
  unfold enabled at he
  omega

theorem obstacle_bounded {b g : Field} {K : Nat} (hb : Stable b) (hg : ∀ x, g x ≤ K) :
    ∃ u, LeastMajorant b g u ∧ (∀ x, ∃ t, u x = relax b g t x) ∧ (∀ x, u x ≤ K) := by
  have hv : Majorant b g (fun _ => K) := ⟨by
    intro x
    have := hb x
    simp only [incoming]
    omega, hg⟩
  obtain ⟨u,h,s⟩ := least_obstacle hv
  exact ⟨u,h,s,h.2 _ hv⟩

theorem least_unique {b g u v : Field}
    (hu : LeastMajorant b g u) (hv : LeastMajorant b g v) : u = v := by
  funext x
  exact Nat.le_antisymm (hu.2 _ hv.1 x) (hv.2 _ hu.1 x)

theorem least_lipschitz {b g g' u u' : Field} {l : Nat}
    (hu : LeastMajorant b g u) (hu' : LeastMajorant b g' u')
    (h : ∀ x, g x ≤ g' x + l) (x : Site) : u x ≤ u' x + l := by
  apply hu.2 (fun z => u' z + l) _ x
  exact ⟨stab_shift hu'.1.1 _,fun z => Nat.le_trans (h z) (Nat.add_le_add_right (hu'.1.2 z) _)⟩

def pin (s : Site) (n : Nat) : Field := fun x => if x = s then n else 0
theorem pin_le (s : Site) (n : Nat) (x : Site) : pin s n x ≤ n := by unfold pin; split <;> omega

theorem pin_levels {b : Field} (hb : Stable b) (s : Site) (n : Nat) :
    ∃ u, LeastMajorant b (pin s n) u ∧ u s = n ∧ (∀ x, u x ≤ n) ∧
      ∀ x, ∃ t, u x = relax b (pin s n) t x := by
  obtain ⟨u,h,r,l⟩ := obstacle_bounded hb (pin_le s n)
  have p := h.1.2 s
  simp [pin] at p
  exact ⟨u,h,Nat.le_antisymm (l s) p,l,r⟩

theorem pin_successive {b u v : Field} {s : Site} {n : Nat}
    (hu : LeastMajorant b (pin s n) u) (hv : LeastMajorant b (pin s (n+1)) v) (x : Site) :
    u x ≤ v x ∧ v x ≤ u x + 1 := by
  exact ⟨least_lipschitz (l:=0) hu hv (by intro z; unfold pin; split <;> omega) x,
    least_lipschitz hv hu (by intro z; unfold pin; split <;> omega) x⟩

theorem reaches_iff_pin {b : Field} (hb : Stable b) (s y : Site) (d : Nat) :
    Reaches b s y d ↔ ∃ n, ∀ t, relax b (pin s n) t y + d ≤ n := by
  constructor
  · rintro ⟨v,hv,hd⟩
    have hm : Majorant b (pin s (v s)) v := by
      refine ⟨hv,?_⟩
      intro x
      unfold pin
      split
      · subst x; exact Nat.le_refl _
      · omega
    exact ⟨v s,fun t => by have := relax_le hm t y; omega⟩
  · rintro ⟨n,h⟩
    obtain ⟨u,hu,hs,_,r⟩ := pin_levels hb s n
    obtain ⟨t,ht⟩ := r y
    exact ⟨u,hu.1.1,by rw [ht,hs]; exact h t⟩

end Arena
