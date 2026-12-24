import Arena.Extension

/-! A single fixed shape characterizes the negative branch. This does not
remove the quantification on square sizes or on the height of the witness. -/
namespace Arena

def pyramid : Signed := fun x => 2 * (radius x : Int)

theorem pyramid_patch {b : Field} (hb : Stable b) (r : Nat) :
    LocalPatch b r pyramid := by
  intro x _
  have := hb x
  simp only [pyramid,radius,E,W,N,S,Int.natCast_add]
  omega

/-- Arbitrarily large excess over unit slope, simultaneously on a surrounding ring. -/
def Encloses (b : Field) : Prop :=
  ∀ M : Nat, ∃ (r : Nat) (p : Field), 0 < r ∧ Stabilizer b p ∧
    ∀ x, Rim r x → p x + (r+1) + M ≤ p O

theorem pyramid_encloses {b : Field} (hp : ∀ r, Realized b r pyramid) : Encloses b := by
  intro M
  obtain ⟨p,c,hs,_,h⟩ := hp (M+2)
  refine ⟨M+1,p,Nat.succ_pos _,hs,?_⟩
  intro x hx
  have eq := h x hx.1
  have h0 := h O (by simp [Box,O])
  simp only [pyramid,radius,O] at eq h0 ⊢
  simp only [Rim,Box] at hx
  omega

/-- Tilt a given stabilizer by the harmonic coordinate -x₁ inside the ring.
The minimum agrees with the unmodified outside witness on its exterior collar. -/
theorem Encloses.improve {b : Field} (h : Encloses b) {u : Field} (hu : Stabilizer b u) :
    ∃ w, Stabilizer b w ∧ w (E O) + u O + 1 ≤ w O + u (E O) := by
  obtain ⟨r,p,hr,hp,collar⟩ := h (u O)
  let a : Field := fun x => p x + (u O + (r+1))
  let t : Field := fun x => u x + p O + ((↑(r+1):Int) - x.1).toNat
  let w : Field := fun x => if Box r x then min (a x) (t x) else a x
  have ha : Stabilizer b a := stab_shift hp _
  have wt (x : Site) (hx : Box (r+1) x) : w x ≤ t x := by
    unfold w
    split
    · exact Nat.min_le_right _ _
    · rename_i hn
      have hh := collar x ⟨hx,hn⟩
      unfold a t
      unfold Box at hx
      omega
  have wa : ∀ x, w x ≤ a x := by
    intro x
    unfold w
    split <;> omega
  have coord (x : Site) (hx : Box (r+1) x) :
      (t x:Int) = ↑(u x) + ↑(p O) + (↑(r+1):Int) - x.1 := by
    unfold t
    unfold Box at hx
    omega
  have localT (x : Site) (hx : Box r x) : b x + incoming t x ≤ 4*t x + 3 := by
    have h0 := coord x (by unfold Box at *; omega)
    have h1 := coord (E x) (box_near hx (.inl rfl))
    have h2 := coord (W x) (box_near hx (.inr (.inl rfl)))
    have h3 := coord (N x) (box_near hx (.inr (.inr (.inl rfl))))
    have h4 := coord (S x) (box_near hx (.inr (.inr (.inr rfl))))
    have h5 := hu x
    simp only [E,W,N,S,incoming] at h1 h2 h3 h4 h5 ⊢
    omega
  refine ⟨w,?_,?_⟩
  · intro x
    have ha' := ha x
    have cmp := incoming_mono wa x
    by_cases hx : Box r x
    · have h1 := wt (E x) (box_near hx (.inl rfl))
      have h2 := wt (W x) (box_near hx (.inr (.inl rfl)))
      have h3 := wt (N x) (box_near hx (.inr (.inr (.inl rfl))))
      have h4 := wt (S x) (box_near hx (.inr (.inr (.inr rfl))))
      have le : incoming w x ≤ incoming t x := by unfold incoming; omega
      have ht := localT x hx
      rw [show w x = min (a x) (t x) by simp [w,hx]]
      omega
    · rw [show w x = a x by simp [w,hx]]
      omega
  · have hh : w O = p O + u O + (r+1) := by
      have ho : Box r O := by simp [Box,O]
      rw [show w O = min (a O) (t O) by simp [w,ho]]
      simp only [t,a,O]
      omega
    have h1 := wt (E O) (by simp [Box,E,O])
    have h2 := coord (E O) (by simp [Box,E,O])
    change (t (E O):Int) = ↑(u (E O)) + ↑(p O) + (↑(r+1):Int) - 1 at h2
    omega

theorem Encloses.no_explosion {b : Field} (h : Encloses b) (hb : Stable b) : ¬ Explosive b := by
  have ex (n : Nat) : Reaches b O (E O) n := by
    induction n with
    | zero => exact ⟨fun _ => 0,stable_zero hb,Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨u,hu,inc⟩ := ih
      obtain ⟨w,hw,g⟩ := h.improve hu
      exact ⟨w,hw,by omega⟩
  intro he
  obtain ⟨D,hd⟩ := (explosive_iff_drop hb).mp he
  obtain ⟨v,hv,drop⟩ := ex (D+1)
  have := hd v hv (E O) (.inl rfl)
  omega

theorem pyramid_iff {b : Field} (hb : Stable b) :
    (∀ r, Realized b r pyramid) ↔ ¬ Explosive b :=
  ⟨fun h => (pyramid_encloses h).no_explosion hb,
   fun hn r => patch_extension hb hn (pyramid_patch hb r)⟩

theorem encloses_iff {b : Field} (hb : Stable b) :
    Encloses b ↔ ¬ Explosive b :=
  ⟨fun h => h.no_explosion hb,fun h => pyramid_encloses ((pyramid_iff hb).mpr h)⟩

/-- Failure of a surrounding witness forces a linear obstruction somewhere
on every ring. Its slope is universal. -/
theorem ring_obstruction {b : Field} (hb : Stable b) :
    Explosive b ↔ ∃ M : Nat, ∀ r : Nat, 0 < r → ∀ p : Field, Stabilizer b p →
      ∃ x, Rim r x ∧ p O < p x + (r+1) + M := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro hn
    apply (encloses_iff hb).mp _ he
    intro M
    apply Classical.byContradiction
    intro hno
    apply hn
    refine ⟨M,fun r hr p hp => ?_⟩
    apply Classical.byContradiction
    intro hbad
    apply hno
    refine ⟨r,p,hr,hp,fun x hx => ?_⟩
    exact Nat.le_of_not_gt (fun hl => hbad ⟨x,hx,hl⟩)
  · rintro ⟨M,h⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨r,p,hr,hp,g⟩ := (encloses_iff hb).mpr hn M
    obtain ⟨x,hx,bad⟩ := h r hr p hp
    have := g x hx
    omega

end Arena
