import Arena.FinitePhase
import Arena.TiltMax
import Arena.Lists

/-! A finite reduction for lists to capped envelopes of the background.
The origin is included as an extra pin, even with no mass there. Shifting
a physical witness to height D*R at this pin bounds all pin heights
between 0 and 2*D*R. No minimum-positive-mass or nonempty-list hypothesis
is needed. No computability of the envelope itself is asserted. -/

namespace Arena.Finite

open Slope

variable {b a : Field} {xs : List (Site × Nat)} {pins : List Site} {D : Nat}
  {h g : Signed} {x : Site}

def sources (xs : List (Site × Nat)) : List Site := O :: xs.map Prod.fst

def sourceRadius (xs : List (Site × Nat)) : Nat := (xs.map (fun p => radius p.1)).sum

def Capped (pins : List Site) (a : Field) (h : Signed) : Prop :=
  ∀ x ∈ pins, h x ≤ a x

structure PinnedEnvelope (b : Field) (pins : List Site) (a : Field) (h : Signed) : Prop where
  localize : Local b h
  ceiling : Capped pins a h
  major : ∀ g, Physical b g → Capped pins a g → ∀ x, g x ≤ h x

def SourcePass (b : Field) (xs : List (Site × Nat)) (a : Field) (h : Signed) : Prop :=
  ∀ x ∈ sources xs, h x = a x ∧ At (deposit b xs) h x

def pinTables (xs : List (Site × Nat)) (D : Nat) :=
  labelTables (2 * (D * sourceRadius xs)) (sources xs)

theorem origin_pin (xs : List (Site × Nat)) : O ∈ sources xs := .head _

private theorem source_radius {p : Site × Nat} (hp : p ∈ xs) :
    radius p.1 ≤ sourceRadius xs := by
  induction xs with
  | nil => simp at hp
  | cons i l ih =>
    simp only [sourceRadius,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih hp) (Nat.le_add_left ..)

theorem sources_bound (hx : x ∈ sources xs) : radius x ≤ sourceRadius xs := by
  rcases List.mem_cons.mp hx with rfl|hx
  · simp [O,radius]
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact source_radius hp

theorem away (hx : x ∉ sources xs) : deposit b xs x = b x := by
  apply deposit_outside
  intro z hz eq
  exact hx (.tail _ (List.mem_map.mpr ⟨z,hz,eq⟩))

theorem capped_envelope (hb : Stable b) (hd : GradientBound b D) (pin : O ∈ pins)
    (a : Field) : ∃ h, PinnedEnvelope b pins a h := by
  let P := fun g : Signed => Physical b g ∧ Capped pins a g
  have zero : P (fun _ => 0) :=
    ⟨Physical.zero hb,fun x _ => by exact Int.natCast_nonneg _⟩
  have bound (x : Site) (g : Signed) (hg : P g) :
      g x ≤ (a O : Int) + (D * radius x : Nat) := by
    have := (hg.1.local.slope hd).origin x
    have := hg.2 O pin
    omega
  have peak (x : Site) := intMax P (fun g => g x) _ zero _ (bound x)
  obtain ⟨G,hG⟩ := Classical.axiomOfChoice peak
  let h := fun x => G x x
  have major (g : Signed) (hg : P g) (x : Site) : g x ≤ h x := (hG x).2 g hg
  refine ⟨h,local_maximum ?_,fun x hx => (hG x).1.2 x hx,
    fun g hg cap => major g ⟨hg,cap⟩⟩
  exact fun x => ⟨G x,(hG x).1.1.local,rfl,major _ (hG x).1⟩

theorem PinnedEnvelope.major_local (env : PinnedEnvelope b (sources xs) a h)
    (hg : Local b g) (cap : Capped (sources xs) a g) (x : Site) : g x ≤ h x := by
  obtain ⟨w,hw,eq⟩ := hg (sourceRadius xs + radius x)
  rw [← eq x (Nat.le_add_left ..)]
  apply env.major w hw
  intro y hy
  rw [eq y (Nat.le_trans (sources_bound hy) (Nat.le_add_right ..))]
  exact cap y hy

theorem PinnedEnvelope.unique (env : PinnedEnvelope b (sources xs) a h)
    (other : PinnedEnvelope b (sources xs) a g) : h = g := by
  funext x
  exact Int.le_antisymm (other.major_local env.localize env.ceiling x)
    (env.major_local other.localize other.ceiling x)

theorem SourcePass.survives (pass : SourcePass b xs a h) (loc : Local b h) :
    ¬ InfiniteAt (deposit b xs) O := by
  obtain ⟨g,hg,eq⟩ := loc (sourceRadius xs + 1)
  have legal : Physical (deposit b xs) g := by
    refine ⟨?_,hg.2⟩
    intro x
    by_cases hx : x ∈ sources xs
    · have r := sources_bound hx
      exact (pass x hx).2.lift (eq x (by omega)) (fun y e =>
        Int.le_of_eq (eq y (by have := radius_adj e; omega)).symm)
    · unfold At
      rw [away hx]
      exact hg.1 x
  obtain ⟨w,_,hw,_⟩ := legal.stabilizer
  exact fun inf => no_explosion_iff.mpr ⟨w,hw⟩ (propagates inf)

theorem PinnedEnvelope.source_pass (env : PinnedEnvelope b (sources xs) a h)
    (hg : Physical b g) (eq : ∀ x ∈ sources xs, g x = a x) (legal : Good (deposit b xs) g) :
    SourcePass b xs a h := by
  have le := env.major g hg (fun x hx => Int.le_of_eq (eq x hx))
  intro x hx
  have same := Int.le_antisymm (env.ceiling x hx) ((eq x hx) ▸ le x)
  exact ⟨same,(legal x).lift (same.trans (eq x hx).symm) (fun y _ => le y)⟩

theorem pin_witness (hd : GradientBound b D) (survives : ¬ InfiniteAt (deposit b xs) O) :
    ∃ a ∈ pinTables xs D, ∃ g, Physical b g ∧
      (∀ x ∈ sources xs, g x = a x) ∧ Good (deposit b xs) g := by
  obtain ⟨v,hv⟩ := no_explosion_iff.mp (fun h => survives (h O) : ¬ Explodes (deposit b xs))
  let M := D * sourceRadius xs
  let g : Signed := fun x => (v O : Int) + M - v x
  have hg : Physical b g := of_stabilizer (stab_mono (deposit_le b xs) hv) _
  have orig : g O = M := by dsimp [g]; omega
  have bd := hg.local.slope hd
  obtain ⟨a,ma,eq⟩ := table_exists (fun x => (g x).toNat) (2*M) (sources xs)
  refine ⟨a,ma,g,hg,?_,(of_stabilizer hv ((v O : Int)+M)).1⟩
  intro x hx
  have sm : D*radius x ≤ M := Nat.mul_le_mul_left D (sources_bound hx)
  have lo := bd.close x O
  have hi := bd.origin x
  have flip : radius (vec x O) = radius x := by simp [vec,radius,O]
  rw [flip] at lo
  rw [eq x hx]
  omega

theorem pins_iff (hb : Stable b) (hd : GradientBound b D) (xs : List (Site × Nat)) :
    ¬ InfiniteAt (deposit b xs) O ↔
      ∃ a ∈ pinTables xs D, ∃ h, PinnedEnvelope b (sources xs) a h ∧ SourcePass b xs a h := by
  constructor
  · intro hn
    obtain ⟨a,ma,g,hg,eq,legal⟩ := pin_witness hd hn
    obtain ⟨h,env⟩ := capped_envelope hb hd (origin_pin xs) a
    exact ⟨a,ma,h,env,env.source_pass hg eq legal⟩
  · rintro ⟨a,_,h,env,pass⟩
    exact pass.survives env.localize

end Arena.Finite
