import Arena.AltAtlasLeast
import Arena.FiniteAtlas
import Arena.FinitePatch

/-! Any finite set of prescribed values of an upper solution can be
preserved, up to a common additive constant, by a table upper solution.
The additional one-sided comparison makes this sufficient for deposits. -/
namespace Arena.Alt
open Arena.Point

def Repair (b : Field) : Prop :=
  ∀ (u : Field), Stabilizer b u → ∀ S : List Site,
    ∃ (ns : List Site) (P Q D C : Nat) (v : Field), 0 < P ∧ 0 < Q ∧ Atlas ns P Q D v ∧
      Stabilizer b v ∧ (∀ x, v x ≤ u x+C) ∧ ∀ x ∈ S, v x = u x+C

variable {b c u v : Field} {p q P Q D : Nat} {ns : List Site}

theorem repair_recurrent (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hb : Stable b) (rec' : Recurrent b) : Repair b := by
  intro u hu S
  let g (x : Site) := if x ∈ S then u x else 0
  obtain ⟨K,bound⟩ := bound_list u S
  have small (x : Site) : g x ≤ K := by
    unfold g
    split
    next h => exact bound _ h
    next => exact Nat.zero_le _
  obtain ⟨w,least,_,hi⟩ := obstacle_bounded hb small
  have support (x : Site) (nz : g x ≠ 0) : x ∈ S :=
    Classical.byContradiction fun h => nz (by simp [g,h])
  obtain ⟨ns,P,D,pos,av⟩ := atlas_least hp hq per hb rec' least hi support
  have low (x : Site) : w x ≤ u x := least.2 u ⟨hu,fun _ => by unfold g; split <;> omega⟩ x
  refine ⟨ns,P,P,D,0,w,pos,pos,av,least.1.1,low,?_⟩
  intro x hx
  exact Nat.le_antisymm (low _) (by simpa [g,hx] using least.1.2 x)

theorem Atlas.add_periodic (h : Atlas ns P Q D u) (hP : 0 < P) (hQ : 0 < Q)
    (hp : 0 < p) (hq : 0 < q) (per : Axial v p q) :
    Atlas ns (P*p) (Q*q) D (fun x => v x + u x) := by
  intro x y same
  have a := Nat.mul_pos hP hp
  have d := Nat.mul_pos hQ hq
  have e := (same.divide a d (Nat.dvd_mul_left p P) (Nat.dvd_mul_left q Q)).background hp hq per
  have f := h x y (same.divide a d (Nat.dvd_mul_right P p) (Nat.dvd_mul_right Q q))
  exact congrArg₂ Nat.add e f

theorem repair_controlled (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hb : Stable b) (ctl : Controlled b D) : Repair b := by
  obtain ⟨c,v,pv,small,rep,hc,rec'⟩ := recurrent_normalization hb per ctl
  have pc := residual_axial per pv
  rw [rep.residual] at pc
  intro u hu S
  have moved := Finite.transport rep small hu
  obtain ⟨ns,P,Q,J,C,w,a,d,av,hw,hi,hit⟩ := repair_recurrent hp hq pc hc rec' _ moved S
  refine ⟨ns,P*p,Q*q,J,D+C,_,Nat.mul_pos a hp,Nat.mul_pos d hq,
    av.add_periodic a d hp hq pv,Finite.liftStabilizer rep hw,?_,?_⟩
  · intro x
    have := small x
    have := hi x
    omega
  · intro x hx
    have := small x
    have := hit x hx
    omega

theorem Repair.list (repair : Repair b) (xs : List (Site × Nat)) (S : List Site)
    {u : Field} (hu : Stabilizer (deposit b xs) u) :
    ∃ (ns : List Site) (P Q D C : Nat) (v : Field), 0<P ∧ 0<Q ∧ Atlas ns P Q D v ∧
      Stabilizer (deposit b xs) v ∧ ∀ x ∈ S, v x = u x+C := by
  have hb : Stabilizer b u :=
    fun x => Nat.le_trans (Nat.add_le_add_right (deposit_le b xs x) _) (hu x)
  obtain ⟨ns,P,Q,D,C,v,hp,hq,av,hv,low,eq⟩ := repair u hb (S ++ xs.map Prod.fst)
  refine ⟨ns,P,Q,D,C,v,hp,hq,av,?_,fun x h => eq x (List.mem_append_left _ h)⟩
  intro x
  by_cases pin : x ∈ xs.map Prod.fst
  · have := eq x (List.mem_append_right _ pin)
    have := low (E x)
    have := low (W x)
    have := low (N x)
    have := low (Arena.S x)
    have := hu x
    simp only [incoming] at *
    omega
  · rw [deposit_outside b xs x (fun a h e => pin (List.mem_map.mpr ⟨a,h,e⟩))]
    exact hv x

end Arena.Alt
