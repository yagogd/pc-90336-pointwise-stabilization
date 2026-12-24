import Arena.AltTraceActivation
import Arena.PinCompare

/-! Common shape refinement and common window for a finite collection of
plain-panel activation patterns. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

variable {b : Field} {p q P Q D J K k : Nat} {cs : List RayCode} {ns V : List Site}
    {H : Signed} {L : List Panel} {Ls : List (List Panel)}

theorem base_uniform (u : ∀ e ∈ L, Uniform ns P Q D (fun x => decide (H x = e.f x + e.m))) :
    Uniform ns P Q D (base H L) := by
  induction L with
  | nil => exact uniform_constant _ _ _ _ false
  | cons e L ih =>
    exact (u _ List.mem_cons_self).combine (ih fun _ m => u _ (.tail _ m)) (· || ·)

theorem base_tabular (hp : 0 < p) (hq : 0 < q) (sh : Shape V (p*q) H)
    (af : ∀ e ∈ L, Affine p q e.v e.f) : Tabular (base H L) := by
  obtain ⟨ns,P,Q,D,hP,hQ,u⟩ := Tabular.simultaneous L
    (fun e x => decide (H x = e.f x + e.m)) (fun e mem => sh.equal hp hq (af _ mem) e.m)
  exact ⟨ns,P,Q,D,hP,hQ,base_uniform u⟩

theorem Coded.plain (code : Coded p q V cs) (per : Axial b p q) (pl : HasPlane V)
    (grad : GradientBound b J) (near : NearHull p q V H K) (ph : Phases b p q J V H)
    (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns (lifted p q V) P Q D k H)
    (u : Uniform ns P Q D (base H L)) (loc : Local b H)
    (join : ∀ e ∈ L, Joinable b p q V H e) (A : Nat) :
    ∃ M : Nat, ∀ B ≥ M, ∀ t : Table,
      let bits := mask ns P Q D A (rays p q cs) (base H L) t
      tryMatch b p q cs B ns (lifted p q V) P Q D A H (base H L) bits = true →
      ∃ U, Local b U ∧ Exterior (fun x => U x = marked H bits x) := by
  obtain ⟨_,bound⟩ := joined_near join near
  exact code.masks per pl grad bound (ph.joined join) hp hq s u (joined_local join loc)
    (joined_base join) A

theorem Coded.family (code : Coded p q V cs) (per : Axial b p q) (pl : HasPlane V)
    (grad : GradientBound b J) (near : NearHull p q V H K) (ph : Phases b p q J V H)
    (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns (lifted p q V) P Q D k H)
    (u : ∀ L ∈ Ls, Uniform ns P Q D (base H L)) (loc : Local b H)
    (join : ∀ L ∈ Ls, ∀ e ∈ L, Joinable b p q V H e) (A : Nat) :
    ∃ M : Nat, ∀ B ≥ M, ∀ L ∈ Ls, ∀ t : Table,
      let bits := mask ns P Q D A (rays p q cs) (base H L) t
      tryMatch b p q cs B ns (lifted p q V) P Q D A H (base H L) bits = true →
      ∃ U, Local b U ∧ Exterior (fun x => U x = marked H bits x) := by
  let Ok (L : List Panel) (B : Nat) := ∀ t : Table,
    let bits := mask ns P Q D A (rays p q cs) (base H L) t
    tryMatch b p q cs B ns (lifted p q V) P Q D A H (base H L) bits = true →
    ∃ U, Local b U ∧ Exterior (fun x => U x = marked H bits x)
  have ex (L : List Panel) : ∃ M : Nat, ∀ B ≥ M, L ∈ Ls → Ok L B := by
    by_cases mem : L ∈ Ls
    · obtain ⟨M,ok⟩ := code.plain per pl grad near ph hp hq s (u _ mem) loc (join _ mem) A
      exact ⟨M,fun B big _ => ok B big⟩
    exact ⟨0,fun _ _ h => False.elim (mem h)⟩
  obtain ⟨M,ok⟩ := Slope.finite_sync (fun L B => L ∈ Ls → Ok L B) ex Ls
  exact ⟨M,fun B big L m => ok B big L m m⟩

#print axioms Coded.plain
#print axioms Coded.family
end Arena.Alt.Trace
