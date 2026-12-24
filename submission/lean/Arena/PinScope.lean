import Arena.PointInner
import Arena.PinVertex

/-! Synchronize finite exceptional disks over the whole catalogue. A
matching tangent bit is confined to its enlarged cone at infinity. A
larger radius for the rejected changes includes all finite exceptions. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope Arena.Finite Arena.Alt

variable {b a : Field} {xs : Table} {H g h : Signed}
    {p q P Q D k N A r W : Nat} {cs : List Trace.RayCode}
    {V ms ns : List Site} {L : List Panel} {l : Selection} {bits : Region}
    {e : Panel} {z : Panel × Table} {x : Site}

theorem sync_outside {α : Type} {S : List α} {F : α → Site → Prop}
    (h : ∀ a ∈ S, Trace.Exterior (F a)) :
    Trace.Exterior (fun x => ∀ a ∈ S, F a x) := by
  induction S with
  | nil => exact ⟨0,fun _ _ _ a => by contradiction⟩
  | cons a S ih =>
    apply ((h _ List.mem_cons_self).both (ih fun _ m => h _ (.tail _ m))).imp
    intro x h z m
    rcases List.mem_cons.mp m with rfl|u
    · exact h.1
    · exact h.2 _ u

def InSector (e : Panel) (x : Site) := e.i < projection e.X x ∧ e.j < projection e.Y x

def Scope (H : Signed) (ns : List Site) (P Q D N : Nat) (L : List Panel) (r : Nat) :=
  ∀ x, r < radius x → ∀ l ∈ options ns P Q D L, ∀ z ∈ walls l,
    (∃ bits, Fits H bits z.1 (wallBit ns (wallPeriod P Q L) D N z.1 z.2)) →
    wallBit ns (wallPeriod P Q L) D N z.1 z.2 x = true → InSector z.1 x

theorem scope_exists (H : Signed) (ns : List Site) (P Q D N : Nat) (L : List Panel) :
    ∃ R, ∀ r ≥ R, Scope H ns P Q D N L r := by
  let C (z : Panel × Table) := wallBit ns (wallPeriod P Q L) D N z.1 z.2
  let F (z : Panel × Table) (x : Site) :=
    (∃ bits, Fits H bits z.1 (C z)) → C z x = true → InSector z.1 x
  have one (z : Panel × Table) : Trace.Exterior (F z) := by
    by_cases h : ∃ bits, Fits H bits z.1 (C z)
    · obtain ⟨_,R,hR⟩ := h
      exact ⟨R,fun x hx _ hz => ⟨(hR _ hx hz).1,(hR _ hx hz).2.1⟩⟩
    · exact ⟨0,fun _ _ e => False.elim (h e)⟩
  have every (l : Selection) : Trace.Exterior (fun x => ∀ z ∈ walls l, F z x) :=
    sync_outside (F:=F) (fun z _ => one z)
  obtain ⟨R,hR⟩ := sync_outside (S:=options ns P Q D L)
    (F:=fun l x => ∀ z ∈ walls l, F z x) (fun l _ => every l)
  exact ⟨R,fun r h x hx => hR x (by omega)⟩

theorem into_depth (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (mem : e ∈ L) (hx : InSector e x) (clear : ¬ Exceptions ms r x) :
    Cone e.X e.Y N x := by
  obtain ⟨mx,my,si,sj⟩ := setup.basis e mem
  have det := (setup.check e mem).1
  have nx := det_nz det
  have ny := det_nz (det_swap det)
  have := setup.big
  unfold InSector at hx
  constructor
  · exact Int.le_of_not_gt (fun low => clear (.inr ⟨e.X,mx,nx,by omega⟩))
  · exact Int.le_of_not_gt (fun low => clear (.inr ⟨e.Y,my,ny,by omega⟩))

theorem trial_base (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (clear : ¬ Exceptions ms r x) (l : Selection) (w : Table) :
    trial p q cs A ns P Q D H l w x = Trace.base H (plainList l) x := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨s,m,h⟩ := Trace.mask_restricted (show Trace.mask ns P Q D A
    (Trace.rays p q cs) (Trace.base H (plainList l)) w x ≠ _ from ne)
  have d := setup.lanes s m
  exact clear (.inr ⟨s.2,d.1,d.2,Nat.le_trans h.1 setup.broad⟩)

theorem plain_iff (e : Panel) (l : Selection) :
    e ∈ plainList l ↔ e.wall = false ∧ ∃ t, (e,t) ∈ l := by
  simp only [plainList,List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨d,t⟩,⟨m,eq⟩,rfl⟩
    exact ⟨eq,t,m⟩
  · rintro ⟨eq,t,m⟩; exact ⟨(e,t),⟨m,eq⟩,rfl⟩

theorem marked_iff (H : Signed) (l : Selection) (x : Site) :
    Trace.base H (plainList l) x = true ↔ ∃ e ∈ plainList l, e.mark H x := by
  simp only [Trace.base,List.any_eq_true,decide_eq_true_eq,Panel.mark]

theorem total_cone (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (mem : l ∈ options ns P Q D L) (z : Panel × Table) (mz : z ∈ l) (w : Table)
    (hx : Cone z.1.X z.1.Y N x) :
    totalBits ns (wallPeriod P Q L) D N (trial p q cs A ns P Q D H l w) l x = true := by
  rw [totalBits_iff]
  cases eq : z.1.wall
  · have m := (plain_iff z.1 l).mpr ⟨eq,z.2,mz⟩
    have e := (setup.check _ (option_mem mem mz)).flat _ hx
    exact .inl (Trace.mask_includes ((marked_iff H l x).mpr ⟨_,m,e⟩))
  · exact .inr ⟨z,List.mem_filter.mpr ⟨mz,eq⟩,wallBit_cone _ _ _ _ _ _ _ hx⟩

#print axioms scope_exists
#print axioms total_cone
end Arena.Pinned
