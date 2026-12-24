import Arena.FiniteAtlasEffective

/-! A positive certificate consists of a signed-offset-free stabilizer
specified by an atlas, plus the single natural constant matching the
prescribed heights. The stabilizer is tested on all background signatures
and separately on the actual source coordinates. -/

namespace Arena.Finite

open Alt

abbrev AtlasCode := List Site × Nat × Nat × Nat × Table × Nat

def atlasCheck (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (ns : List Site) (P Q D : Nat) (t : Table) (C : Nat) : Bool :=
  let v := atlasRead ns P Q D t
  decide (0 < P) && decide (0 < Q) &&
    check b v (fortSquare (atlasBound ns (P*p) (Q*q) (D+atlasSize ns))) &&
    check (deposit b xs) v (sources xs) &&
    (sources xs).all (fun x => decide (v x + a x = C))

def atlasYes (z : Probe) (w : AtlasCode) : Bool :=
  atlasCheck (background z.1.1) (width z.1.1) (height z.1.1) z.1.2 (lookup z.2)
    w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2

theorem atlasCheck_iff {b : Field} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (xs : Table) (a : Field)
    (ns : List Site) (P Q D : Nat) (t : Table) (C : Nat) :
    atlasCheck b p q xs a ns P Q D t C = true ↔
      0 < P ∧ 0 < Q ∧ ExactStabilizer b xs a (atlasRead ns P Q D t) C := by
  simp only [atlasCheck,Bool.and_eq_true,check_spec,List.all_eq_true,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨hP,hQ,initial,atPins,eq⟩
    have baseline := ((atlasRead_atlas ns P Q D t).stabilizer_iff hP hQ hp hq per).mp initial
    refine ⟨hP,hQ,?_,eq⟩
    intro x
    by_cases h : x ∈ sources xs
    · exact atPins x h
    · rw [away h]
      exact baseline x
  · rintro ⟨hP,hQ,hv,eq⟩
    exact ⟨hP,hQ,fun x _ => stab_mono (deposit_le b xs) hv x,fun x _ => hv x,eq⟩

theorem atlasYes_sound {z : Probe} {w : AtlasCode} (h : atlasYes z w = true) :
    Possible z := by
  unfold atlasYes at h
  rw [atlasCheck_iff (p:=width z.1.1) (q:=height z.1.1)
    (Nat.succ_pos _) (Nat.succ_pos _) (background_axial z.1.1)] at h
  exact pinPossible_iff.mpr ⟨_,_,h.2.2⟩

theorem atlasYes_complete {z : Probe} (yes : Possible z)
    (transfer : ∀ u, Stabilizer (deposit (background z.1.1) z.1.2) u →
      ∃ (ns : List Site) (P Q D C : Nat) (v : Field), 0 < P ∧ 0 < Q ∧ Atlas ns P Q D v ∧
        Stabilizer (deposit (background z.1.1) z.1.2) v ∧
        ∀ x ∈ sources z.1.2, v x = u x+C) :
    ∃ w, atlasYes z w = true := by
  obtain ⟨u,K,hu,eq⟩ := pinPossible_iff.mp yes
  obtain ⟨ns,P,Q,D,C,v,hP,hQ,atv,hv,same⟩ := transfer u hu
  obtain ⟨t,rfl⟩ := atv.to_table hP hQ
  refine ⟨(ns,P,Q,D,t,K+C),?_⟩
  apply (atlasCheck_iff (Nat.succ_pos _) (Nat.succ_pos _) (background_axial z.1.1)
    z.1.2 (lookup z.2) ns P Q D t (K+C)).mpr
  refine ⟨hP,hQ,hv,?_⟩
  intro x hx
  rw [same _ hx]
  have := eq _ hx
  omega

variable {α : Type} [Primcodable α]

theorem atlasCheck_pr {b a : α → Field} {p q P Q D C : α → Nat}
    {xs t : α → Table} {ns : α → List Site}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hx : Primrec xs) (ha : Primrec₂ a)
    (hn : Primrec ns) (hP : Primrec P) (hQ : Primrec Q) (hd : Primrec D)
    (ht : Primrec t) (hC : Primrec C) :
    Primrec (fun z => atlasCheck (b z) (p z) (q z) (xs z) (a z)
      (ns z) (P z) (Q z) (D z) (t z) (C z)) := by
  have v := atlasRead_pr hn hP hQ hd ht
  have bound := atlasBound_pr hn (Primrec.nat_mul.comp hP hp) (Primrec.nat_mul.comp hQ hq)
    (Primrec.nat_add.comp hd (atlasSize_pr.comp hn))
  have src := sources_pr.comp hx
  have pos := Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) hP).decide
    (Primrec.nat_lt.comp (Primrec.const 0) hQ).decide
  have regular := Primrec.and.comp pos (check_pr hb v (fortSquare_pr.comp bound))
  have global := Primrec.and.comp regular (check_pr (deposit_pr hb hx) v src)
  exact Primrec.and.comp global (Primrec.list_all src
    (Primrec.eq.comp (Primrec.nat_add.comp v ha) (hC.comp Primrec.fst)).decide)

theorem atlasYes_pr : Primrec₂ atlasYes := by
  have root : Primrec (fun z : Probe × AtlasCode => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have tail : Primrec (fun z : Probe × AtlasCode => z.2.2) := Primrec.snd.comp Primrec.snd
  have tail₂ := Primrec.snd.comp tail
  have tail₃ := Primrec.snd.comp tail₂
  have tail₄ := Primrec.snd.comp tail₃
  exact atlasCheck_pr (pull background_pr root) (width_pr.comp root) (height_pr.comp root)
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    (pull lookup_pr (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp tail) (Primrec.fst.comp tail₂) (Primrec.fst.comp tail₃)
    (Primrec.fst.comp tail₄) (Primrec.snd.comp tail₄)

end Arena.Finite
