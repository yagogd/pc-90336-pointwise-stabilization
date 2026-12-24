import Arena.AltBandSearch
import Arena.FinitePhaseEffective

/-! Primitive-recursive bounds and coordinates for the cylinder search.
Only the four geometric fields of the face are computational inputs. -/
namespace Arena.Alt.Face
open Arena.Slope Arena.Finite

variable {α β : Type} [Primcodable α] [Primcodable β]

structure GeometryPR (f : α → Face) : Prop where
  hp : Primrec (fun z => (f z).p)
  hq : Primrec (fun z => (f z).q)
  ht : Primrec (fun z => (f z).t)
  hs : Primrec (fun z => (f z).s)

namespace GeometryPR

variable {f : α → Face} (a : GeometryPR f)

theorem pull {z : β → α} (hz : Primrec z) (a : GeometryPR f) :
    GeometryPR (fun y => f (z y)) :=
  ⟨a.hp.comp hz,a.hq.comp hz,a.ht.comp hz,a.hs.comp hz⟩

theorem flip (a : GeometryPR f) : GeometryPR (fun z => (f z).flip) :=
  ⟨a.hp,a.hq,(neg_pr.comp (Primrec.fst.comp a.ht)).pair (neg_pr.comp (Primrec.snd.comp a.ht)),
    (neg_pr.comp (Primrec.fst.comp a.hs)).pair (neg_pr.comp (Primrec.snd.comp a.hs))⟩

theorem shift_pr : Primrec₂ shift :=
  (add_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (add_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem times_pr : Primrec₂ times :=
  (mul_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    (mul_pr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem determinant_pr : Primrec₂ determinant :=
  sub_pr.comp (mul_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (mul_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

include a

theorem lattice_pr {t : α → Site} (ht : Primrec t) :
    Primrec (fun z => lattice (f z).p (f z).q (t z)) :=
  (mul_pr.comp (Primrec.fst.comp ht) (cast_pr.comp a.hp)).pair
    (mul_pr.comp (Primrec.snd.comp ht) (cast_pr.comp a.hq))

theorem Y_pr {x : α → Site} (hx : Primrec x) :
    Primrec (fun z => (f z).Y (x z)) :=
  determinant_pr.comp a.ht (cell_pr a.hp a.hq hx)

theorem tr_pr {x : α → Site} {i : α → Int} (hx : Primrec x) (hi : Primrec i) :
    Primrec (fun z => (f z).tr (x z) (i z)) :=
  shift_pr.comp hx (times_pr.comp hi (a.lattice_pr a.hs))

theorem slice_pr {x : α → Site} (hx : Primrec x) :
    Primrec (fun z => (f z).slice (x z)) := by
  refine (a.tr_pr (repOf_pr a.hp a.hq hx) (a.Y_pr hx)).of_eq ?_
  intro z
  rw [slice,pt_shift,times_zero,shift_O]
  rfl

theorem width_pr : Primrec (fun z => (f z).width) := radius_pr.comp a.ht

theorem reach_pr {W : α → Nat} (hW : Primrec W) :
    Primrec (fun z => (f z).reach 0 (W z)) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp a.hp a.hq)
      (Primrec.nat_mul.comp (Primrec.const 0) (radius_pr.comp (a.lattice_pr a.ht))))
    (Primrec.nat_mul.comp hW (radius_pr.comp (a.lattice_pr a.hs)))

theorem collar_pr {k : α → Int} (hk : Primrec k) :
    Primrec (fun z => (f z).collar (k z)) :=
  Primrec.succ.comp (Primrec.nat_add.comp (abs_pr.comp hk) a.width_pr)

theorem colourCount_pr {D : α → Nat} (hD : Primrec D) :
    Primrec (fun z => ((f z).colours (D z)).length) := by
  have hr := a.reach_pr a.width_pr
  have hl := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hD hr)
  refine (Primrec.list_length.comp (tables_pr.comp hl (fortSquare_pr.comp hr))).of_eq ?_
  intro z
  unfold colours
  rw [←tables_exact,List.length_map]

theorem limit_pr {D : α → Nat} {k : α → Int} (hD : Primrec D) (hk : Primrec k) :
    Primrec (fun z => (f z).limit (D z) ((f z).collar (k z))) :=
  Primrec.nat_add.comp (a.collar_pr hk)
    (Primrec.nat_mul.comp (Primrec.const 2) (a.colourCount_pr hD))

theorem searchRadius_pr {D : α → Nat} {k : α → Int} (hD : Primrec D) (hk : Primrec k) :
    Primrec (fun z => (f z).searchRadius (D z) (k z)) :=
  a.reach_pr (Primrec.nat_add.comp (a.limit_pr hD hk) a.width_pr)

theorem readTable_pr {D : α → Nat} {k : α → Int} {g : α → Signed} {v : α → Field}
    (hD : Primrec D) (hk : Primrec k) (hg : Primrec₂ g) (hv : Primrec₂ v) :
    Primrec₂ (fun z => (f z).readTable (D z) (k z) (g z) (v z)) :=
  add_pr.comp
    (diff_pr.comp (hv.comp Primrec.fst ((a.pull Primrec.fst).slice_pr Primrec.snd))
      ((Primrec.nat_mul.comp hD (a.searchRadius_pr hD hk)).comp Primrec.fst))
    (hg.comp Primrec.fst (Primrec.const O))

end GeometryPR
end Arena.Alt.Face
