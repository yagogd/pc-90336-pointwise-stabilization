import Arena.TiltExit
import Arena.AltFace

/-! The partial incoming rows can be missing at precisely the sites
where a lower, already realizable profile agrees. Round both profiles
upwards, and keep the incoming edges into the omitted rows. -/
namespace Arena.Slope

open Arena.Alt.Face

variable {b : Field} {p q D r : Nat} {s t x y v w a z i e : Site}
  {F G H d f g : Signed} {l : Template} {k c A B : Int}

theorem ceil_mono (hk : 0 < k) (h : A ≤ B) : ceil k A ≤ ceil k B := by
  have cmp := round_step (a:= -B) (b:= -A) (n:=0) hk (by rw [Int.mul_zero]; omega)
  unfold ceil; omega

theorem Fits.ceil (lf : Fits l k f) (hk : 0 < k) :
    Fits l 1 (fun x => Alt.Face.ceil k (f x)) := by
  intro x y he
  have h := lf x y he
  have cmp := round_step (a:= -f y) (b:= -f x) (n:=l x y) hk (by omega)
  dsimp only [Alt.Face.ceil]; omega

theorem Near.ceil (hf : Near f 1 H) (hk : 0 < k) :
    Near (fun x => Alt.Face.ceil k (f x)) k H := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B+k.natAbs,fun x => ?_⟩
  have h1 := Int.emod_add_mul_ediv (-f x) k
  have h2 := Int.emod_nonneg (-f x) (Int.ne_of_gt hk)
  have h3 := Int.emod_lt_of_pos (-f x) hk
  have := hB x
  dsimp only [Alt.Face.ceil]; rw [Int.mul_neg]; omega

theorem partial_join (lf : Fits l 1 f) (lh : Fits l 1 H)
    (gg : Good b g) (vl : ∀ x, g x < f x → ValidAt b l x) :
    Good b (fun x => max (g x) (min (f x) (H x))) := by
  intro x
  by_cases a : g x < min (f x) (H x)
  · refine ((lf.min lh).at_site (vl x (by omega))).lift ?_ ?_
    · omega
    · intro y _; omega
  · refine (gg x).lift ?_ ?_
    · omega
    · intro y _; omega

theorem Inner.partial_transfer (h : Inner b p q v k) (u : Setting b p q D d)
    (hk : 0 < k) (af : Affine p q v F) (lf : Fits l k F)
    (lg : Fits l 1 g) (low : Local b H) (le : ∀ x, H x ≤ g x)
    (vl : ∀ x, H x < g x → ValidAt b l x) : Local b g := by
  let f := fun x => F x/k
  apply local_closure
  intro r
  obtain ⟨A,hA⟩ := signed_above f g r
  obtain ⟨B,hB⟩ := signed_below d g r
  let w := fun x => max (d x+B) (max (H x) (min (g x) (f x+A)))
  have good : Good b w :=
    (u.cap.local.good.plus B).join (partial_join lg ((lf.floor hk).plus A) low.good vl)
  refine ⟨w,((u.cap.local.plus B).join low).modify good ?_,?_⟩
  · obtain ⟨R,hR⟩ := h.grow u hk (((af.near u.hp u.hq).floor hk).upper A) (-B)
    refine ⟨R,fun x hx => ?_⟩
    have r : f x+A+ -B ≤ d x := hR x hx
    change max (d x+B) (H x) = w x
    dsimp only [w]; omega
  · intro x hx
    have := hA x hx; have := hB x hx; have := le x
    dsimp only [w]; omega

theorem Exposed.interior_partner (h : Exposed b p q v k t) (u : Setting b p q D d)
    (af : Affine p q v F) (lf : Fits l k F)
    (hc : 0 < c) (mw : Member p q l w c) (inward : k*dot w t < c*dot v t) :
    ∃ a K, 0 < K ∧ Inner b p q a K ∧ Member p q l a K := by
  obtain ⟨M,hM,inside⟩ := h.inward u hc inward
  have first : Member p q l v k := ⟨F,af,lf⟩
  exact ⟨_,_,Int.add_pos (Int.mul_pos hM h.pos) hc,inside,
    (first.scale (Int.le_of_lt hM)).add mw⟩

theorem Exposed.incoming (h : Exposed b p q v k t) (u : Setting b p q D d)
    (af : Affine p q v F) (lf : Fits l k F) (vl : Valid b l)
    (hc : 0 < c) (mw : Member p q l w c) (inward : k*dot w t < c*dot v t) :
    Local b (fun x => ceil k (F x)) := by
  obtain ⟨_,_,hk,hi,_,ag,lg⟩ := h.interior_partner u af lf hc mw inward
  exact hi.transfer u hk ag lg vl (lf.ceil h.pos)

theorem Exposed.incoming_shadow (h : Exposed b p q v k t) (u : Setting b p q D d)
    (af : Affine p q v F) (lf : Fits l k F) (vl : ∀ x, G x < F x → ValidAt b l x)
    (hc : 0 < c) (mw : Member p q l w c) (inward : k*dot w t < c*dot v t)
    (le : ∀ x, G x ≤ F x) (low : Local b (fun x => ceil k (G x))) :
    Local b (fun x => ceil k (F x)) := by
  obtain ⟨_,_,hk,hi,_,ag,lg⟩ := h.interior_partner u af lf hc mw inward
  refine hi.partial_transfer u hk ag lg (lf.ceil h.pos) low (fun x => ceil_mono h.pos (le x)) ?_
  intro x e
  apply vl x
  exact Int.lt_of_not_ge (fun bad => Int.not_le_of_gt e (ceil_mono h.pos bad))

end Arena.Slope
