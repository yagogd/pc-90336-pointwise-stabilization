import Arena.PinAcross

/-! Common refinements of finitely many residue and clipped-coordinate
partitions. Only the existence of the width, never an effective upper
bound on that width, will be used in completeness. -/
namespace Arena.Finite
open Alt Slope

def Tabular {α : Type} (f : Site → α) : Prop :=
  ∃ ns P Q D, 0 < P ∧ 0 < Q ∧ Uniform ns P Q D f

variable {α β γ : Type} {f : Site → α} {g : Site → β} {H h : Signed}
  {p q k P Q D : Nat} {n m v : Site} {V ns : List Site}

theorem Tabular.constant (a : α) : Tabular (fun _ => a) :=
  ⟨[],1,1,0,by decide,by decide,uniform_constant _ _ _ _ _⟩

theorem Tabular.map (tf : Tabular f) (op : α → β) : Tabular (fun x => op (f x)) := by
  obtain ⟨ns,P,Q,D,hp,hq,hf⟩ := tf
  exact ⟨ns,P,Q,D,hp,hq,hf.map op⟩

theorem Tabular.pair (tf : Tabular f) (tg : Tabular g) :
    ∃ ns P Q D, 0 < P ∧ 0 < Q ∧ Uniform ns P Q D f ∧ Uniform ns P Q D g := by
  obtain ⟨ns,P,Q,D,hp,hq,hf⟩ := tf
  obtain ⟨ms,p,q,J,ap,aq,hg⟩ := tg
  have sp := Nat.mul_pos hp ap
  have sq := Nat.mul_pos hq aq
  refine ⟨ns++ms,P*p,Q*q,D+J,sp,sq,?_,?_⟩
  · exact (hf.period sp sq (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)).enlarge
      (fun _ e => List.mem_append.mpr (.inl e)) (by omega)
  · exact (hg.period sp sq (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)).enlarge
      (fun _ e => List.mem_append.mpr (.inr e)) (by omega)

theorem Tabular.combine (tf : Tabular f) (tg : Tabular g) (op : α → β → γ) :
    Tabular (fun x => op (f x) (g x)) := by
  obtain ⟨ns,P,Q,D,hp,hq,hf,hg⟩ := tf.pair tg
  exact ⟨ns,P,Q,D,hp,hq,hf.combine hg op⟩

theorem Tabular.translate (tf : Tabular f) (z : Site) : Tabular (fun x => f (shift x z)) := by
  obtain ⟨ns,P,Q,D,hp,hq,hf⟩ := tf
  exact ⟨ns,P,Q,_,hp,hq,hf.translate hp hq z⟩

theorem Tabular.list (us : List α) (F : α → Site → β)
    (ht : ∀ a ∈ us, Tabular (F a)) :
    Tabular (fun x => us.map (fun a => F a x)) := by
  induction us with
  | nil => exact Tabular.constant []
  | cons a us ih =>
    exact (ht a (.head _)).combine (ih fun z hz => ht z (.tail _ hz)) List.cons

theorem Tabular.simultaneous (us : List α) (F : α → Site → β)
    (ht : ∀ a ∈ us, Tabular (F a)) :
    ∃ ns P Q D, 0 < P ∧ 0 < Q ∧ ∀ a ∈ us, Uniform ns P Q D (F a) := by
  obtain ⟨ns,P,Q,D,hp,hq,hu⟩ := Tabular.list us F ht
  refine ⟨ns,P,Q,D,hp,hq,fun a ma x y s => ?_⟩
  have eq := hu x y s
  exact List.map_inj_left.mp eq a ma

theorem Tabular.projection (n : Site) (r : Int) :
    Tabular (fun x => decide (r ≤ Arena.projection n x)) := by
  refine ⟨[n],1,1,r.natAbs+1,by decide,by decide,fun x y s => ?_⟩
  simp only [(uniform_clip (r:=r) s (.head _) (by omega)).1]

theorem Shape.correction (sh : Shape V k H) :
    Tabular (fun x => (k:Int)*H x - support V x) := by
  obtain ⟨ns,P,Q,D,hk,hp,hq,u⟩ := sh
  have ap := Nat.mul_pos hp hk
  have aq := Nat.mul_pos hq hk
  refine ⟨ns++planeNormals V,P*k,Q*k,D+1,ap,aq,?_⟩
  intro x y s
  obtain ⟨n,mn,eq⟩ := support_hit V x
  have s' : Same (planeNormals V) k k (D+1) x y :=
    (s.divide ap aq (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)).weaken
      (fun _ e => List.mem_append.mpr (.inr e)) (Nat.le_refl _)
  have ey := same_hit s' (by omega) mn eq
  have equal := u x y ((s.divide ap aq (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)).weaken
    (fun _ e => List.mem_append.mpr (.inl e)) (by omega))
  obtain ⟨i,ei⟩ := same_projection hk s' n
  have ne : (k : Int) ≠ 0 := by omega
  simp only [plane,eq,ey,ei,Int.add_mul_ediv_right _ _ ne] at equal
  have e : H y = H x+i := by omega
  dsimp only
  rw [e,Int.mul_add,Int.mul_comm (k:Int) i,eq,ey,ei]
  omega

theorem affine_tabular (hp : 0 < p) (hq : 0 < q) (af : Affine p q v h) :
    Tabular (fun x => (p:Int)*q*h x - dot (liftSlope p q v) x) := by
  refine ⟨[],p,q,0,hp,hq,?_⟩
  intro x y s
  dsimp only
  rw [af.correction hp hq x,af.correction hp hq y]
  have e : repOf p q x = repOf p q y := by simp only [repOf,s.1,s.2.1]
  rw [e]

end Arena.Finite
