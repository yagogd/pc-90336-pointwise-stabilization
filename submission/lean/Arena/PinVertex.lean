import Arena.PinSeed
import Arena.AltTracePanels

/-! Each true corner supplies a checkable sector. At zero the two
strip pulls are available. At a nonzero endpoint we inspect the two
axis choices of the common representative. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

variable {b c a : Field} {xs : List (Site × Nat)} {H g h t : Signed}
  {p q D J d N R B : Nat} {X Y z v u : Site} {i j M L m : Int}
  {V F : List Site} {f f' : Face} {dx dy hi : Bool}

theorem genuine_vertex (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : Setting b f.p f.q D t) (mem : LinkedList b f.p f.q V) (pl : HasPlane V)
    (near : NearHull f.p f.q V H B) (sh : Finite.Shape F (f.p*f.q) H)
    (vert : Vertex V f f' v hi) : ∃ e, Genuine b f.p f.q xs V H e ∧ e.v = v := by
  have ok := (Alt.pairOK_iff s.per f' v hi).mp (corner_complete s pl mem vert)
  split at ok
  next hz =>
    subst v
    obtain ⟨g,c,af,ph,pol⟩ := ok
    obtain ⟨w,wx,wy⟩ := axis_dir vert.det
    have ns := pol w (Int.le_of_lt wx) (Int.le_of_eq wy.symm)
    have rec' := nohalf_recurrent (ns _ wx)
    have ordinary : Polar c w :=
      fun n hn ⟨F,L,_,fort,low,_⟩ => ns n hn ⟨F,L,fort,low⟩
    have ne : w ≠ O := fun e => by simp [e,projection,O] at wx
    obtain ⟨m,fix,ext,_⟩ := zero_vertex env s mem near vert af ph rec'
    have pre : CornerPremise b g (faceAxis f' (!hi)) (faceAxis f hi) D :=
      ⟨vert.det,vert.lower af,c,f.p,f.q,ph,.inl pol⟩
    obtain ⟨i,j,seed⟩ := seed_vertex env s mem near vert af ph rec' pre fix ordinary ne
      (Int.le_of_lt wx) (Int.le_of_eq wy.symm)
    obtain ⟨k,x⟩ := pol.horizontal s.hp s.hq ph.stable ph.per vert.det
    obtain ⟨l,y⟩ := pol.symm.horizontal s.hp s.hq ph.stable ph.per (det_swap vert.det)
    exact seed.plain env s.grad sh (B:=k) (J:=l) (.inl x) (.inl y) ext
  next =>
    obtain ⟨dx,dy,hx,hy,g,c,w,af,ph,dir,ox,oy⟩ := ok
    have per' : Axial b f'.p f'.q := by rw [vert.grid.1,vert.grid.2]; exact s.per
    have af' : Affine f'.p f'.q v g := by rw [vert.grid.1,vert.grid.2]; exact af
    have pre : CornerPremise b g (faceAxis f' (!hi)) (faceAxis f hi) D := by
      refine ⟨vert.det,vert.lower af,c,f.p,f.q,ph,.inr
        ⟨w,dx,dy,dir.ne,dir.nx,dir.ny,dir.polar,ox,oy,
          Alt.axisOK_sound D s.per s.stable vert af hx dir.simpleX,?_⟩⟩
      have other := Alt.axisOK_sound D per' s.stable vert.swap af' hy dir.simpleY
      rwa [Bool.not_not,cone_swap] at other
    obtain ⟨m,fix⟩ := Alt.Trace.rigid_choice env s mem pl near vert af pre
    have rec' := recurrent_of_no_offer ph.per ph.hp ph.hq ox
    obtain ⟨i,j,seed⟩ := seed_vertex env s mem near vert af ph rec' pre fix dir.polar
      dir.ne dir.nx dir.ny
    have one := axis_data s.per s.grad vert af hx (fun e => dir.polar _ (dir.simpleX e))
    have two := axis_data per' s.grad vert.swap af' hy (fun e => dir.polar _ (dir.simpleY e))
    rw [vert.grid.1,vert.grid.2,Bool.not_not] at two
    exact seed.choose env s.grad sh ox oy dir one two

theorem all_genuine (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : Setting b p q D t) (mem : LinkedList b p q V) (pl : HasPlane V)
    (near : NearHull p q V H B) (sh : Finite.Shape F (p*q) H) :
    ∃ L, Alt.Trace.AllVertices p q V L ∧ ∀ e ∈ L, Genuine b p q xs V H e := by
  obtain ⟨cs,he⟩ := Alt.Trace.corner_exists s.hp s.hq V
  have collect (k : List (Face × Face × Site × Bool)) (sub : k ⊆ cs) :
      ∃ L : List Panel, (∀ a ∈ k, ∃ e ∈ L, e.v = a.2.2.1) ∧
        ∀ e ∈ L, Genuine b p q xs V H e := by
    induction k with
    | nil => exact ⟨[],by simp⟩
    | cons h k ih =>
      obtain ⟨f,g,v,hi⟩ := h
      obtain ⟨grid,_,_,vert⟩ := (he f g v hi).mp (sub List.mem_cons_self)
      have ex : ∃ e, Genuine b p q xs V H e ∧ e.v = v := by
        obtain ⟨rfl,rfl⟩ := grid
        exact genuine_vertex env s mem pl near sh vert
      obtain ⟨e,good,eq⟩ := ex
      obtain ⟨L,hit,gen⟩ := ih (fun _ m => sub (.tail _ m))
      refine ⟨e::L,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact ⟨e,.head _,eq⟩
        obtain ⟨d,hd,dv⟩ := hit w hw
        exact ⟨d,.tail _ hd,dv⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact good
        · exact gen w hw
  obtain ⟨L,hit,gen⟩ := collect cs (List.Subset.refl _)
  exact ⟨L,fun f g v hi gr sf sg vert => hit (f,g,v,hi)
    ((he f g v hi).mpr ⟨gr,sf,sg,vert⟩),gen⟩

#print axioms genuine_vertex
#print axioms all_genuine
end Arena.Pinned
