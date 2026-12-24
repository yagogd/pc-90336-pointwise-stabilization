import Arena.AltTraceCover
import Arena.PointScan

/-! All short frames of all true oriented corners, including repetitions
if there is more than one choice of complementary frame. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {V : List Site} {p q R : Nat} {f g : Face} {v : Site} {hi : Bool}

def cornerList (hp : 0 < p) (hq : 0 < q) (V : List Site) (R : Nat) :
    List (Face × Face × Site × Bool) :=
  let fs := faceList hp hq V R
  fs.flatMap fun f => fs.flatMap fun g => V.flatMap fun v =>
    ([false,true].filter (incident f g v)).map (fun h => (f,g,v,h))

theorem cornerList_iff (hp : 0 < p) (hq : 0 < q) (bd : BoundedList V R) :
    (f,g,v,hi) ∈ cornerList hp hq V R ↔
      OnGrid p q f ∧ SmallFace f ∧ SmallFace g ∧ Vertex V f g v hi := by
  simp only [cornerList,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨f',mf,g',mg,w,mw,h,⟨_,yes⟩,rfl,rfl,rfl,rfl⟩
    obtain ⟨gr,sf,fa⟩ := (faceList_spec hp hq).mp mf
    obtain ⟨gg,sg,ga⟩ := (faceList_spec hp hq).mp mg
    obtain ⟨rf,rg,angle⟩ := incident_iff.mp yes
    exact ⟨gr,sf.2,sg.2,⟨gg.1.trans gr.1.symm,gg.2.trans gr.2.symm⟩,
      fa,ga,mw,rf,rg,angle⟩
  rintro ⟨gr,sf,sg,vert⟩
  have gg : OnGrid p q g := ⟨vert.grid.1.trans gr.1,vert.grid.2.trans gr.2⟩
  exact ⟨f,(faceList_spec hp hq).mpr ⟨gr,⟨vert.first.t_bound bd,sf⟩,vert.first⟩,
    g,(faceList_spec hp hq).mpr ⟨gg,⟨vert.second.t_bound bd,sg⟩,vert.second⟩,
    v,vert.mem,hi,⟨by cases hi <;> decide,incident_iff.mpr ⟨vert.rim,vert.rim',vert.angle⟩⟩,
    rfl,rfl,rfl,rfl⟩

theorem corner_exists (hp : 0 < p) (hq : 0 < q) (V : List Site) :
    ∃ cs : List (Face × Face × Site × Bool), ∀ f g v hi, (f,g,v,hi) ∈ cs ↔
      OnGrid p q f ∧ SmallFace f ∧ SmallFace g ∧ Vertex V f g v hi := by
  obtain ⟨R,bd⟩ := bound_list radius V
  exact ⟨cornerList hp hq V R,fun _ _ _ _ => cornerList_iff hp hq bd⟩

#print axioms corner_exists
end Arena.Alt.Trace
