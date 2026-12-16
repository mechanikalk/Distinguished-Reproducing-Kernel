import NativeUnitMetric

/-! The regions survive changes of representatives and are recoverable from a complete compact measurement. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

section

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {M : X → X → Prop} {i' j' : Y}

theorem project_rows (d : Bridge Q R G) (gx : G x i') (gy : G y j') (s : SameRow Q x y) :
    SameRow R i' j' := by
  intro b
  obtain ⟨_,h⟩ := d.right b
  exact (d.edge gx h).symm.trans ((s _).trans (d.edge gy h))

theorem project_turn (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (m : Turn Q M) :
    Turn R (Across G M) := by
  obtain ⟨h,⟨z,hz,mz⟩,sq,non⟩ := m
  obtain ⟨_,dz⟩ := d.left z
  refine ⟨across_parallel d h,⟨_,(d.origin dz).mp hz,_,_,dz,mz,dz⟩,?_,?_⟩
  · rintro _ _ _ ⟨a,b,ga,ab,gb⟩ ⟨c,v,gc,cv,gv⟩
    obtain ⟨w,bw⟩ := h.total b
    have same := d.flip.same_row gb gc
    apply project_rows d ga gv
    intro u
    have k (nu : ¬ Origin Q u) : Q w u ↔ Q v u :=
      (h.compare nu bw cv).mp (fun t _ => same t) u (.inl rfl)
    exact (sq _ _ _ ab bw u).trans
      ⟨fun l => (k (fun r => r _ (sym l))).mp l,fun l => (k (fun r => r _ (sym l))).mpr l⟩
  intro fixed
  apply non
  intro a b ab
  obtain ⟨_,ga⟩ := d.left a
  obtain ⟨_,gb⟩ := d.left b
  exact project_rows d.flip ga gb (fixed _ _ ⟨_,_,ga,ab,gb⟩)

theorem project_contact (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i')
    (s : ContactUnit Q x) : ContactUnit R i' := by
  obtain ⟨_,y,m,k,r⟩ := s
  obtain ⟨_,gy⟩ := d.left y
  exact ⟨_,_,project_turn sym d m,⟨_,_,gx,k,gy⟩,(d.edge gx gy).mp r⟩

theorem project_beyond (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i')
    (s : Beyond Q x) : Beyond R i' := by
  obtain ⟨y,c,z,⟨_,m,k⟩,r⟩ := s
  obtain ⟨_,gy⟩ := d.left y
  obtain ⟨_,gz⟩ := d.left z
  exact ⟨_,project_contact sym d gy c,_,⟨_,project_turn sym d m,_,_,gx,k,gz⟩,(d.edge gz gy).mp r⟩

theorem project_inside (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i')
    (s : UnitInterior Q x) : UnitInterior R i' := by
  obtain ⟨y,t,n,r⟩ := s
  obtain ⟨_,gy⟩ := d.left y
  exact ⟨_,project_contact sym d gy t,fun k => n (project_rows d.flip gx gy k),
    r.imp (d.origin gx).mp (d.same gx gx gy)⟩

def SameRegion (Q : X → X → Prop) (R : Y → Y → Prop) (x : X) (y : Y) :=
  (UnitInterior Q x ↔ UnitInterior R y) ∧ (ContactUnit Q x ↔ ContactUnit R y) ∧
  (UnitExterior Q x ↔ UnitExterior R y)

theorem project_regions (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i') :
    SameRegion Q R x i' := by
  have s : ∀ {a b}, R a b → R b a := by
    intro a b ab
    obtain ⟨_,ga⟩ := d.right a
    obtain ⟨_,gb⟩ := d.right b
    exact (d.edge gb ga).mp (sym ((d.edge ga gb).mpr ab))
  have k : ContactUnit Q x ↔ ContactUnit R i' :=
    ⟨project_contact sym d gx,project_contact s d.flip gx⟩
  exact ⟨⟨project_inside sym d gx,project_inside s d.flip gx⟩,k,
    and_congr ⟨project_beyond sym d gx,project_beyond s d.flip gx⟩ (not_congr k)⟩

end

#print axioms project_rows
#print axioms project_turn
#print axioms project_contact
#print axioms project_beyond
#print axioms project_inside
#print axioms SameRegion
#print axioms project_regions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
