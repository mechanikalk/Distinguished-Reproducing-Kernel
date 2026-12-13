import NativeFramePairing

/-! Two addition diagrams calibrate an auxiliary point. The left
identity exhibits a corner off the first axis. The right identity
then forces the auxiliary point into the normal direction, including
the case of a horizontal probe. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Conjugate Pairing Same Corner)
open PencilMoves (zero_axis product_axis gram_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i k x y z w o a b c d s t u v : X}

variable (h : Three Q e f i)
include h

private theorem flip_probe (same : Same Q g x y)
    (gx : Pairing Q e f g x u) (gy : Pairing Q e f g y v) : u=v := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,cu⟩ := p.conjugate_exists r (gram_axis gx)
  obtain ⟨_,cv⟩ := p.conjugate_exists r (gram_axis gy)
  obtain ⟨m,_,_,conj⟩ := p.conj_map r
  have eq := probe_rows_equal h same (h.hermitian gx cu) (h.hermitian gy cv)
  exact m.inj ((conj cu).trans (eq.trans (conj cv).symm))

/-- A probe that identifies two distinct heights on the unit
column must itself lie on the first axis. -/
theorem probe_column (ho : Origin Q o) (gg : Grid Q e f a d g)
    (gx : Grid Q e f e b x) (gy : Grid Q e f e c y) (same : Same Q g x y) :
    b=c ∨ d=o := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  rcases p.axis_split r gg.2.1 (zero_axis ho) with eq|ne
  · exact .inr eq
  left
  obtain ⟨_,cb⟩ := p.conjugate_exists r gx.2.1
  obtain ⟨_,cc⟩ := p.conjugate_exists r gy.2.1
  obtain ⟨_,ub⟩ := p.product_exists r pr gg.2.1 cb.2.1
  obtain ⟨_,uc⟩ := p.product_exists r pr gg.2.1 cc.2.1
  obtain ⟨j,sb⟩ := p.sum_exists ho gg.1 (product_axis ub)
  obtain ⟨l,sc⟩ := p.sum_exists ho gg.1 (product_axis uc)
  have eq : j=l := flip_probe h same
    ⟨_,_,_,_,_,_,_,_,gg,gx,p.conj_unit r,cb,p.times_one r gg.1,ub,sb⟩
    ⟨_,_,_,_,_,_,_,_,gg,gy,p.conj_unit r,cc,p.times_one r gg.1,uc,sc⟩
  have nz : ¬ Origin Q d := fun od => ne (p.zero_unique od ho)
  have prod := p.cancel ho (eq ▸ sb) sc
  obtain ⟨m,_,_,conj⟩ := p.conj_map r
  exact m.inj ((conj cb).trans
    ((cancel_factor (p.full_rays r pr) nz (prod ▸ ub) uc).trans (conj cc).symm))

private theorem flat_normal (ho : Origin Q o) (gg : Grid Q e f a d g)
    (gx : Grid Q e f e b x) (same : Same Q g x o) (flat : b=o ∨ d=o) :
    Normal Q e g := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have zero {u} (ru : Radial Q e u) := (h.drawing_arithmetic.identities _ _ ho ru).2.2
  have co := h.real_conj (h.real_zero ho)
  have go : Pairing Q e f g o o :=
    ⟨_,_,_,_,_,_,_,_,gg,p.on_axis (zero_axis ho) ho,co,co,zero gg.1,zero gg.2.1,
      p.plus_zero (zero_axis ho) ho⟩
  apply (vertical_normal h ho gg).mpr
  refine flip_probe h same ?_ go
  rcases flat with eq|eq
  · subst b
    exact ⟨_,_,_,_,_,_,_,_,gg,gx,p.conj_unit r,co,p.times_one r gg.1,
      zero gg.2.1,p.plus_zero gg.1 ho⟩
  · subst d
    obtain ⟨_,cb⟩ := p.conjugate_exists r gx.2.1
    exact ⟨_,_,_,_,_,_,_,_,gg,gx,p.conj_unit r,cb,p.times_one r gg.1,
      h.drawing_comm (zero cb.2.1),p.plus_zero gg.1 ho⟩

private theorem corner_grid (ck : Corner Q e g k) :
    ∃ t, Grid Q e f e t k := by
  obtain ⟨_,t,gk⟩ := h.ground.2.moves.grid.cover k
  exact ⟨t,(first_label h gk ck.1 (.inl rfl)) ▸ gk⟩

private theorem grid_low (ho : Origin Q o) (gx : Grid Q e g e o x) :
    Same Q g x o := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,_,k,w,ck,rw,sw,sx⟩ := gx
  obtain ⟨t,gk⟩ := corner_grid h ck
  obtain ⟨_,b,gw⟩ := p.grid.cover w
  have gw' : Grid Q e f o b w := first_label h gw sw (zero_axis ho) ▸ gw
  have m : Times Q e f o t b := ⟨w,k,gw',gk,rw⟩
  have zero := h.drawing_comm (h.drawing_arithmetic.identities _ _ ho gk.2.1).2.2
  have eq := (p.full_rays r pr).single m zero
  have row := (p.row_labels r pr h.no_box gw' (p.on_axis (zero_axis ho) ho)).mpr ⟨rfl,eq⟩
  exact fun z hz => (sx z hz).trans (row z)

private theorem grid_high (gx : Grid Q e g o e x) : Same Q g x g := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,_,k,w,ck,rw,sw,sx⟩ := gx
  obtain ⟨t,gk⟩ := corner_grid h ck
  obtain ⟨_,b,gw⟩ := p.grid.cover w
  have gw' : Grid Q e f e b w := first_label h gw sw (.inl rfl) ▸ gw
  have m : Times Q e f e t b := ⟨w,k,gw',gk,rw⟩
  have eq := (p.full_rays r pr).single m (p.one_times gk.2.1)
  have row := (p.row_labels r pr h.no_box gw' gk).mpr ⟨rfl,eq⟩
  exact fun z hz => (sx z hz).trans ((row z).trans (ck.2 z hz).symm)

/-- The two elementary addition tests force the auxiliary point
onto the vertical direction of the existing grid. -/
theorem checks_normal (ho : Origin Q o) (left : Plus Q e g o e e)
    (right : Plus Q e g e o e) : Normal Q e g := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,x,k,gx,ck,sx⟩ := left
  obtain ⟨t,gk⟩ := corner_grid h ck
  have nt : t≠o := by
    intro eq
    have ke := p.grid.strip e o k ho (eq ▸ gk)
    have se : Same Q e o e := fun z hz =>
      (gx.2.2.1 z hz).trans (sx z (ke.symm ▸ hz))
    have eo := p.grid.strip_eq se (zero_axis ho) ho (p.on_axis (.inl rfl) ho)
    exact p.unit_from_reflection r (eo.symm ▸ ho)
  obtain ⟨_,y,w,gy,cw,sy⟩ := right
  obtain ⟨u,gw⟩ := corner_grid h cw
  obtain ⟨a,d,gg⟩ := p.grid.cover g
  obtain ⟨_,b,fy⟩ := p.grid.cover y
  have fy' : Grid Q e f e b y := first_label h fy gy.2.2.1 (.inl rfl) ▸ fy
  apply flat_normal h ho gg fy' (grid_low h ho gy)
  rcases probe_column h ho gw fy' (p.on_axis (.inl rfl) ho) sy with low|flat
  · exact .inl low
  have same : Same Q g k w := fun z hz => (ck.2 z hz).symm.trans (cw.2 z hz)
  exact .inr ((probe_column h ho gg gk gw same).resolve_left (fun eq => nt (eq.trans flat)))

/-- Once normality holds, the left diagram alone calibrates the height. -/
theorem normal_left_auxiliary (ho : Origin Q o) (normal : Normal Q e g)
    (left : Plus Q e g o e e) : Auxiliary Q e g := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,x,k,gx,ck,sx⟩ := left
  obtain ⟨_,d,gg⟩ := p.grid.cover g
  have gg' : Grid Q e f o d g := (vertical_normal h ho gg).mp normal ▸ gg
  obtain ⟨_,b,fx⟩ := p.grid.cover x
  have fx' : Grid Q e f o b x := first_label h fx gx.2.2.1 (zero_axis ho) ▸ fx
  have eq := height_equal_all h ho gg' fx' gg' (grid_high h gx)
  have row := (p.row_labels r pr h.no_box fx' gg').mpr ⟨rfl,eq⟩
  exact ⟨normal,k,ck,fun z hz => (row z).symm.trans (sx z hz)⟩

theorem auxiliary_checks (ho : Origin Q o) :
    Auxiliary Q e g ↔ Plus Q e g o e e ∧ Plus Q e g e o e := by
  constructor
  · intro aux
    have p := h.ground.2.moves
    have ar := auxiliary_arithmetic h aux
    have right := p.plus_zero (.inl rfl) ho
    exact ⟨(ar.plus _ _ _).mp (p.commute ho right),(ar.plus _ _ _).mp right⟩
  · rintro ⟨left,right⟩
    exact normal_left_auxiliary h ho (checks_normal h ho left right) left

#print axioms probe_column
#print axioms checks_normal
#print axioms normal_left_auxiliary
#print axioms auxiliary_checks
end Concise.NativeIncidenceDiagram.LocalBook.Profile
