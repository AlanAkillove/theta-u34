import BlockSum
/- A direct labelled move. No imports from the coefficient comparison. -/
namespace Paired.Move
open Part

abbrev Word := List Part
abbrev Pair := List Word

structure Sig (α : Type) where
  l : Nat
  r : Nat
  up : α
  back : α

/-- Cancel a free left mark of the prefix against a right mark of the suffix.
The strict inequality for up becomes weak for the inverse. -/
def join {α β γ : Type} (f : α → β → γ) (a : α) (b : β)
    (s : Sig α) (t : Sig β) : Sig γ where
  l := t.l + (s.l - t.r)
  r := s.r + (t.r - s.l)
  up := if s.l < t.r then f a t.up else f s.up b
  back := if s.l ≤ t.r then f a t.back else f s.back b

def Step {α : Type} (a : α) (s t : Sig α) : Prop :=
  t.back = a ∧ t.l = s.l+1 ∧ t.r+1 = s.r

theorem takeRight {α β γ : Type} (f : α → β → γ) (a : α) (b : β)
    (s : Sig α) (t v : Sig β) (h : s.l < t.r) (hv : Step b t v) :
    Step (f a b) (join f a b s t) (join f a t.up s v) := by
  obtain ⟨e,l,r⟩ := hv
  simp only [Step, join, if_pos (show s.l ≤ v.r by omega), e, true_and,eq_self]
  omega

theorem takeLeft {α β γ : Type} (f : α → β → γ) (a : α) (b : β)
    (s u : Sig α) (t : Sig β) (h : ¬s.l < t.r) (hu : Step a s u) :
    Step (f a b) (join f a b s t) (join f s.up b u t) := by
  obtain ⟨e,l,r⟩ := hu
  simp only [Step, join, if_neg (show ¬ u.l ≤ t.r by omega), e, true_and,eq_self]
  omega

def mark : Part → Sig Part
  | left => ⟨1,0,left,right⟩
  | right => ⟨0,1,left,right⟩
  | both => ⟨0,0,both,both⟩

def scan : Word → Sig Word
  | [] => ⟨0,0,[],[]⟩
  | p::w => join List.cons p w (mark p) (scan w)

def anchors (w : Word) := w.map (· == both)

theorem scan_balance (w : Word) : (scan w).r + nx w = (scan w).l + ny w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases p <;> simp only [scan,join,mark,nx,ny] <;> omega

/-- The words differ by one actual right-only label. -/
def Flip (w v : Word) := ∃ a b : Word, w = a ++ right :: b ∧ v = a ++ left :: b

theorem scan_step (w : Word) (h : 0 < (scan w).r) :
    Step w (scan w) (scan (scan w).up) ∧ Flip w (scan w).up := by
  induction w with
  | nil => simp [scan] at h
  | cons p w ih =>
    rw [scan] at h ⊢
    by_cases e : (mark p).l < (scan w).r
    · have hu : (join List.cons p w (mark p) (scan w)).up = p :: (scan w).up :=
        if_pos e
      rw [hu,scan]
      obtain ⟨st,a,b,hw,hv⟩ := ih (by omega)
      exact ⟨takeRight _ _ _ _ _ _ e st, p::a,b,congrArg (p :: ·) hw,congrArg (p :: ·) hv⟩
    · have hp : p = right := by
        simp only [join] at h
        cases p <;> simp [mark] at e h ⊢ <;> omega
      subst p
      have hu : (join List.cons right w (mark right) (scan w)).up = left :: w := if_neg e
      rw [hu,scan]
      exact ⟨takeLeft _ _ _ _ (mark left) _ e ⟨rfl,rfl,rfl⟩,[],w,rfl,rfl⟩

theorem flip_spec {w v : Word} (h : Flip w v) :
    nx v = nx w+1 ∧ ny v+1 = ny w ∧ anchors v = anchors w ∧ v.length=w.length := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  induction a with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons p a ih =>
    cases p <;> simp [nx,ny,anchors] at * <;> omega

abbrev Mode := Bool × Bool

def allowed (full : Bool) (n : Nat) : Prop := if full then 0 < n else n ≠ 1
def legal (f : Mode) (w : Word) := allowed f.1 (nx w) ∧ allowed f.2 (ny w)
def load (n : Nat) := n-1

/-- Put a virtual common mark on the first label of a monochromatic
class. On a boundary side that mark by itself means absence. -/
def pack (w : Word) : Word :=
  match w with
  | [] => []
  | p::v => if nx w = 0 ∨ ny w = 0 then both::v else p::v

def unpack (f : Mode) (w : Word) : Word :=
  match w with
  | both::v =>
      if f.1 = false ∧ nx v = 0 then right::v
      else if f.2 = false ∧ ny v = 0 then left::v else w
  | _ => w

def floorN (full : Bool) (v : Word) :=
  if full || (anchors v).headD false then 1 else 2

def offset (v : Word) := if v.isEmpty then 0 else 1

theorem nonempty_sizes (v : Word) (hv : v ≠ []) : 0 < nx v + ny v := by
  cases v with
  | nil => contradiction
  | cons p w => cases p <;> simp only [nx,ny] <;> omega

theorem pack_spec (f : Mode) (w : Word) (h : legal f w) :
    unpack f (pack w) = w ∧ (pack w).length = w.length ∧
    nx (pack w) = load (nx w) + offset (pack w) ∧
    ny (pack w) = load (ny w) + offset (pack w) ∧
    (w = [] ∨ (floorN f.1 (pack w) ≤ nx (pack w) ∧
                floorN f.2 (pack w) ≤ ny (pack w))) := by
  cases w with
  | nil => cases f <;> simp [pack,unpack,nx,ny,offset,load]
  | cons p w =>
    obtain ⟨a,b⟩ := f; cases a <;> cases b <;> cases p <;>
      simp [legal,allowed,nx,ny,pack,load] at h ⊢ <;>
      (try split) <;>
      simp [unpack,nx,ny,offset,floorN,anchors,beq_iff_eq] <;>
      (repeat' split) <;> (try simp_all) <;> omega

theorem unpack_spec (f : Mode) (v : Word) (ne : v ≠ []) (size : f=(false,false) → 2 ≤ v.length)
    (h : floorN f.1 v ≤ nx v ∧ floorN f.2 v ≤ ny v) :
    legal f (unpack f v) ∧ pack (unpack f v) = v := by
  cases v with
  | nil => contradiction
  | cons p w =>
    have extra : f=(false,false) → 0 < nx w + ny w := fun e => nonempty_sizes w (by intro ew; simp [ew,e] at size)
    obtain ⟨a,b⟩ := f; cases a <;> cases b <;> cases p <;>
      simp [legal,allowed,unpack,nx,ny,floorN,anchors,beq_iff_eq] at h ⊢ <;>
      (repeat' split) <;> simp [pack,nx,ny] <;> (repeat' split) <;> (try simp_all) <;> omega

def row (f : Mode) (w : Word) : Sig Word :=
  let v := pack w
  let a := floorN f.1 v
  let b := floorN f.2 v
  let s := scan v
  ⟨min s.l (nx v-a), min s.r (ny v-b), unpack f s.up, unpack f s.back⟩

def cost (f : Mode) (n : Nat) := if f=(true,false) then n else 0

theorem row_balance (f : Mode) (w : Word) (h : legal f w) :
    (row f w).r + load (nx w) + cost f (if ny w = 0 then 0 else 1) ≥
    (row f w).l + load (ny w) := by
  obtain ⟨_,_,x,y,g⟩ := pack_spec f w h
  rcases g with rfl | hg
  · simp [row,pack,ny,nx,load,scan,cost]
  have := scan_balance (pack w)
  simp only [row]
  have lim : floorN f.2 (pack w) ≤ floorN f.1 (pack w) +
      cost f (if ny w = 0 then 0 else 1) := by
    by_cases z : ny w = 0
    · cases w with
      | nil => simp [ny, pack, nx, floorN, anchors] at hg; split at hg <;> omega
      | cons p w => simp [pack,z,floorN,anchors]
    unfold floorN cost
    split <;> split <;> split <;> simp_all <;> try omega
    all_goals obtain ⟨a,b⟩ := f; simp_all
  unfold load at *
  omega

theorem row_step (f : Mode) (w : Word) (h : legal f w) (pos : 0 < (row f w).r) :
    let z := (row f w).up
    Step w (row f w) (row f z) ∧ legal f z ∧ z.length = w.length ∧
      load (nx z) = load (nx w)+1 ∧ load (ny z)+1 = load (ny w) := by
  let v := pack w
  let u := (scan v).up
  have ne : w ≠ [] := by intro e; subst w; cases f <;> contradiction
  obtain ⟨inv,len,x,y,g⟩ := pack_spec f w h
  obtain ⟨gx,gy⟩ := g.resolve_left ne
  change 0 < min (scan v).r (ny v-floorN f.2 v) at pos
  obtain ⟨st,flip⟩ := scan_step v (by omega)
  obtain ⟨back,l,r⟩ := st
  obtain ⟨dx,dy,anc,length⟩ := flip_spec flip
  have same (b : Bool) : floorN b u = floorN b v := by unfold floorN u; rw [anc]
  have s₁ := same f.1
  have s₂ := same f.2
  have ul : u.length = w.length := length.trans len
  have un : u ≠ [] := by simpa using (show u.length ≠ 0 by simpa [ul] using ne)
  have size : f=(false,false) → 2 ≤ u.length := by
    rw [ul]
    intro e
    cases w with
    | nil => contradiction
    | cons p t =>
      cases t with
      | nil => cases p <;> simp [legal,allowed,e,nx,ny] at h
      | cons => simp
  change floorN f.1 v ≤ nx v at gx
  change nx u = nx v+1 at dx
  change ny u+1 = ny v at dy
  obtain ⟨ok,rev⟩ := unpack_spec f u un size (by omega)
  obtain ⟨_,ll,xx,yy,_⟩ := pack_spec f _ ok
  rw [rev] at ll xx yy
  have off : offset u = offset v := by
    have vn : v ≠ [] := by simpa [v] using (show (pack w).length ≠ 0 by simpa [len] using ne)
    simp [offset,un,vn]
  change nx v = load (nx w)+offset v at x
  change ny v = load (ny w)+offset v at y
  refine ⟨?_,ok,ll.symm.trans ul,by change load (nx (unpack f u)) = _; omega,by change load (ny (unpack f u))+1 = _; omega⟩
  change Step w (row f w) (row f (unpack f u))
  change (scan u).back = v at back
  change (scan u).l = (scan v).l+1 at l
  change (scan u).r+1 = (scan v).r at r
  simp only [Step,row,rev,back]
  exact ⟨inv,by unfold v at *; omega,by unfold v at *; omega⟩

def combine (f : Mode) : Pair → Sig Pair
  | [] => ⟨0,0,[],[]⟩
  | w::ws => join List.cons w ws (row f w) (combine f ws)

def OK (f : Mode) (ws : Pair) := ∀ w ∈ ws, legal f w
def mass (g : Word → Nat) (ws : Pair) := (ws.map (load ∘ g)).sum
def shape (ws : Pair) := ws.map List.length

theorem combine_balance (f : Mode) (ws : Pair) (h : OK f ws) :
    (combine f ws).r + mass nx ws + cost f (support (ws.map ny)) ≥ (combine f ws).l + mass ny ws := by
  induction ws with
  | nil => simp [combine,cost,support,mass]
  | cons w ws ih =>
    simp only [OK,List.forall_mem_cons] at h
    have a := row_balance f w h.1
    have b := ih h.2
    simp only [combine,join,mass,List.map_cons,List.sum_cons,Function.comp_apply] at b ⊢
    simp only [cost,support,List.filter_cons] at a b ⊢
    by_cases z : ny w = 0 <;> by_cases m : f=(true,false) <;>
      simp [z,m] at a b ⊢ <;> omega

theorem combine_step (f : Mode) (ws : Pair) (h : OK f ws)
    (pos : 0 < (combine f ws).r) :
    let z := (combine f ws).up
    Step ws (combine f ws) (combine f z) ∧ OK f z ∧ shape z = shape ws ∧
      mass nx z = mass nx ws+1 ∧ mass ny z+1 = mass ny ws ∧
      support (z.map nx) ≤ support (ws.map nx)+1 ∧
      support (z.map ny) ≤ support (ws.map ny) := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    simp only [OK,List.forall_mem_cons] at h
    rw [combine] at pos ⊢
    by_cases e : (row f w).l < (combine f ws).r
    · have hu : (join List.cons w ws (row f w) (combine f ws)).up =
          w :: (combine f ws).up := if_pos e
      rw [hu]
      obtain ⟨a,b,c,d,g,i,j⟩ := ih h.2 (by omega)
      refine ⟨takeRight _ _ _ _ _ _ e a,?_,?_,?_,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨h.1,b⟩
      · exact congrArg (w.length :: ·) c
      · simp only [mass,List.map_cons,List.sum_cons] at d ⊢; omega
      · simp only [mass,List.map_cons,List.sum_cons] at g ⊢; omega
      · unfold support at i ⊢
        simp only [List.map_cons,List.filter_cons]; split <;> (try simp only [List.length_cons]) <;> omega
      · unfold support at j ⊢
        simp only [List.map_cons,List.filter_cons]; split <;> (try simp only [List.length_cons]) <;> omega
    · have hu : (join List.cons w ws (row f w) (combine f ws)).up =
          (row f w).up :: ws := if_neg e
      rw [hu]
      obtain ⟨a,b,c,d,g⟩ := row_step f w h.1 (by simp only [join] at pos; omega)
      refine ⟨takeLeft _ _ _ _ _ _ e a,?_,?_,?_,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨b,h.2⟩
      · simp [shape,c]
      · simp only [mass,List.map_cons,List.sum_cons,Function.comp_apply]; omega
      · simp only [mass,List.map_cons,List.sum_cons,Function.comp_apply]; omega
      · simp only [support,List.map_cons,List.filter_cons]
        split <;> split <;> (try simp only [List.length_cons]) <;> omega
      · have yn : ny w ≠ 0 := by unfold load at g; omega
        simp [support,List.filter_cons,yn]
        split <;> simp

def full (xs : List Nat) : Bool := !(xs.contains 0)
def mode (ws : Pair) : Mode := (full (ws.map nx),full (ws.map ny))
def bit (b : Bool) : Nat := if b then 1 else 0

theorem side (ws : Pair) (g : Word → Nat) (four : ws.length=4) (k : Nat) :
    hasDefect (ws.map g) k ↔
    (∀ w ∈ ws, allowed (full (ws.map g)) (g w)) ∧
    mass g ws + bit (full (ws.map g)) = k := by
  have len : (ws.map g).length=4 := by simp [four]
  have hd : ∀ xs : List Nat, xs.sum =
      (xs.map load).sum + support xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [load,support] at * <;> omega
  have e := hd (ws.map g)
  rw [List.map_map] at e
  rw [hasDefect,cyclic_iff]
  by_cases hz : 0 ∈ ws.map g
  · have lt : support (ws.map g) < 4 := by
      rw [← len]
      obtain ⟨l,r,eq⟩ := List.append_of_mem hz
      unfold support
      rw [eq,List.filter_append,List.length_append,List.length_append]
      have hl := List.length_filter_le (fun n : Nat => n != 0) l
      have hr := List.length_filter_le (fun n : Nat => n != 0) r
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false,List.length_cons]
      omega
    have nh : 1 ∉ ws.map g ↔ ∀ w ∈ ws, g w ≠ 1 := by simp
    rw [nh,or_iff_right (by omega)]
    simp only [allowed,bit,full,List.contains_iff_mem.mpr hz,Bool.not_true,
      Bool.false_eq_true,if_false,rank,mass,Nat.add_zero]
    exact and_congr_right fun _ => by omega
  · have eq : support (ws.map g) = 4 := by
      unfold support
      rw [List.filter_eq_self.mpr (by intro x hx; simp; exact fun e => hz (e ▸ hx)),len]
    have all : ∀ w ∈ ws, 0 < g w := fun w hw => Nat.pos_of_ne_zero
      (fun e => hz (List.mem_map.mpr ⟨w,hw,e⟩))
    have hf : full (ws.map g) = true := by simp [full,hz]
    simp only [allowed,bit,hf,if_true,rank,eq,Nat.le_refl,true_or,true_and,mass]
    exact ⟨fun h => ⟨all,by omega⟩,fun h => by omega⟩

def Fits (t : List Nat) (ws : Pair) (a b : Nat) :=
  shape ws = t ∧ hasDefect (ws.map nx) a ∧ hasDefect (ws.map ny) b

theorem fit_iff (t : List Nat) (ws : Pair) (a b : Nat) (four : t.length=4)
    (e : shape ws=t) :
    Fits t ws a b ↔ OK (mode ws) ws ∧
    mass nx ws + bit (mode ws).1 = a ∧ mass ny ws + bit (mode ws).2 = b := by
  have len : ws.length = 4 := by simpa [← e,shape] using four
  rw [Fits,side ws nx len, side ws ny len]
  simp only [OK,legal,mode,forall_and]
  exact ⟨fun h => ⟨⟨h.2.1.1,h.2.2.1⟩,h.2.1.2,h.2.2.2⟩,
         fun h => ⟨e,⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

def move (ws : Pair) := (combine (mode ws) ws).up
def undo (ws : Pair) := (combine (mode ws) ws).back
def Ready (ws : Pair) := 0 < (combine (mode ws) ws).r ∧ mode (move ws) = mode ws

/-- For a cyclic source of the prescribed nullities. A blocked word has
no assigned image. Do not use the raw candidate outside Ready. -/
def tryMove (ws : Pair) : Option Pair :=
  if 0 < (combine (mode ws) ws).r ∧ mode (move ws) = mode ws then some (move ws) else none

/-- Labels are positions in four fixed ordered classes. The inverse
recomputes both support flags from the image, with no auxiliary data. -/
theorem move_spec (t : List Nat) (four : t.length=4) (k : Nat) (ws : Pair)
    (src : Fits t ws k (k+2)) (h : Ready ws) :
    Fits t (move ws) (k+1) (k+1) ∧ undo (move ws) = ws := by
  obtain ⟨ok,x,y⟩ := (fit_iff _ _ _ _ four src.1).mp src
  obtain ⟨st,b,e,l,r,_⟩ := combine_step _ _ ok h.1
  constructor
  · apply (fit_iff t (move ws) _ _ four (e.trans src.1)).mpr
    rw [h.2]
    unfold move
    exact ⟨b,by omega,by omega⟩
  · unfold undo
    rw [h.2]
    exact st.1

theorem injective (t : List Nat) (four : t.length=4) (k : Nat) (u v : Pair)
    (hu : Fits t u k (k+2)) (du : Ready u)
    (hv : Fits t v k (k+2)) (dv : Ready v) (eq : move u = move v) :
    u = v := by
  exact (move_spec t four k u hu du).2.symm.trans
    ((congrArg undo eq).trans (move_spec t four k v hv dv).2)

theorem full_support (xs : List Nat) : full xs = true ↔ support xs = xs.length := by
  rw [show full xs = true ↔ 0 ∉ xs by simp [full]]
  constructor
  · intro h
    unfold support
    rw [List.filter_eq_self.mpr (by intro x hx; simp; exact fun e => h (e ▸ hx))]
  · intro eq hz
    obtain ⟨l,r,e⟩ := List.append_of_mem hz
    unfold support at eq
    rw [e,List.filter_append,List.length_append,List.length_append] at eq
    have hl := List.length_filter_le (fun n : Nat => n != 0) l
    have hr := List.length_filter_le (fun n : Nat => n != 0) r
    simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,if_false,List.length_cons] at eq
    omega

theorem missing (ws : Pair) (g : Word → Nat) (h : 0 ∈ shape ws)
    (empty : g [] = 0) : full (ws.map g) = false := by
  obtain ⟨w,hw,e⟩ := List.mem_map.mp h
  have hz : 0 ∈ ws.map g := List.mem_map.mpr
    ⟨w,hw,(congrArg g (List.length_eq_zero_iff.mp e)).trans empty⟩
  simp [full,hz]

/-- Two possible obstructions only. A move may fill the last hole on
the left. A completely cancelled signature requires full left support
and exactly three occupied classes on the right. -/
theorem remaining (t : List Nat) (four : t.length=4) (k : Nat) (ws : Pair)
    (src : Fits t ws k (k+2)) (blocked : ¬Ready ws) :
    0 ∉ t ∧
    ((support (ws.map nx)=3 ∧ full ((move ws).map nx)=true ∧
        0 < (combine (mode ws) ws).r) ∨
     (full (ws.map nx)=true ∧ support (ws.map ny)=3 ∧
        (combine (mode ws) ws).r=0 ∧ (combine (mode ws) ws).l=0)) := by
  obtain ⟨ok,x,y⟩ := (fit_iff _ _ _ _ four src.1).mp src
  have bal := combine_balance _ _ ok
  have len : ws.length=4 := by simpa [← src.1,shape] using four
  have bound (g : Word → Nat) : support (ws.map g) ≤ 4 := by
    simpa [support,len] using List.length_filter_le (fun n : Nat => n != 0) (ws.map g)
  have poscase (pos : 0 < (combine (mode ws) ws).r) :
      0 ∉ t ∧ support (ws.map nx)=3 ∧ full ((move ws).map nx)=true := by
    obtain ⟨_,valid,e,_,_,sx,sy⟩ := combine_step _ _ ok pos
    change shape (move ws) = shape ws at e
    have ne : (mode (move ws)) ≠ mode ws := fun h => blocked ⟨pos,h⟩
    have len' : (move ws).length = 4 := by simpa [shape,len] using congrArg List.length e
    have keep (g : Word → Nat) (flag : Bool) (a : ∀ w ∈ move ws, allowed flag (g w))
        (yes : flag=true) : full ((move ws).map g) = true := by
      subst flag
      have hn : 0 ∉ (move ws).map g := by
        intro hz
        obtain ⟨w,hw,eq⟩ := List.mem_map.mp hz
        have := a w hw
        simp [allowed,eq] at this
      simp [full,hn]
    have fx := keep nx (mode ws).1 (fun w hw => (valid w hw).1)
    have fy := keep ny (mode ws).2 (fun w hw => (valid w hw).2)
    have eqy : full ((move ws).map ny) = full (ws.map ny) := by
      by_cases yes : full (ws.map ny)=true
      · exact (fy yes).trans yes.symm
      have hy := full_support (ws.map ny)
      have hz := full_support ((move ws).map ny)
      simp only [List.length_map,len,len'] at hy hz
      change support ((move ws).map ny) ≤ support (ws.map ny) at sy
      have := bound ny
      have notfull : full ((move ws).map ny) ≠ true := fun h => yes (hy.mpr (by have := hz.mp h; omega))
      simp at notfull yes
      exact notfull.trans yes.symm
    have diff : full ((move ws).map nx) ≠ full (ws.map nx) :=
      fun h => ne (Prod.ext h eqy)
    have nx0 : full (ws.map nx) ≠ true := fun yes => diff ((fx yes).trans yes.symm)
    have nx1 : full ((move ws).map nx)=true := by
      simp at nx0
      simp [nx0] at diff
      exact diff
    have ht : 0 ∉ t := by
      intro z
      have q := missing (move ws) nx (by rw [e,src.1]; exact z) rfl
      rw [q] at nx1
      contradiction
    have hy := full_support (ws.map nx)
    have hz := full_support ((move ws).map nx)
    simp only [List.length_map,len,len'] at hy hz
    change support ((move ws).map nx) ≤ support (ws.map nx)+1 at sx
    have := bound nx
    have := hz.mp nx1
    have := mt hy.mpr nx0
    exact ⟨ht,by omega,nx1⟩
  by_cases pos : 0 < (combine (mode ws) ws).r
  · obtain ⟨h,a,b⟩ := poscase pos
    exact ⟨h,.inl ⟨a,b,pos⟩⟩
  have bad : mode ws = (true,false) := by
    apply Classical.byContradiction
    intro h
    simp [cost,h] at bal
    unfold bit at x y
    split at x <;> split at y <;> omega
  have nf : full (ws.map nx)=true := congrArg Prod.fst bad
  have ht : 0 ∉ t := by
    intro z
    have q := missing ws nx (by rw [src.1]; exact z) rfl
    rw [q] at nf
    contradiction
  have yf : full (ws.map ny)=false := congrArg Prod.snd bad
  have hy := full_support (ws.map ny)
  simp only [List.length_map,len] at hy
  have := bound ny
  have := mt hy.mpr (show full (ws.map ny) ≠ true by simp [yf])
  rw [bad] at x y
  rw [show cost (mode ws) (support (ws.map ny)) = support (ws.map ny) by simp [bad,cost]] at bal
  simp [bit] at x y
  exact ⟨ht,.inr ⟨nf,by omega,by omega,by omega⟩⟩

/-- A complete source family, without a test on the computed move.
Here a three-class left support is only a possible obstacle on a
full union. A smaller left support always works. -/
theorem covered (t : List Nat) (four : t.length=4) (k : Nat) (ws : Pair)
    (src : Fits t ws k (k+2))
    (scope : 0 ∈ t ∨ support (ws.map nx) ≤ 2 ∨
      (full (ws.map nx)=true ∧ support (ws.map ny)≠3)) :
    Fits t (move ws) (k+1) (k+1) ∧ undo (move ws) = ws := by
  apply move_spec t four k ws src
  apply Classical.byContradiction
  intro neg
  obtain ⟨ht,alt⟩ := remaining t four k ws src neg
  have len : ws.length=4 := by simpa [← src.1,shape] using four
  have h := full_support (ws.map nx)
  rw [List.length_map,len] at h
  rcases scope with empty | small | ⟨all,ne⟩
  · exact ht empty
  · rcases alt with a | b
    · omega
    · have := h.mp b.1; omega
  · have := h.mp all
    rcases alt with a | b
    · omega
    · exact ne b.2.1

theorem tryMove_spec (t : List Nat) (four : t.length=4) (k : Nat) (ws z : Pair)
    (src : Fits t ws k (k+2)) (h : tryMove ws = some z) :
    Fits t z (k+1) (k+1) ∧ undo z = ws := by
  unfold tryMove at h
  split at h
  · rename_i good
    cases h
    exact move_spec t four k ws src good
  · contradiction

#print axioms tryMove_spec
#print axioms covered
#print axioms move_spec
#print axioms injective
#print axioms remaining
end Paired.Move
