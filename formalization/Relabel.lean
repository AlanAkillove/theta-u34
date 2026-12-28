import Double
namespace Paired.Band

/-- Put the two distinguished axes first. The other two keep their order. -/
local macro "align_pair" : tactic => `(tactic| (
  repeat (apply congrArg (fun h => Packet.read _ h _) <;> funext)
  simp only [raw_eq,entry,raw_formula,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,
    or_comm,or_left_comm]))


theorem move02 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 0 2 f a b c d = onePair k f a c b d := by
  have mask : (dual 0 2 f).mask = (f,!f,f,!f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange c b]
  align_pair

theorem move03 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 0 3 f a b c d = onePair k f a d b c := by
  have mask : (dual 0 3 f).mask = (f,!f,!f,f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange d b,read_exchange d c]
  align_pair

theorem move10 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 1 0 f a b c d = onePair k f b a c d := by
  have mask : (dual 1 0 f).mask = (f,f,!f,!f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange b a]
  align_pair

theorem move12 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 1 2 f a b c d = onePair k f b c a d := by
  have mask : (dual 1 2 f).mask = (!f,f,f,!f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange c a,read_exchange b a]
  align_pair

theorem move13 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 1 3 f a b c d = onePair k f b d a c := by
  have mask : (dual 1 3 f).mask = (!f,f,!f,f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange d a,read_exchange d c,read_exchange b a]
  align_pair

theorem move20 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 2 0 f a b c d = onePair k f c a b d := by
  have mask : (dual 2 0 f).mask = (f,!f,f,!f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange c a,read_exchange c b]
  align_pair

theorem move21 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 2 1 f a b c d = onePair k f c b a d := by
  have mask : (dual 2 1 f).mask = (!f,f,f,!f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange c b,read_exchange c a,read_exchange b a]
  align_pair

theorem move23 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 2 3 f a b c d = onePair k f c d a b := by
  have mask : (dual 2 3 f).mask = (!f,!f,f,f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange d a,read_exchange d b,read_exchange c a,read_exchange c b]
  align_pair

theorem move30 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 3 0 f a b c d = onePair k f d a b c := by
  have mask : (dual 3 0 f).mask = (f,!f,!f,f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange d a,read_exchange d b,read_exchange d c]
  align_pair

theorem move31 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 3 1 f a b c d = onePair k f d b a c := by
  have mask : (dual 3 1 f).mask = (!f,f,!f,f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange d b,read_exchange d a,read_exchange d c,read_exchange b a]
  align_pair

theorem move32 (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 3 2 f a b c d = onePair k f d c a b := by
  have mask : (dual 3 2 f).mask = (!f,!f,f,f) := by cases f <;> rfl
  unfold directedPair onePair
  rw [mask]
  unfold cell
  simp only [read_exchange d c,read_exchange d a,read_exchange d b,read_exchange c a,read_exchange c b]
  align_pair


def bothPair (k : Nat) (f : Bool) (a b c d : Packet) :=
  onePair k f a b c d + onePair k f b a c d

def joint (k : Nat) (a b c d : Packet) :=
  bothPair k false a b c d + bothPair k true a b c d

theorem expand_dual (k : Nat) (a b c d : Packet) :
    assigned .boundary k (a,b,c,d) =
    joint k a b c d + joint k a c b d + joint k a d b c +
    joint k b c a d + joint k b d a c + joint k c d a b := by
  have diag (i : Nat) (f : Bool) : directedPair k i i f a b c d = 0 := dual_diag _ _ _ _
  change ((tickets .boundary).map fun t => cell t.mask (charge .boundary k t) (a,b,c,d)).sum = _
  simp only [tickets,show axes=[0,1,2,3] by rfl, sum_flat, List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Int.add_zero]
  have defn (i j : Nat) (f : Bool) : cell (dual i j f).mask (charge .boundary k (dual i j f))
      (a,b,c,d) = directedPair k i j f a b c d := rfl
  simp only [defn,diag,first_pair,move02,move03,move10,move12,move13,
    move20,move21,move23,move30,move31,move32,joint,bothPair,Int.add_zero,Int.zero_add]
  ac_rfl

#print axioms expand_dual

end Paired.Band
