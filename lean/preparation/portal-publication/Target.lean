import Mathlib

/-- The label offset from the base order at a cycle vertex and its internal weight. -/
def DDMOGMinimumOrnamentCycleLength.cycleEntries (L : ℕ) (offsets : List ℕ) : List (ℕ × ℤ) :=
  (List.range offsets.length).map fun i =>
    let start := (i / L) * L
    let position := i % L
    let predecessor := start + (position + L - 1) % L
    let successor := start + (position + 1) % L
    let incoming : ℤ := offsets[predecessor]?.getD 0
    let outgoing : ℤ := offsets[successor]?.getD 0
    (offsets[i]?.getD 0, incoming - outgoing)

/-- Each distinct positive weight magnitude uses the base vertex with that label. -/
def DDMOGMinimumOrnamentCycleLength.attachmentLabels (entries : List (ℕ × ℤ)) : List ℕ :=
  ((entries.map fun entry => entry.2.natAbs).filter (· != 0)).eraseDups

def DDMOGMinimumOrnamentCycleLength.labelSum (n : ℕ) (entries : List (ℕ × ℤ)) (weight : ℤ) : ℕ :=
  ((entries.filter fun entry => entry.2 == weight).map fun entry => n + entry.1).sum

def DDMOGMinimumOrnamentCycleLength.balancedAt (n : ℕ) (entries : List (ℕ × ℤ)) (a : ℕ) : Prop :=
  a ≤ n ∧
    DDMOGMinimumOrnamentCycleLength.labelSum n entries a =
      DDMOGMinimumOrnamentCycleLength.labelSum n entries (-(a : ℤ))

/-- The unshifted weighted join is DDM precisely under these local conditions.
Any base order can be realized by an edgeless DDM base, with labels 1 through n. -/
def DDMOGMinimumOrnamentCycleLength.Feasible (p s L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ (n : ℕ) (offsets : List ℕ),
    offsets.Perm (List.range' 1 (p * L)) ∧
      let entries := DDMOGMinimumOrnamentCycleLength.cycleEntries L offsets
      let sites := DDMOGMinimumOrnamentCycleLength.attachmentLabels entries
      sites.length = s ∧ ∀ a ∈ sites, DDMOGMinimumOrnamentCycleLength.balancedAt n entries a

/-- At a fixed length, enumerate the permutations of the offsets. For each
permutation, the balance equations are affine in the base order. The search
through base orders 0 through (p * L)^2 includes a witness whenever one exists. -/
def DDMOGMinimumOrnamentCycleLength.feasibleLength (p s L : ℕ) : Bool :=
  let m := p * L
  (List.range' 1 m).permutations.any fun offsets =>
    let entries := DDMOGMinimumOrnamentCycleLength.cycleEntries L offsets
    let sites := DDMOGMinimumOrnamentCycleLength.attachmentLabels entries
    sites.length == s &&
      (List.range (m * m + 1)).any fun n =>
        sites.all fun a =>
          decide (a ≤ n) &&
            (DDMOGMinimumOrnamentCycleLength.labelSum n entries a ==
              DDMOGMinimumOrnamentCycleLength.labelSum n entries (-(a : ℤ)))

/-- Search lengths 3 through 4 * s, in increasing order. -/
def DDMOGMinimumOrnamentCycleLength.leastCycleLength (p s : ℕ) : Option ℕ :=
  (List.range' 3 (4 * s - 2)).find? (DDMOGMinimumOrnamentCycleLength.feasibleLength p s)

/-- For every pair of positive parameters the search returns a length, it is
attained, and every feasible common cycle length is at least that length. -/
def wishpool_target_prop : Prop :=
  ∀ p s : ℕ, 0 < p → 0 < s →
    match DDMOGMinimumOrnamentCycleLength.leastCycleLength p s with
    | none => False
    | some L =>
      DDMOGMinimumOrnamentCycleLength.Feasible p s L ∧
        ∀ K : ℕ, DDMOGMinimumOrnamentCycleLength.Feasible p s K → L ≤ K
