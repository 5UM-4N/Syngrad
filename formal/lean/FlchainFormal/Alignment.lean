import FlchainFormal.Spec52.Alignment

/-!
Spec 54, chain/pallets/aggregation/src/alignment.rs. The cap is computed once
from the original cohort. The running aggregate and the value removed from
it now both use clipped terms. Reuse the unchanged saturated accumulator,
norm and scoring primitives from the explicitly historical model.
-/
namespace FlchainFormal.Alignment
open FlchainFormal.Spec52.Alignment hiding alignmentBps

def clip (cap : Int) (xs : List Int) : List Int := xs.map (clampI (-cap) cap)

def scoreAt (cap : Int) (sk : List (List Int)) : List Int :=
  let clipped := sk.map (clip cap)
  let totals := aggregate sat128 (sk.headD []).length clipped
  let pairs := clipped.map (rawNormGo sat128 cap 0 0 totals)
  pairs.map (fun p => finalScore sat128 (cohortScale (pairs.map Prod.snd)) p.1 p.2)

def alignmentBps (sk : List (List Int)) (capX100 : Nat) : List Int :=
  if rejects sk then [] else scoreAt (coordinateCap sat128 sk capX100) sk

theorem clip_idempotent (c x : Int) (hc : 0 ≤ c) :
    clampI (-c) c (clampI (-c) c x) = clampI (-c) c x := by
  unfold clampI
  repeat
    first | omega | split

/-- Cap changes must be analysed separately. A new median can change all scores. -/
theorem same_clipped_inputs (a b : List (List Int)) (n : Nat)
    (validA : rejects a = false) (validB : rejects b = false)
    (dim : (a.headD []).length = (b.headD []).length)
    (caps : coordinateCap sat128 a n = coordinateCap sat128 b n)
    (same : a.map (clip (coordinateCap sat128 b n)) = b.map (clip (coordinateCap sat128 b n))) :
    alignmentBps a n = alignmentBps b n := by
  simp only [alignmentBps, validA, validB, scoreAt, caps, dim, same]

def cohort (x : Int) := List.replicate 6 (List.replicate 4 (100 : Int)) ++ [List.replicate 4 x]

/-- Matches a_peer_spike_cannot_flip_the_clipped_leave_one_out_direction. -/
theorem spike_regression :
    alignmentBps (cohort (-1000000)) 400 = alignmentBps (cohort (-400)) 400 ∧
    alignmentBps (cohort (-400)) 400 = [10000,10000,10000,10000,10000,10000,-10000] := by
  decide +kernel

#print axioms clip_idempotent
#print axioms same_clipped_inputs
#print axioms spike_regression
end FlchainFormal.Alignment
