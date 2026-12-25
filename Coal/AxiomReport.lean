import Coal

/-! Prints the axioms that the main results rest on.  Not part of the build. -/

-- the mean coalescence time is less than the largest commute time (Theorem 1.1)
#print axioms Coal.mergeTime_le_commuteTime
#print axioms Coal.mergeTime_lt_commuteTime
#print axioms Coal.commuteTime_le_hitTime
#print axioms Coal.consensusTime_le
#print axioms Coal.mergeTime_eq_consensusTime
#print axioms Coal.mergeTime_le_univ
-- no constant below 1/2 for the commute time, none below 1 for the hitting time
#print axioms Coal.complete_mergeTime
#print axioms Coal.complete_commuteTime
#print axioms Coal.half_le_of_bound
#print axioms Coal.one_le_of_bound
-- voter models on graphs (Theorem 1.2)
#print axioms Coal.deathBirth_lt
#print axioms Coal.birthDeath_lt
#print axioms Coal.birthDeath_lt_quarter
-- Kemeny's constant (Theorem 1.3)
#print axioms Coal.mergeTime_le
#print axioms Coal.Rev.coalescence_le
-- two walks (Proposition 4.1 and what follows)
#print axioms Coal.mean_mergeTime_le
#print axioms Coal.oneSided_mergeTime_le
#print axioms Coal.mergeTime_pair_le
#print axioms Coal.mergeTime_triangle
-- first meetings of independent walks (Propositions 4.2, 4.3 and 4.4)
#print axioms Coal.sum_meetTime_le
#print axioms Coal.oneSided_meetTime_le
#print axioms Coal.sum_oneSided_meetTime_le
#print axioms Coal.meetTime_pair_le
#print axioms Coal.oneSided_mergeTime_lt
#print axioms Coal.mergeTime_pair_le_half
-- the constants in these propositions can't be improved (4.4: not below 1)
#print axioms Coal.inv_le_of_meet_bound
#print axioms Coal.one_le_of_oneSided_bound
#print axioms Coal.one_le_of_pair_bound
#print axioms Coal.twoStates_oneSided
#print axioms Coal.complete_sum_meetTime
-- the theorem of Micchelli and Willoughby, and the eigenvalues of a chain
#print axioms MicchelliWilloughby.micchelli_willoughby
#print axioms Coal.Rev.IsHit.exists_ladder
-- checks of the definitions
#print axioms Coal.mergeTime_pair
#print axioms Coal.aemeasurable_hit
#print axioms Coal.meanHit_walk
#print axioms Coal.meanHit_eq_unif
#print axioms Coal.kemenyTime_eq
#print axioms Coal.kemenyTime_lt_top
#print axioms Coal.mergeTime_lt_top
#print axioms Coal.commuteTime_lt_top
#print axioms Coal.irreducible_of_kemeny
