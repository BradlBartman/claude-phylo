import ShaliziPhylo.TauCetiBridge
import ShaliziPhylo.Parsimony
import ShaliziPhylo.Integrated
import ShaliziPhylo.Patterns
import ShaliziPhylo.Consistency
import ShaliziPhylo.Dependence
import ShaliziPhylo.Mixing
import ShaliziPhylo.Integration
import ShaliziPhylo.MCMC
import ShaliziPhylo.TreeSpace

/-! Axiom audit of the headline results (no `sorryAx` should appear). -/
#print axioms ShaliziPhylo.tendsto_log_evidence
#print axioms ShaliziPhylo.tendsto_log_post
#print axioms ShaliziPhylo.empFreq_tendsto_ae
#print axioms ShaliziPhylo.topological_consistency
#print axioms ShaliziPhylo.topological_rate
#print axioms ShaliziPhylo.topological_consistency_robust
#print axioms ShaliziPhylo.integral_sum_sq_empFreq_le
#print axioms ShaliziPhylo.topology_error_bound
#print axioms ShaliziPhylo.topology_error_bound_nucleotide
#print axioms ShaliziPhylo.topology_error_bound_aminoAcid
#print axioms ShaliziPhylo.topology_error_bound_threeDi
#print axioms ShaliziPhylo.LagIndep.corrDecay
#print axioms ShaliziPhylo.ae_tendsto_avg_of_var_le
#print axioms ShaliziPhylo.empFreq_tendsto_ae_of_corrDecay
#print axioms ShaliziPhylo.topological_consistency_of_corrDecay
#print axioms ShaliziPhylo.topological_rate_of_corrDecay
#print axioms ShaliziPhylo.integral_sum_sq_empFreq_le_of_corrDecay
#print axioms ShaliziPhylo.topology_error_bound_of_corrDecay
#print axioms ShaliziPhylo.logOdds_shift
#print axioms ShaliziPhylo.plugPost_eq_tilt
#print axioms ShaliziPhylo.tvDist_tilt_le
#print axioms ShaliziPhylo.tvDist_tilt_le_tanh
#print axioms ShaliziPhylo.abs_cladeProb_sub_le
#print axioms ShaliziPhylo.mixVar_eq
#print axioms ShaliziPhylo.within_le_mixVar
#print axioms ShaliziPhylo.abs_mixMean_sub_le
#print axioms ShaliziPhylo.MCMC.flowIn_eq_flowOut
#print axioms ShaliziPhylo.MCMC.survival_ge
#print axioms ShaliziPhylo.MCMC.survival_prob_ge
#print axioms ShaliziPhylo.MCMC.flowOut_le_bdry
#print axioms ShaliziPhylo.MCMC.bdry_ratio_le
#print axioms ShaliziPhylo.MCMC.trapping_local
#print axioms ShaliziPhylo.MCMC.trapping_tempered
#print axioms ShaliziPhylo.MCMC.flowOut_indep
#print axioms ShaliziPhylo.MCMC.stay_le_pow
#print axioms ShaliziPhylo.MCMC.survival_prob_le
#print axioms ShaliziPhylo.MCMC.pow_le_exp_neg
#print axioms ShaliziPhylo.MCMC.escapeRate_covering
#print axioms ShaliziPhylo.MCMC.modeJump_escape

/-! Tree-space escape times on the real state space (`TreeSpace.lean`). -/
#print axioms ShaliziPhylo.flowIn_eq_flowOut
#print axioms ShaliziPhylo.surv_succ
#print axioms ShaliziPhylo.survMass_ge
#print axioms ShaliziPhylo.le_mul_flowOut_of_survMass_eq_zero
#print axioms ShaliziPhylo.flowOut_le_eps
#print axioms ShaliziPhylo.flowOut_le_wall
#print axioms ShaliziPhylo.flowOut_le_wall_mul
#print axioms ShaliziPhylo.escape_time_ge_of_wall
#print axioms ShaliziPhylo.not_exists_uniform_escape
#print axioms ShaliziPhylo.surv_le_pow
#print axioms ShaliziPhylo.killIter_compl_eq_zero
#print axioms ShaliziPhylo.killIter_add
#print axioms ShaliziPhylo.surv_le_pow_block
#print axioms ShaliziPhylo.lintegral_finsetSum
#print axioms ShaliziPhylo.flowOut_le_sum
#print axioms ShaliziPhylo.flowOut_le_two
#print axioms ShaliziPhylo.escape_time_ge_of_mixture
#print axioms ShaliziPhylo.measurable_topo
#print axioms ShaliziPhylo.measurableSet_topoCut

-- Fixes prompted by Redelings & Suchard (2005), BAli-Phy (2006, 2021)
#print axioms ShaliziPhylo.tilt_odds_le
#print axioms ShaliziPhylo.tilt_le_of_odds
#print axioms ShaliziPhylo.geomProfile_nonneg
#print axioms ShaliziPhylo.geom_range_le
#print axioms ShaliziPhylo.inflation_geomProfile_le
#print axioms ShaliziPhylo.one_le_inflation_geom
#print axioms ShaliziPhylo.integral_sum_sq_empFreq_le_loci

-- Heat-bath escape: the mechanism separating Stefankovic-Vigoda from Mossel-Vigoda
#print axioms ShaliziPhylo.MCMC.Orbits.symm
#print axioms ShaliziPhylo.MCMC.heatBath_isChain
#print axioms ShaliziPhylo.MCMC.escapeRate_heatBath
#print axioms ShaliziPhylo.MCMC.heatBath_stay_le

-- Drift: the formalized engine of Stefankovic-Vigoda Theorem 1.1, and its converse
#print axioms ShaliziPhylo.MCMC.stay_antitone
#print axioms ShaliziPhylo.MCMC.sum_stay_le_of_drift
#print axioms ShaliziPhylo.MCMC.stay_le_of_drift
#print axioms ShaliziPhylo.MCMC.drift_rate_le_of_trapped

-- Foster-Lyapunov, geometric drift, and the greedy-descent bridge
#print axioms ShaliziPhylo.MCMC.FosterLyapunov.drift
#print axioms ShaliziPhylo.MCMC.sum_stay_le_of_fosterLyapunov
#print axioms ShaliziPhylo.MCMC.stay_le_pow_of_geomDrift
#print axioms ShaliziPhylo.MCMC.drift_of_hasDescent

-- The parsimony dominance mechanism behind Stefankovic-Vigoda Lemma 2.1
#print axioms ShaliziPhylo.Parsimony.sum_pow_le_total_mul
#print axioms ShaliziPhylo.Parsimony.mul_pow_le_sum_pow
#print axioms ShaliziPhylo.Parsimony.sum_pow_lt_of_exponent_lt

-- The Tau Ceti bridge: finite chains as kernels, and the bottleneck correspondence
#print axioms ShaliziPhylo.Bridge.sum_smul_dirac_apply
#print axioms ShaliziPhylo.Bridge.toMeasure_real
#print axioms ShaliziPhylo.Bridge.isMarkovKernel_toKernel
#print axioms ShaliziPhylo.Bridge.setLIntegral_toMeasure
#print axioms ShaliziPhylo.Bridge.compProd_prod_real
#print axioms ShaliziPhylo.Bridge.bottleneckRatioOf_eq
#print axioms ShaliziPhylo.Bridge.lintegral_toMeasure
#print axioms ShaliziPhylo.Bridge.invariant_toKernel
#print axioms ShaliziPhylo.Bridge.mixingTime_ge_of_flowOut_le
