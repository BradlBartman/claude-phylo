import ShaliziPhylo.Integrated
import ShaliziPhylo.Patterns
import ShaliziPhylo.Consistency
import ShaliziPhylo.Dependence
import ShaliziPhylo.Mixing
import ShaliziPhylo.Integration
import ShaliziPhylo.MCMC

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
