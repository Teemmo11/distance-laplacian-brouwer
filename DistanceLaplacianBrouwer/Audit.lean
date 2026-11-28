import DistanceLaplacianBrouwer

/-!
# Axiom Audit

Verify that every main theorem depends ONLY on Lean's standard logical axioms
(`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorryAx` and zero custom axioms.
-/

#print axioms DistanceLaplacianBrouwer.schurHorn_le
#print axioms DistanceLaplacianBrouwer.kyFan_add_le
#print axioms DistanceLaplacianBrouwer.theorem1_all_paths_violate
#print axioms DistanceLaplacianBrouwer.theorem2_algebraic_bound
#print axioms DistanceLaplacianBrouwer.theorem2_bounded_diameter
#print axioms DistanceLaplacianBrouwer.shrinking_vertex_cover_lemma
#print axioms DistanceLaplacianBrouwer.vertexCover_laplacian_bound
#print axioms DistanceLaplacianBrouwer.theorem3_delta_n_minus_2_upper
#print axioms DistanceLaplacianBrouwer.theorem3_broom34_sharpness
#print axioms DistanceLaplacianBrouwer.theorem4_all_cycles_satisfy
