import UnitDistance
#check UnitDistance.sameLayerWords
#print UnitDistance.sameCounts
#print UnitDistance.summand
#print UnitDistance.Term.valid
#print UnitDistance.column
#print UnitDistance.onLine
#print axioms UnitDistance.detZero
#print axioms UnitDistance.expand
#print axioms UnitDistance.diagonal2
#print axioms UnitDistance.sameLayer
#print axioms UnitDistance.evalRho
#print axioms UnitDistance.coeffs
#print axioms UnitDistance.sameLayerOfPoles
#print axioms UnitDistance.sameLayerLine
#print axioms UnitDistance.balanceOfCounts
#print axioms UnitDistance.sameLayerWords
#check UnitDistance.distinctPoles
#check UnitDistance.sameLayerDistinct
#print UnitDistance.pole
#print axioms UnitDistance.eliminationStep
#print axioms UnitDistance.reciprocalIndependent
#print axioms UnitDistance.lettersSeparate
#print axioms UnitDistance.wordDifferenceNe
#print axioms UnitDistance.distinctPoles
#print axioms UnitDistance.sameLayerDistinct

-- Stage 3. Inspect the exact formulas and the obligations at the interface.
#print UnitDistance.Coord
#print UnitDistance.monoCoeff
#print UnitDistance.formalV
#check UnitDistance.formalV_ne
#print UnitDistance.IsIndeterminate
#print UnitDistance.evalIntPoly
#print UnitDistance.v
#check UnitDistance.evalCleared
#check UnitDistance.v_ne
#check UnitDistance.shiftsNodup
#check UnitDistance.distinctGridPoles
#check UnitDistance.sameLayerGrid
#print axioms UnitDistance.formalV_injective
#print axioms UnitDistance.formalV_ne
#print axioms UnitDistance.evalCleared
#print axioms UnitDistance.v_injective
#print axioms UnitDistance.v_ne
#print axioms UnitDistance.shiftsNodup
#print axioms UnitDistance.distinctGridPoles
#print axioms UnitDistance.sameLayerGrid

-- Concrete characteristic-zero field and local ring
open UnitDistance.Model
#check Z_indeterminate
#check unit_recip
#check pos_ne
#print axioms UnitDistance.Model.charK
#print axioms UnitDistance.Model.charR
#print axioms UnitDistance.Model.nzd
#print axioms UnitDistance.Model.eval_as_poly
#print axioms UnitDistance.Model.Z_indeterminate
#print axioms UnitDistance.Model.integral
#print axioms UnitDistance.Model.atZero
#print axioms UnitDistance.Model.scalars
#print axioms UnitDistance.Model.z_ne
#print axioms UnitDistance.Model.eval_z
#print axioms UnitDistance.Model.unit_recip
#print axioms UnitDistance.Model.left_pos
#print axioms UnitDistance.Model.right_pos
#print axioms UnitDistance.Model.pos_ne

-- Cleared determinant to the same-layer lemma
#print UnitDistance.Cleared.num
#print UnitDistance.Cleared.Swapped
#print UnitDistance.Model.jet
#print UnitDistance.Model.Grid
#print UnitDistance.Model.Data
#print UnitDistance.Model.Grid.rep
#print UnitDistance.Model.Aligned
#check UnitDistance.Cleared.two_poles
#check UnitDistance.Model.sameLayerOfIdentity
#print axioms UnitDistance.Cleared.factor
#print axioms UnitDistance.Cleared.at_pole
#print axioms UnitDistance.Cleared.omit_ne
#print axioms UnitDistance.Cleared.two_poles
#print axioms UnitDistance.Model.gamma_B
#print axioms UnitDistance.Model.gamma_ne
#print axioms UnitDistance.Model.jet_val
#print axioms UnitDistance.Model.Grid.inj
#print axioms UnitDistance.Model.counts
#print axioms UnitDistance.Model.Grid.same
#print axioms UnitDistance.Model.remove_scale
#print axioms UnitDistance.Model.sameLayerOfIdentity

-- A root is a polynomial identity in the other variable
#print UnitDistance.Cleared.Dead
#print UnitDistance.Cleared.Root
#check UnitDistance.Cleared.one_root
#check UnitDistance.Cleared.root_bound
#check UnitDistance.Model.grid_root_bound
#print axioms UnitDistance.Cleared.divided
#print axioms UnitDistance.Cleared.three
#print axioms UnitDistance.Cleared.Dead.zero
#print axioms UnitDistance.Cleared.lift_inj
#print axioms UnitDistance.Cleared.num_eval
#print axioms UnitDistance.Cleared.sum_quad
#print axioms UnitDistance.Cleared.detect
#print axioms UnitDistance.Cleared.one_root
#print axioms UnitDistance.Cleared.root_bound
#print axioms UnitDistance.Model.jet_dead
#print axioms UnitDistance.Model.grid_root_bound

-- Local mod-two argument
#print UnitDistance.Model.Labels
#print UnitDistance.Model.Labels.PX
#print UnitDistance.Model.Labels.PY
#check UnitDistance.Model.Labels.binary
#print axioms UnitDistance.Model.liftZ_inj
#print axioms UnitDistance.Model.liftZ_X
#print axioms UnitDistance.Model.modTwo_X
#print axioms UnitDistance.Model.Labels.coeff_bit
#print axioms UnitDistance.Model.Labels.mod_inj
#print axioms UnitDistance.Model.Labels.sx_inj
#print axioms UnitDistance.Model.Labels.frob
#print axioms UnitDistance.Model.Labels.reduce_cross
#print axioms UnitDistance.Model.Labels.binary

-- A triple of binary words and its three differences
#print UnitDistance.Model.Scheme
#print UnitDistance.Model.Scheme.delta
#print UnitDistance.Model.Scheme.Flat
#check UnitDistance.Model.Scheme.edge_separates
#check UnitDistance.Model.Scheme.missing_pair
#check UnitDistance.Model.Scheme.absent_bound
#print axioms UnitDistance.Model.Scheme.X_zero
#print axioms UnitDistance.Model.Scheme.moves_iff
#print axioms UnitDistance.Model.Scheme.edge_sub
#print axioms UnitDistance.Model.Scheme.flat_swap
#print axioms UnitDistance.Model.Scheme.flat_turn
#print axioms UnitDistance.Model.Scheme.edge_separates
#print axioms UnitDistance.Model.Scheme.missing_pair
#print axioms UnitDistance.Model.Scheme.absent_bound

-- General exclusion for all triples with the combinatorial constraints
#print UnitDistance.Model.Balanced
#print UnitDistance.Model.Tags
#print UnitDistance.Model.ThreeIn
#check UnitDistance.Model.Balanced.spread
#check UnitDistance.Model.exclude
#print axioms UnitDistance.Model.bit_inj
#print axioms UnitDistance.Model.diff_zero
#print axioms UnitDistance.Model.changed
#print axioms UnitDistance.Model.Grid.far
#print axioms UnitDistance.Model.Balanced.total
#print axioms UnitDistance.Model.Balanced.exact_support
#print axioms UnitDistance.Model.Balanced.group_zero
#print axioms UnitDistance.Model.Balanced.group_mate
#print axioms UnitDistance.Model.Balanced.spread
#print axioms UnitDistance.Model.ThreeIn.mono
#print axioms UnitDistance.Model.Moves.turn
#print axioms UnitDistance.Model.Balanced.singleton
#print axioms UnitDistance.Model.bit_unique
#print axioms UnitDistance.Model.no_heavy
#print axioms UnitDistance.Model.exclude

-- Equivalence classes of the cube and actual line edges
#print UnitDistance.Model.design
#print UnitDistance.Model.Line
#print UnitDistance.Model.Line.Mask
#check UnitDistance.Model.Line.Mask.balanced
#check UnitDistance.Model.mask_class_exclusion
#print axioms UnitDistance.Model.Line.Mask.mass_diff
#print axioms UnitDistance.Model.Line.Mask.layer_diff
#print axioms UnitDistance.Model.Line.Mask.group
#print axioms UnitDistance.Model.Line.Mask.balanced
#print axioms UnitDistance.Model.Balanced.refl
#print axioms UnitDistance.Model.Balanced.sub
#print axioms UnitDistance.Model.Balanced.symm
#print axioms UnitDistance.Model.Balanced.trans
#print axioms UnitDistance.Model.partition
#print axioms UnitDistance.Model.mask_class_exclusion

-- The concrete rectangular label classes
#print UnitDistance.Model.Label
#print UnitDistance.Model.tags
#print UnitDistance.Model.lab
#check UnitDistance.Model.Line.Mask.data
#check UnitDistance.Model.Line.spacings
#print axioms UnitDistance.Model.lab
#print axioms UnitDistance.Model.tags
#print axioms UnitDistance.Model.tag_exponents
#print axioms UnitDistance.Model.Labels.u_ne
#print axioms UnitDistance.Model.Labels.w_eq
#print axioms UnitDistance.Model.Labels.sx_sum
#print axioms UnitDistance.Model.Labels.sy_sum
#print axioms UnitDistance.Model.sum_u
#print axioms UnitDistance.Model.prod_u
#print axioms UnitDistance.Model.three_square
#print axioms UnitDistance.Model.sum_w
#print axioms UnitDistance.Model.split3
#print axioms UnitDistance.Model.Line.spacing_eq
#print axioms UnitDistance.Model.Line.spacing_ne
#print axioms UnitDistance.Model.Line.pos_split
#print axioms UnitDistance.Model.Line.spacings
#print axioms UnitDistance.Model.Line.Mask.weighted
#print axioms UnitDistance.Model.Line.Mask.data
#print axioms UnitDistance.Model.Line.Mask.total_one

-- Product formula in denominator-cleared form
#print UnitDistance.Model.Line.threeDen
#check UnitDistance.Model.Line.Mask.product
#print axioms UnitDistance.Model.Line.jet_spacing
#print axioms UnitDistance.Model.Line.product_ring
#print axioms UnitDistance.Model.Line.Mask.expand_edge
#print axioms UnitDistance.Model.Line.Mask.product

-- Integer specializations and the formal evaluation family
#print UnitDistance.Model.Spec.form
#print UnitDistance.Model.Spec.test
#print UnitDistance.Model.Spec.generic
#check UnitDistance.Model.Spec.form_sep
#check UnitDistance.Model.Spec.test_sep
#print axioms UnitDistance.Model.Spec.base_inj
#print axioms UnitDistance.Model.Spec.ev_apply
#print axioms UnitDistance.Model.Spec.split_coeff
#print axioms UnitDistance.Model.Spec.form_sep
#print axioms UnitDistance.Model.Spec.ev_hom
#print axioms UnitDistance.Model.Spec.four_map
#print axioms UnitDistance.Model.Spec.extend
#print axioms UnitDistance.Model.Spec.test_sep
#print axioms UnitDistance.Model.Spec.generic_nonempty
#print axioms UnitDistance.Model.Spec.avoid

#print UnitDistance.Model.Spec.Link
#print UnitDistance.Model.Spec.Models
#check UnitDistance.Model.Spec.Link.zero_iff

-- Transfer
#print axioms UnitDistance.Model.Spec.Link.poly
#print axioms UnitDistance.Model.Spec.Link.add
#print axioms UnitDistance.Model.Spec.Link.mul
#print axioms UnitDistance.Model.Spec.Link.neg
#print axioms UnitDistance.Model.Spec.Link.sub
#print axioms UnitDistance.Model.Spec.Link.unit
#print axioms UnitDistance.Model.Spec.Link.zero_iff

-- Rational
#print axioms UnitDistance.Model.Spec.Gaussian.rat
#print axioms UnitDistance.Model.Spec.Gaussian.nat
#print axioms UnitDistance.Model.Spec.Gaussian.zero
#print axioms UnitDistance.Model.Spec.Gaussian.one
#print axioms UnitDistance.Model.Spec.Gaussian.add
#print axioms UnitDistance.Model.Spec.Gaussian.sub
#print axioms UnitDistance.Model.Spec.Gaussian.mul
#print axioms UnitDistance.Model.Spec.Gaussian.conjugate
#print axioms UnitDistance.Model.Spec.Gaussian.inv
#print axioms UnitDistance.Model.Spec.Gaussian.div
#print axioms UnitDistance.Model.Spec.Models.add
#print axioms UnitDistance.Model.Spec.Models.sub
#print axioms UnitDistance.Model.Spec.Models.mul
#print axioms UnitDistance.Model.Spec.Models.unit
#print axioms UnitDistance.Model.Spec.Ready.zero
#print axioms UnitDistance.Model.Spec.Ready.one
#print axioms UnitDistance.Model.Spec.Ready.add
#print axioms UnitDistance.Model.Spec.Ready.sub
#print axioms UnitDistance.Model.Spec.Ready.mul
#print axioms UnitDistance.Model.Spec.Ready.unit
#print axioms UnitDistance.Model.Spec.Ready.pow
#print axioms UnitDistance.Model.Spec.Ready.nat
#print axioms UnitDistance.Model.Spec.Ready.sum
#print axioms UnitDistance.Model.Spec.Ready.prod

#print UnitDistance.Model.Spec.Ready
#check UnitDistance.Model.Spec.edge_ready
#check UnitDistance.Model.Spec.normal_ne

-- Generators
#print axioms UnitDistance.Model.Spec.Ready.left
#print axioms UnitDistance.Model.Spec.Ready.rev
#print axioms UnitDistance.Model.Spec.Ready.right
#print axioms UnitDistance.Model.Spec.reg_test
#print axioms UnitDistance.Model.Spec.reg_z
#print axioms UnitDistance.Model.Spec.const_Z
#print axioms UnitDistance.Model.Spec.Reg.zero
#print axioms UnitDistance.Model.Spec.Reg.one
#print axioms UnitDistance.Model.Spec.Reg.add
#print axioms UnitDistance.Model.Spec.Reg.sub
#print axioms UnitDistance.Model.Spec.Reg.mul
#print axioms UnitDistance.Model.Spec.Reg.unit
#print axioms UnitDistance.Model.Spec.Reg.neg
#print axioms UnitDistance.Model.Spec.Reg.pow
#print axioms UnitDistance.Model.Spec.Reg.nat
#print axioms UnitDistance.Model.Spec.Reg.sum
#print axioms UnitDistance.Model.Spec.Const.zero
#print axioms UnitDistance.Model.Spec.Const.one
#print axioms UnitDistance.Model.Spec.Const.add
#print axioms UnitDistance.Model.Spec.Const.sub
#print axioms UnitDistance.Model.Spec.Const.mul
#print axioms UnitDistance.Model.Spec.Const.pow
#print axioms UnitDistance.Model.Spec.Const.nat
#print axioms UnitDistance.Model.Spec.Const.inv
#print axioms UnitDistance.Model.Spec.Const.div
#print axioms UnitDistance.Model.Spec.Const.sum
#print axioms UnitDistance.Model.Spec.Const.bit_val
#print axioms UnitDistance.Model.Spec.Const.two
#print axioms UnitDistance.Model.Spec.Const.u
#print axioms UnitDistance.Model.Spec.Const.w
#print axioms UnitDistance.Model.Spec.Const.sx
#print axioms UnitDistance.Model.Spec.Const.sy
#print axioms UnitDistance.Model.Spec.Const.mass_val
#print axioms UnitDistance.Model.Spec.const_v
#print axioms UnitDistance.Model.Spec.reg_recip
#print axioms UnitDistance.Model.Spec.reg_pos

-- Admissible
#print axioms UnitDistance.Model.Spec.regA
#print axioms UnitDistance.Model.Spec.regB
#print axioms UnitDistance.Model.Spec.regG
#print axioms UnitDistance.Model.Spec.reg_six
#print axioms UnitDistance.Model.Spec.jet_ready
#print axioms UnitDistance.Model.Spec.prod_ready
#print axioms UnitDistance.Model.Spec.normal_ready
#print axioms UnitDistance.Model.Spec.triple_ready
#print axioms UnitDistance.Model.Spec.normal_ne
#print axioms UnitDistance.Model.Spec.triple_ne
#print axioms UnitDistance.Model.Spec.total_const
#print axioms UnitDistance.Model.Spec.edge_ready

-- One common parameter tuple for all classes
#print UnitDistance.Model.Spec.LocalRealization
#check UnitDistance.Model.Spec.local_realization

-- SpecializedCube
#print axioms UnitDistance.Model.Spec.det_div
#print axioms UnitDistance.Model.Spec.length_transfer
#print axioms UnitDistance.Model.Spec.Adj.same
#print axioms UnitDistance.Model.Spec.Draw.diff
#print axioms UnitDistance.Model.Spec.Draw.denom
#print axioms UnitDistance.Model.Spec.Draw.separates
#print axioms UnitDistance.Model.Spec.Draw.avoids
#print axioms UnitDistance.Model.Spec.Draw.length
#print axioms UnitDistance.Model.Spec.local_realization
#check UnitDistance.Model.Spec.global_realization

-- Translate
#print axioms UnitDistance.Model.Spec.poly_avoid
#print axioms UnitDistance.Model.Spec.shift_rat
#print axioms UnitDistance.Model.Spec.shift_miss
#print axioms UnitDistance.Model.Spec.shift_line
#print axioms UnitDistance.Model.Spec.cycle
#print axioms UnitDistance.Model.Spec.move_once
#print axioms UnitDistance.Model.Spec.move_all
#print axioms UnitDistance.Model.Spec.translate
#print axioms UnitDistance.Model.Spec.global_realization
#print UnitDistance.Plane.General
#print UnitDistance.Plane.edges
#check UnitDistance.Plane.rational_cube
#check UnitDistance.Plane.count_image

-- Plane
#print axioms UnitDistance.Plane.embed_unit
#print axioms UnitDistance.Plane.embed_area
#print axioms UnitDistance.Plane.as_pairs
#print axioms UnitDistance.Plane.rational_cube
#print axioms UnitDistance.Plane.count_image
#print UnitDistance.Enumeration.M
#print UnitDistance.Plane.Ordered
#check UnitDistance.Enumeration.cube_bound

-- Count
#print axioms UnitDistance.layer_card
#print axioms UnitDistance.Enumeration.in_slot
#print axioms UnitDistance.Enumeration.endpoint_mask
#print axioms UnitDistance.Enumeration.changes
#print axioms UnitDistance.Enumeration.line_eq
#print axioms UnitDistance.Enumeration.pair_inj
#print axioms UnitDistance.Enumeration.sample_count
#print axioms UnitDistance.Enumeration.vertex_count
#print axioms UnitDistance.Enumeration.cube_bound
#print UnitDistance.Construction.Valid
#print UnitDistance.Construction.Site
#check UnitDistance.Construction.composition_bound

-- Compositions
#print axioms UnitDistance.letter_card
#print axioms UnitDistance.Construction.letter_inj
#print axioms UnitDistance.Construction.index_inj
#print axioms UnitDistance.Construction.occ_count
#print axioms UnitDistance.Construction.inc_count
#print axioms UnitDistance.Construction.choice_mem
#print axioms UnitDistance.Construction.recover
#print axioms UnitDistance.Construction.incidence
#print axioms UnitDistance.Construction.composition_bound
#check UnitDistance.Construction.family_bound

-- Sizes
#print axioms UnitDistance.Construction.rectangle_card
#print axioms UnitDistance.Construction.assign
#print axioms UnitDistance.Construction.site_pos
#print axioms UnitDistance.Construction.site_upper
#print axioms UnitDistance.Construction.family_bound

-- WordCount
#print axioms UnitDistance.Construction.cnt_sum
#print axioms UnitDistance.Construction.card_places
#print axioms UnitDistance.Construction.encode_inj
#print axioms UnitDistance.Construction.encode_surj
#print axioms UnitDistance.Construction.choice_card
#print axioms UnitDistance.Construction.choose_three
#print axioms UnitDistance.Construction.denom_pos
#print axioms UnitDistance.Construction.ways_fact
#print axioms UnitDistance.Construction.ways_pos
#print axioms UnitDistance.Construction.choice_eq
#print axioms UnitDistance.Construction.site_card
#print axioms UnitDistance.Construction.ways_step
#print axioms UnitDistance.Construction.ways_upper_step
#check UnitDistance.Construction.site_card
#check UnitDistance.Construction.ways_upper_step

-- Dimension
#print axioms UnitDistance.Construction.radius_two
#print axioms UnitDistance.Construction.room
#print axioms UnitDistance.Construction.square_bound
#print axioms UnitDistance.Construction.next_radius
#print axioms UnitDistance.Construction.sites_lower
#print axioms UnitDistance.Construction.dim_ge
#print axioms UnitDistance.Construction.next_dim
#print axioms UnitDistance.Construction.pick_coords
#print axioms UnitDistance.Construction.sites_upper
#print axioms UnitDistance.Construction.block_bound
#print axioms UnitDistance.Construction.locate
#check UnitDistance.Construction.next_dim
#check UnitDistance.Construction.block_bound
#check UnitDistance.Construction.locate

-- Copies
#print axioms UnitDistance.Plane.embed_inj
#print axioms UnitDistance.Plane.unit_embed
#print axioms UnitDistance.Plane.area_embed
#print axioms UnitDistance.Plane.disjoint_copies
#print axioms UnitDistance.Plane.assemble
#print axioms UnitDistance.Plane.source_inj
#print axioms UnitDistance.Plane.source_good
#print axioms UnitDistance.Plane.copies
#check UnitDistance.Plane.assemble
#check UnitDistance.Plane.copies

-- AllSizes
#print axioms UnitDistance.Construction.cover
#print axioms UnitDistance.Construction.all_sizes
#check UnitDistance.Construction.all_sizes

-- LogBounds
#print axioms UnitDistance.Construction.block_gt_one
#print axioms UnitDistance.Construction.log_upper
#print axioms UnitDistance.Construction.dim_sites
#print axioms UnitDistance.Construction.dim_upper
#print axioms UnitDistance.Construction.loglog_upper
#print axioms UnitDistance.Construction.dim_times_radius
#print axioms UnitDistance.Construction.log_factor
#check UnitDistance.Construction.log_upper
#check UnitDistance.Construction.loglog_upper
#check UnitDistance.Construction.log_factor

-- Main
#print axioms UnitDistance.Plane.dist_flip
#print axioms UnitDistance.Plane.flip_iff
#print axioms UnitDistance.Plane.edges_eq_once
#print axioms UnitDistance.Plane.bounded
#print axioms UnitDistance.maximum_attained
#print axioms UnitDistance.threshold
#print axioms UnitDistance.finite_lower_bound
#print axioms UnitDistance.explicit_lower_bound
#print axioms UnitDistance.unitDistanceLowerBound
#check UnitDistance.Plane.edges_eq_once
#check UnitDistance.maximum_attained
#check UnitDistance.finite_lower_bound
#check UnitDistance.explicit_lower_bound
#check UnitDistance.unitDistanceLowerBound

-- UnitRoots
#print axioms UnitDistance.Cleared.four
#print axioms UnitDistance.Cleared.no_four_roots
#print axioms UnitDistance.Cleared.unit_root
#print axioms UnitDistance.Model.Spec.UnitIdentity.sign
#print axioms UnitDistance.Model.Spec.UnitIdentity.total_ne
#print axioms UnitDistance.Model.Spec.UnitIdentity.root
#print axioms UnitDistance.Model.Spec.UnitIdentity.one_per_layer
#check UnitDistance.Cleared.no_four_roots
#check UnitDistance.Model.Spec.UnitIdentity.one_per_layer

-- RecoverLine
#print axioms UnitDistance.Model.Spec.other_layer
#print axioms UnitDistance.Model.Spec.Profile.fill
#print axioms UnitDistance.Model.Spec.recover_line
#print axioms UnitDistance.Model.Spec.recovered_value
#print axioms UnitDistance.Model.Spec.UnitIdentity.adj
#check UnitDistance.Model.Spec.UnitIdentity.adj

-- ExactMotion
#print axioms UnitDistance.Model.Spec.keep_nonzero
#print axioms UnitDistance.Model.Spec.keep_area
#print axioms UnitDistance.Model.Spec.lose_unit
#print axioms UnitDistance.Model.Spec.clear_cross
#check UnitDistance.Model.Spec.clear_cross

-- ExactCube
#print axioms UnitDistance.Model.Spec.Draw.recognizes
#print axioms UnitDistance.Model.Spec.local_exact
#print axioms UnitDistance.Model.Spec.global_exact
#print axioms UnitDistance.Plane.exact_cube
#check UnitDistance.Plane.exact_cube

-- ExactCount
#print axioms UnitDistance.Enumeration.endpoints
#print axioms UnitDistance.Enumeration.all_pairs
#print axioms UnitDistance.Enumeration.line_fintype
#print axioms UnitDistance.Enumeration.count_exact_image
#print axioms UnitDistance.Enumeration.exact_realization
#check UnitDistance.Enumeration.exact_realization

-- FullWords
#print axioms UnitDistance.Full.total_extra
#print axioms UnitDistance.Full.fact_extra
#print axioms UnitDistance.Full.fact_pos
#print axioms UnitDistance.Full.encode_inj
#print axioms UnitDistance.Full.encode_surj
#print axioms UnitDistance.Full.word_count
#print axioms UnitDistance.Full.site_ext
#print axioms UnitDistance.Full.complete_profile
#check UnitDistance.Full.word_count
#check UnitDistance.Full.complete_profile

-- FullLines
#print axioms UnitDistance.Full.mark_mem
#print axioms UnitDistance.Full.mark_inj
#print axioms UnitDistance.Full.mark_surj
#print axioms UnitDistance.Full.marked_count
#print axioms UnitDistance.Full.layer_count
#print axioms UnitDistance.Full.line_count
#print axioms UnitDistance.Full.dimension_formula
#print axioms UnitDistance.Full.exact_unit_graph
#check UnitDistance.Full.exact_unit_graph

-- Ratio
#print axioms UnitDistance.Full.layer_fact
#print axioms UnitDistance.Full.line_fact
#print axioms UnitDistance.Full.layer_line
#print axioms UnitDistance.Full.line_pos
#print axioms UnitDistance.Full.P_pos
#print axioms UnitDistance.Full.window
#print axioms UnitDistance.Full.ratio_window
#print axioms UnitDistance.Full.root_room
#print axioms UnitDistance.Full.labels_window
#print axioms UnitDistance.Full.ratio_error
#print axioms UnitDistance.Full.ratio_asymptotic
#check UnitDistance.Full.ratio_window
#check UnitDistance.Full.ratio_asymptotic

-- Successive
#print axioms UnitDistance.Full.has_layer
#print axioms UnitDistance.Full.has_least
#print axioms UnitDistance.Full.extra_balanced
#print axioms UnitDistance.Full.balanced_exists
#print axioms UnitDistance.Full.predecessor
#print axioms UnitDistance.Full.least_value
#print axioms UnitDistance.Full.lineNumber_step
#print axioms UnitDistance.Full.growth
#print axioms UnitDistance.Full.line_bounds
#print axioms UnitDistance.Full.label_step
#print axioms UnitDistance.Full.dimension_step
#check UnitDistance.Full.line_bounds
#check UnitDistance.Full.dimension_step

-- OriginalSizes
#print axioms UnitDistance.Full.sq_pow
#print axioms UnitDistance.Full.dimension_bounds
#print axioms UnitDistance.Full.dimension_log
#print axioms UnitDistance.Full.full_sizes
#check UnitDistance.Full.dimension_log
#check UnitDistance.Full.full_sizes

-- MaskSpan
#print axioms UnitDistance.SpanModel.class_eval
#print axioms UnitDistance.SpanModel.collect_eval
#print axioms UnitDistance.SpanModel.mask_mem
#print axioms UnitDistance.SpanModel.mask_class
#print axioms UnitDistance.SpanModel.mask_letters
#print axioms UnitDistance.SpanModel.mask_labels
#print axioms UnitDistance.SpanModel.class_sums
#print axioms UnitDistance.SpanModel.layer_sums
#print axioms UnitDistance.SpanModel.letter_sums
#print axioms UnitDistance.SpanModel.label_sums
#check UnitDistance.SpanModel.letter_sums
#check UnitDistance.SpanModel.label_sums

-- LinearModel
#print axioms UnitDistance.SpanModel.read_coeff
#print axioms UnitDistance.SpanModel.moment_x
#print axioms UnitDistance.SpanModel.moment_injective
#print axioms UnitDistance.SpanModel.smul_R
#print axioms UnitDistance.SpanModel.raw_add
#print axioms UnitDistance.SpanModel.raw_smul
#print axioms UnitDistance.SpanModel.rep_injective
#print axioms UnitDistance.SpanModel.bit_cast
#print axioms UnitDistance.SpanModel.diff_cast
#print axioms UnitDistance.SpanModel.class_cast
#print axioms UnitDistance.SpanModel.total_cast
#print axioms UnitDistance.SpanModel.raw_delta
#print axioms UnitDistance.SpanModel.bit_difference
#check UnitDistance.SpanModel.rep_injective
#check UnitDistance.SpanModel.bit_difference

-- Cosets
#print axioms UnitDistance.SpanModel.cross_zero
#print axioms UnitDistance.SpanModel.recenter
#print axioms UnitDistance.SpanModel.self_line
#print axioms UnitDistance.SpanModel.no_common_direction
#print axioms UnitDistance.SpanModel.mask_difference
#print axioms UnitDistance.SpanModel.Adj_coset
#print axioms UnitDistance.SpanModel.mask_product
#print axioms UnitDistance.SpanModel.group_cast
#print axioms UnitDistance.SpanModel.layer_cast
#print axioms UnitDistance.SpanModel.same_of_coset
#print axioms UnitDistance.SpanModel.coset_exclusion
#check UnitDistance.SpanModel.no_common_direction
#check UnitDistance.SpanModel.coset_exclusion

-- Multiplicity
#print axioms UnitDistance.Cleared.sum_linear
#print axioms UnitDistance.Cleared.residual_factor
#print axioms UnitDistance.Cleared.residual_at
#print axioms UnitDistance.Cleared.diagonal_counts
#print axioms UnitDistance.Cleared.two_roots_double
#print axioms UnitDistance.Cleared.root_counts
#check UnitDistance.Cleared.diagonal_counts
#check UnitDistance.Cleared.root_counts

-- Projection
#print axioms UnitDistance.Cases.projected_row
#print axioms UnitDistance.Cases.wedge_zero
#print axioms UnitDistance.Cases.projected_num
#print axioms UnitDistance.Cases.aligned_root
#print axioms UnitDistance.Cases.aligned_counts
#print axioms UnitDistance.Cases.total_direction
#check UnitDistance.Cases.aligned_counts
#check UnitDistance.Cases.total_direction

-- WeightedLayers
#print axioms UnitDistance.Cases.inactive_line
#print axioms UnitDistance.Cases.inactive_zero
#print axioms UnitDistance.Cases.part_cast
#print axioms UnitDistance.Cases.group_line
#print axioms UnitDistance.Cases.live_in_group
#print axioms UnitDistance.Cases.group_single
#print axioms UnitDistance.Cases.Hyp.layer_line
#print axioms UnitDistance.Cases.of_coset
#check UnitDistance.Cases.of_coset
#check UnitDistance.Cases.Hyp.layer_line

-- ThreeCases
#print axioms UnitDistance.Cases.rebase
#print axioms UnitDistance.Cases.distinguish
#print axioms UnitDistance.Cases.next_layer
#print axioms UnitDistance.Cases.Hyp.one_bound
#print axioms UnitDistance.Cases.Hyp.two_bound
#print axioms UnitDistance.Cases.Hyp.case_one
#print axioms UnitDistance.Cases.Hyp.case_three
#print axioms UnitDistance.Cases.Hyp.mate
#print axioms UnitDistance.Cases.Hyp.case_two
#print axioms UnitDistance.Cases.Hyp.single
#check UnitDistance.Cases.Hyp.case_two
#check UnitDistance.Cases.Hyp.single

-- PaperExclusion
#print axioms UnitDistance.Cases.every_layer
#print axioms UnitDistance.Cases.one_site_impossible
#print axioms UnitDistance.Cases.paper_not_flat
#print axioms UnitDistance.Cases.paper_exclusion
#check UnitDistance.Cases.paper_exclusion

-- Statement
#print axioms UnitDistance.numbered_edges
#print axioms UnitDistance.unitDistanceLowerBound_unfolded
#check UnitDistance.unitDistanceLowerBound_unfolded

-- Remaining named theorems inherited from the initial project
#print axioms UnitDistance.Constants.isFixed
#print axioms UnitDistance.Constants.preserve
#print axioms UnitDistance.Constants.reflect
#print axioms UnitDistance.IsIndeterminate.powerNe
#print axioms UnitDistance.LocalData.head
#print axioms UnitDistance.LocalData.nd
#print axioms UnitDistance.LocalData.next
#print axioms UnitDistance.balanceSum
#print axioms UnitDistance.cancel
#print axioms UnitDistance.clearedCoeff
#print axioms UnitDistance.diagonal0
#print axioms UnitDistance.diagonal1
#print axioms UnitDistance.diagonal3
#print axioms UnitDistance.direction
#print axioms UnitDistance.evalMinus
#print axioms UnitDistance.evalOne
#print axioms UnitDistance.evalPlus
#print axioms UnitDistance.evalSpike
#print axioms UnitDistance.gridData
#print axioms UnitDistance.kill
#print axioms UnitDistance.liftedShifts
#print axioms UnitDistance.mulNe
#print axioms UnitDistance.onLineOfWedge
#print axioms UnitDistance.poleSub
#print axioms UnitDistance.rankStep
#print axioms UnitDistance.readI
#print axioms UnitDistance.readJ
#print axioms UnitDistance.recoverCoord
#print axioms UnitDistance.tailZero
#print axioms UnitDistance.totalCons
#print axioms UnitDistance.trans
#print axioms UnitDistance.wedgeFixed
#print axioms UnitDistance.Paper.cosets
#print axioms UnitDistance.Paper.avoids_coset
#print axioms UnitDistance.Paper.realize
#print axioms UnitDistance.Paper.prescribed
#print axioms UnitDistance.Paper.precise
#print axioms UnitDistance.Paper.count_precise
#print axioms UnitDistance.Paper.count_prescribed
#print axioms UnitDistance.Paper.exact_graph
#print axioms UnitDistance.Paper.complete_blocks
#print axioms UnitDistance.Paper.composition
#print axioms UnitDistance.Paper.sized_block
#print axioms UnitDistance.Paper.interpolate
#print axioms UnitDistance.Paper.finite
#print axioms UnitDistance.Paper.unfolded
#print axioms UnitDistance.Paper.ratio_diverges
