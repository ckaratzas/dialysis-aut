package dialysis.solver

import dialysis.cl.TracesJni
import dialysis.content.Content
import dialysis.content.serialize
import dialysis.decomposition.dialysisPerSpec
import dialysis.graph.Graph
import dialysis.group.PermGroup
import dialysis.group.Perms
import dialysis.refinement.colorRefine1WL
import dialysis.refinement.dispatchColouring
import dialysis.util.GraphIO
import java.io.File

/**
 * EXACT parity-equation solver for Aut(G) (Christos, 2026-09-26). Steps:
 * 1. PI classes; per class C (base b = min), individualise each member v and hash-refine for a
 *    common number of rounds T; candidate restriction tau_s (the only way an automorphism sending
 *    b -> s can act on C) maps v to the unique w in C with colour_s(w) == colour_b(v). FAITHFUL iff
 *    always unique.
 * 2. T_C = {tau_s}: checked to be an elementary abelian 2-group; coordinates over GF(2)^k.
 * 3. per pair of classes joined by edges (and per class with internal edges): allowed (s,t) keep
 *    all those edges; checked to be a SUBGROUP -> its dual gives linear equations.
 * Every automorphism solves the system and every solution is an automorphism (it preserves all
 * edges), so the solution space IS Aut(G): |Aut| = 2^(nVars - rank). The orbit query "a -> b"
 * adds the equations fixing class(a)'s coordinates to tau with tau(a) = b.
 */
/** Outcome of one [parityEquations] run (status = EXACT, or which check stopped it). */
class ParityResult {
    var status = "RUNNING"; var n = 0; var m = 0; var piClasses = 0; var nonSingleton = 0; var classSizes = ""
    var tRounds = 0; var unfaithful = 0; var excluded = 0; var notGroup = 0; var nonSubgroup = 0
    var autStr = ""; var autOrder: Double? = null
    var nVars = 0; var nEqs = 0; var autLog2: Int? = null; var query = ""; var queryVerdict = ""; var explicitAutOk: Boolean? = null
    var seconds = 0.0
    /** Number of orbits of Aut(G) on vertices, from explicit enumeration of every automorphism (null if not computed). */
    var orbits: Int? = null; var enumeratedAuts = 0; var enumeratedAllVerified: Boolean? = null
    /** Orbits restricted to the ORIGINAL vertices 0..n0-1 (differs from [orbits] only on sd(G)). */
    var orbitsOriginal: Int? = null
    /** Orbit representative per vertex (union-find root), when orbits were computed. */
    var orbitOf: IntArray? = null
    /** Which structural assumption / budget stopped the solver, with specifics (empty if EXACT). */
    var stopDetail = ""
    /** Complexity quantities (2026-09-28): longest base sequence, largest candidate set |T_C|, largest pair table
     *  |T1| x |T2| considered, and DFS nodes over the series levels. */
    var maxBaseLen = 0; var maxT = 0; var maxPairTable = 0L; var dfsNodes = 0L
    /** Two-sided mode: an explicit, edge-verified isomorphism H -> H' (as a permutation of V), when one exists. */
    var witnessMap: IntArray? = null
    /** Coset path: the verified generators of the group it computed (each preserves the base colouring). */
    var generators: List<IntArray>? = null
}

/** A budget or structural stop raised deep inside the series solver, with a precise reason. */
internal class StopReason(val status: String, val detail: String) : RuntimeException(detail)
