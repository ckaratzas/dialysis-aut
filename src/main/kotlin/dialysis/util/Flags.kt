package dialysis.util

/**
 * Defaults of the solver steps added after the paper-3 / paper-4 releases (November 2026: block-system rule, full-wreath
 * and abelian kernels, GF(2) and function batches, symbolic giants, column split, star-ambient reductions; see the
 * G2* technical note section of README.md).
 *
 * Without `DIALYSIS_PROFILE=playbook` every one of these steps is OFF unless its own variable is set to a value other
 * than "0", so runs of the earlier releases behave exactly as before. With `DIALYSIS_PROFILE=playbook` they are ON
 * unless their variable is "0" (the configuration of the G2* attack runs and of the per-giant census). An explicit
 * per-step variable always wins.
 */
object Flags {
    val playbook: Boolean = System.getenv("DIALYSIS_PROFILE") == "playbook"

    /** A step added after the releases: on iff set (to anything but "0"), or unset under the playbook profile. */
    fun on(name: String): Boolean = when (val v = System.getenv(name)) {
        null -> playbook
        else -> v != "0"
    }

    /** A valued option added after the releases: its own value if set, else [playbookDefault] under the playbook
     *  profile, else [releaseDefault] (the behaviour of the releases). */
    fun value(name: String, releaseDefault: String, playbookDefault: String): String =
        System.getenv(name) ?: if (playbook) playbookDefault else releaseDefault
}
