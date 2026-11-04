// Entry point of dialysis-paper3.jar. Settings are environment variables, exactly as in the test harness
// (see scripts/xeon/README.md).
//   java -jar dialysis-paper3.jar series              algebraic solver on one family   (FAMILY, DIR, OUT, ...)
//   java -jar dialysis-paper3.jar chain               stabiliser chain on instances    (SC_FILES, OUT, ...)
//   java -jar dialysis-paper3.jar oracle              Traces on one instance (TR_FILE, TR_COLOUR=none|pi, OUT)
//   java -jar dialysis-paper3.jar traces --family=<f> --out=<csv> --timeoutMs=<ms>
//                                                    uncoloured Traces baseline / oracle, one process per instance
//   java -jar dialysis-paper3.jar run <Class> <method> any no-argument experiment method (Class: e.g. SeriesCampaign,
//                                                    ChainCampaign, or a full name; old dialysis.experimental names work too)
public class Paper3Main {
    // Class names before the 2026-11 restructuring (src/test/.../experimental), as used in the papers and older scripts.
    private static final java.util.Map<String, String> ALIASES = java.util.Map.of(
        "dialysis.experimental.DecompositionCanonicalFormsTest", "dialysis.campaign.SeriesCampaign",
        "dialysis.experimental.PieceProfileTest", "dialysis.campaign.ChainCampaign",
        "dialysis.experimental.TracesOracle", "dialysis.campaign.TracesOracle",
        "dialysis.experimental.MuzychukRouteTest", "dialysis.campaign.MuzychukCampaign",
        "dialysis.experimental.PartitionStrengthTest", "dialysis.campaign.PartitionStrength",
        "dialysis.experimental.SliceGroupTest", "dialysis.campaign.GroupConjectureSearch",
        "dialysis.experimental.PairInvariantDiag", "dialysis.campaign.PairInvariantDiag");
    public static void main(String[] a) throws Exception {
        String cls, method;
        String cmd = a.length == 0 ? "" : a[0];
        if (cmd.equals("traces")) {   // separate oracle job (dialysis.groupdiscovery.TracesBaselineRunner, main code)
            Class.forName("dialysis.groupdiscovery.TracesBaselineRunnerKt").getMethod("main", String[].class)
                .invoke(null, (Object) java.util.Arrays.copyOfRange(a, 1, a.length));
            return;
        }
        switch (cmd) {
            case "series": cls = "dialysis.campaign.SeriesCampaign"; method = "parityCampaign"; break;
            case "chain":  cls = "dialysis.campaign.ChainCampaign"; method = "stabiliserChain"; break;
            case "oracle": cls = "dialysis.campaign.TracesOracle"; method = "tracesOne"; break;
            case "run":
                if (a.length < 3) { usage(); return; }
                cls = resolve(a[1]); method = a[2]; break;
            default: usage(); return;
        }
        Class<?> c = Class.forName(cls);
        Object o = c.getDeclaredConstructor().newInstance();
        try { c.getMethod(method).invoke(o); }
        catch (java.lang.reflect.InvocationTargetException e) { e.getCause().printStackTrace(); System.exit(1); }
        System.exit(0);
    }
    /** A class that exists is used as named; otherwise an old name is mapped by ALIASES, and a short name is looked
     *  up in dialysis.campaign. */
    private static String resolve(String name) {
        try { Class.forName(name); return name; } catch (ClassNotFoundException e) { /* fall through */ }
        if (ALIASES.containsKey(name)) return ALIASES.get(name);
        return name.contains(".") ? name : "dialysis.campaign." + name;
    }
    private static void usage() {
        System.err.println("usage: java -jar dialysis-paper3.jar series | chain | oracle | traces ... | run <Class> <method>   (settings: environment, see README)");
        System.exit(2);
    }
}
