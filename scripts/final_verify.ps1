$ErrorActionPreference = 'Stop'

$code = @'
using System;
using System.Collections.Generic;

public class FinalVerify
{
    public static double[] Eigenvalues(double[,] A)
    {
        int n = A.GetLength(0);
        double[,] M = (double[,])A.Clone();
        for (int iter = 0; iter < 200 * n * n; iter++)
        {
            int p = 0, q = 1;
            double maxOff = 0.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                {
                    double v = Math.Abs(M[i, j]);
                    if (v > maxOff) { maxOff = v; p = i; q = j; }
                }
            if (maxOff < 1e-13) break;
            double app = M[p, p], aqq = M[q, q], apq = M[p, q];
            double tau = (aqq - app) / (2.0 * apq);
            double t = (tau >= 0 ? 1.0 : -1.0) / (Math.Abs(tau) + Math.Sqrt(1.0 + tau * tau));
            double c = 1.0 / Math.Sqrt(1.0 + t * t);
            double s = t * c;
            for (int i = 0; i < n; i++)
            {
                if (i == p || i == q) continue;
                double mip = M[i, p], miq = M[i, q];
                M[i, p] = M[p, i] = c * mip - s * miq;
                M[i, q] = M[q, i] = s * mip + c * miq;
            }
            M[p, p] = app - t * apq;
            M[q, q] = aqq + t * apq;
            M[p, q] = M[q, p] = 0.0;
        }
        double[] evals = new double[n];
        for (int i = 0; i < n; i++) evals[i] = M[i, i];
        Array.Sort(evals);
        Array.Reverse(evals);
        return evals;
    }

    public static void EvalGraph(int n, bool[,] adj, out double maxEx, out int bestR, out long W, out int diam, out double[] evals)
    {
        int[,] dist = new int[n, n];
        diam = 0;
        int[] q = new int[n];
        for (int s = 0; s < n; s++)
        {
            for (int i = 0; i < n; i++) dist[s, i] = -1;
            int head = 0, tail = 0;
            q[tail++] = s;
            dist[s, s] = 0;
            while (head < tail)
            {
                int u = q[head++];
                int du = dist[s, u];
                if (du > diam) diam = du;
                for (int v = 0; v < n; v++)
                    if (adj[u, v] && dist[s, v] == -1)
                    {
                        dist[s, v] = du + 1;
                        q[tail++] = v;
                    }
            }
            for (int i = 0; i < n; i++)
                if (dist[s, i] == -1) { maxEx = -1e9; bestR = 0; W = 0; diam = -1; evals = null; return; }
        }
        double[,] DL = new double[n, n];
        long W2 = 0;
        for (int i = 0; i < n; i++)
        {
            long tr = 0;
            for (int j = 0; j < n; j++)
            {
                tr += dist[i, j];
                if (i != j) DL[i, j] = -dist[i, j];
            }
            DL[i, i] = tr;
            W2 += tr;
        }
        W = W2 / 2;
        evals = Eigenvalues(DL);
        double psum = 0;
        maxEx = -1e18;
        bestR = 0;
        for (int r = 1; r <= n; r++)
        {
            psum += evals[r - 1];
            double binom = (double)(r + 2) * (r + 1) * r / 6.0;
            double ex = psum - (W + binom);
            if (ex > maxEx) { maxEx = ex; bestR = r; }
        }
    }

    public static void Run()
    {
        // 1. Verify Theorem 1: P_n for n=4..8 exact eigenvalues + P_n for n=9..1000 Schur-Horn with r=2*floor(n/3)
        Console.WriteLine("=== CHECK 1: Theorem 1 (Paths P_n) ===");
        for (int n = 4; n <= 8; n++)
        {
            double[,] DL = new double[n, n];
            long W = (long)n * (n - 1) * (n + 1) / 6;
            for (int i = 0; i < n; i++)
            {
                long tr = 0;
                for (int j = 0; j < n; j++) { int d = Math.Abs(i - j); tr += d; if (i != j) DL[i, j] = -d; }
                DL[i, i] = tr;
            }
            double[] ev = Eigenvalues(DL);
            double psum = 0, bestEx = -1e9; int bestR = 0;
            for (int r = 1; r <= n; r++)
            {
                psum += ev[r - 1];
                double ex = psum - W - (double)r * (r + 1) * (r + 2) / 6.0;
                if (ex > bestEx) { bestEx = ex; bestR = r; }
            }
            Console.WriteLine(string.Format("P_{0}: W={1}, best r={2}, U_r={3:F6}, W+binom={4}, excess=+{5:F6} | evals=[{6}]",
                n, W, bestR, bestEx + W + (double)bestR * (bestR + 1) * (bestR + 2) / 6.0,
                W + bestR * (bestR + 1) * (bestR + 2) / 6, bestEx,
                string.Join(", ", Array.ConvertAll(ev, x => x.ToString("F4")))));
        }
        bool allSHOk = true;
        for (int n = 9; n <= 1000; n++)
        {
            long t = n / 3;
            long delta6 = (long)(n + 1) * n * (n - 1) + 2 * (t + 1) * t * (t - 1)
                - 2 * (n - t + 1) * (n - t) * (n - t - 1) - (2 * t + 2) * (2 * t + 1) * (2 * t);
            if (delta6 <= 0) { allSHOk = false; Console.WriteLine("SH FAIL at n=" + n); }
        }
        Console.WriteLine("Schur-Horn r=2*floor(n/3) strictly positive for ALL n=9..1000: " + allSHOk);

        Console.WriteLine("\n=== Bounded-diameter polynomial (D = 2..2000) ===");
        for (int D = 2; D <= 2000; D++)
        {
            double A = D - 0.5;
            int order = (int)Math.Ceiling(2 * A + Math.Sqrt(4.0 / 3 * A * A * (A + 1) + 0.5));
            int exact = 2;
            int a = D - 1;
            // For r >= 3a + 1, P(n,r) is nonnegative whenever n >= r + 1.
            for (long r = 1; r <= 3 * a; r++)
            {
                long offset = 2 * order - 2 * r - 1;
                long fourP = 3 * offset * offset - 3 - 4 * r * (r + 1) * (3 * a + 1 - r);
                if (r < order && fourP < 0)
                    throw new InvalidOperationException($"P(n,r) failed at D={D}, n={order}, r={r}.");

                // Find the first order at which this rank ceases to violate P(n,r).
                long rankTerm = 4 * r * (r + 1) * (3 * a + 1 - r);
                int low = (int)r + 1;
                int high = Math.Max(low, order);
                while (low < high)
                {
                    int middle = low + (high - low) / 2;
                    long x = 2 * middle - 2 * r - 1;
                    if (3 * x * x - 3 < rankTerm) low = middle + 1;
                    else high = middle;
                }
                if (low > r + 1) exact = Math.Max(exact, low);
            }
            if (3L * D * (order - 1L) > (order + 1L) * (order + 2L))
                throw new InvalidOperationException($"The full-rank bound failed at D={D}.");

            if (D <= 5 || D == 10 || D == 20 || D == 50 || D == 100)
            {
                long x = D + 1L;
                Console.WriteLine($"D={D}: Huang={4 * x * x * x / 9}, sufficient={order}, polynomial={exact}");
            }
        }
        Console.WriteLine("Both diameter bounds hold for D=2..2000.");

        // 3. Verify Theorem 4: Exact closed-form spectra of EVEN and ODD cycles C_n!
        Console.WriteLine("\n=== CHECK 3: Theorem 4 (Exact Spectrum Formula for C_n, n=3..20) ===");
        double maxSpecErr = 0;
        for (int n = 3; n <= 20; n++)
        {
            double[,] DL = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                long tr = 0;
                for (int j = 0; j < n; j++)
                {
                    int d = Math.Min(Math.Abs(i - j), n - Math.Abs(i - j));
                    tr += d;
                    if (i != j) DL[i, j] = -d;
                }
                DL[i, i] = tr;
            }
            double[] numEv = Eigenvalues(DL);
            double[] exactEv = new double[n];
            if (n % 2 == 0)
            {
                int m = n / 2;
                exactEv[0] = 0;
                int idx = 1;
                for (int k = 1; k < n; k++)
                {
                    if (k % 2 == 0) exactEv[idx++] = m * m;
                    else { double s = Math.Sin(Math.PI * k / (2.0 * m)); exactEv[idx++] = m * m + 1.0 / (s * s); }
                }
            }
            else
            {
                int m = (n - 1) / 2;
                exactEv[0] = 0;
                int idx = 1;
                for (int k = 1; k < n; k++)
                {
                    if (k % 2 == 0) { double c = Math.Cos(Math.PI * k / (2.0 * n)); exactEv[idx++] = m * (m + 1) + 0.25 / (c * c); }
                    else { double s = Math.Sin(Math.PI * k / (2.0 * n)); exactEv[idx++] = m * (m + 1) + 0.25 / (s * s); }
                }
            }
            Array.Sort(exactEv); Array.Reverse(exactEv);
            for (int i = 0; i < n; i++)
                maxSpecErr = Math.Max(maxSpecErr, Math.Abs(numEv[i] - exactEv[i]));
        }
        Console.WriteLine(string.Format("Max spectral error across ALL C_3..C_20: {0:E3}", maxSpecErr));

        // 4. Check finite values of k against the maximum-degree bound.
        Console.WriteLine("\n=== CHECK 4: Finite check of the maximum-degree bound for Delta(G) = n - k (k = 2..300) ===");
        // Exact analytical bound for sum_{s=3}^{k+1} min(v_s * r, r(r+1)/2):
        // We proved asymptotic constant C_0 = sqrt((34 + 11*sqrt(11))/75) = 0.969418...
        // Test clean closed-form formula: N_deg(k) = (k==2 ? 8 : ceil( C_0 * k^(3/2) + 2*k ))?
        double C0 = Math.Sqrt((34.0 + 11.0 * Math.Sqrt(11.0)) / 75.0);
        Console.WriteLine(string.Format("C0 = sqrt((34 + 11*sqrt(11))/75) = {0:F8}", C0));
        bool t3Ok = true;
        for (int k = 2; k <= 300; k++)
        {
            int N = (k == 2) ? 8 : (int)Math.Ceiling(C0 * Math.Pow(k, 1.5) + 2.0 * k);
            // Check BOTH r=n and 1 <= r <= N-1
            double maxW = 2.0 * (N - k + 1) * (N - k) / 2.0
                + (double)(N - k + 1) * ((k - 1) * (k + 4) / 2.0)
                + (double)(k + 1) * (k - 1) * (k - 2) / 2.0;
            bool ok = maxW <= (double)(N + 2) * (N + 1) * N / 6.0;
            for (int r = 1; r <= N - 1 && ok; r++)
            {
                double ex = (double)r * N - (double)N * (N - 1) / 2.0 + (double)r * (r + 1) / 2.0;
                for (int s = 3; s <= k + 1; s++)
                {
                    int vs = Math.Min(k - 1, k + 1 - (s + 1) / 2);
                    ex += Math.Min((double)vs * r, (double)r * (r + 1) / 2.0);
                }
                if (ex > (double)r * (r + 1) * (r + 2) / 6.0 + 1e-9) ok = false;
            }
            if (!ok) { t3Ok = false; Console.WriteLine(string.Format("T3 FAIL at k={0}, N={1}", k, N)); }
        }
        Console.WriteLine("Trial order ceil(C0*k^1.5 + 2k), with order 8 at k=2, passes for k=2..300: " + t3Ok);
        if (!allSHOk || !t3Ok) throw new InvalidOperationException("A numerical check failed.");

        Console.WriteLine("\n=== Maximum degree n - 2 at orders 4 through 7 ===");
        for (int n = 4; n <= 7; n++)
        {
            // Vertex 0 is adjacent to 1, 2, ..., n-2 (degree n-2). Vertex n-1 is NOT adjacent to 0.
            // Remaining edges: among {1..n-2} (size m=n-2, pairs = (n-2)(n-3)/2) and between {n-1} and {1..n-2} (n-2 edges, at least 1 for connectivity).
            // For n=7, m=5: pairs in {1..5} = 10, edges to 6 = 5, total 15 bits = 32768 candidate masks.
            int m = n - 2;
            List<int[]> pairs = new List<int[]>();
            for (int i = 1; i <= m; i++)
                for (int j = i + 1; j <= m; j++)
                    pairs.Add(new int[] { i, j });
            for (int i = 1; i <= m; i++)
                pairs.Add(new int[] { i, n - 1 });
            int totalBits = pairs.Count;
            int violCount = 0;
            double maxExAll = -1e9;
            string bestDesc = "";
            int bestRAll = 0;
            for (int mask = 0; mask < (1 << totalBits); mask++)
            {
                // Check connectivity: vertex n-1 must have at least one neighbor in 1..m
                int lastBits = mask >> (m * (m - 1) / 2);
                if (lastBits == 0) continue;
                bool[,] adj = new bool[n, n];
                for (int i = 1; i <= m; i++) adj[0, i] = adj[i, 0] = true;
                for (int b = 0; b < totalBits; b++)
                    if (((mask >> b) & 1) != 0)
                    {
                        int u = pairs[b][0], v = pairs[b][1];
                        adj[u, v] = adj[v, u] = true;
                    }
                // Check max degree == n-2
                int maxDeg = 0;
                for (int i = 0; i < n; i++)
                {
                    int d = 0;
                    for (int j = 0; j < n; j++) if (adj[i, j]) d++;
                    if (d > maxDeg) maxDeg = d;
                }
                if (maxDeg != n - 2) continue;

                double ex; int br; long W; int diam; double[] evals;
                EvalGraph(n, adj, out ex, out br, out W, out diam, out evals);
                if (ex > 1e-6)
                {
                    violCount++;
                    if (ex > maxExAll)
                    {
                        maxExAll = ex; bestRAll = br;
                        // describe degree sequence and edges
                        int eCnt = 0;
                        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (adj[i, j]) eCnt++;
                        bestDesc = string.Format("edges={0} diam={1} W={2} mask={3}", eCnt, diam, W, mask);
                    }
                }
            }
            Console.WriteLine(string.Format("n={0} (Delta={1}): {2} labeled violations | worst ex={3:F6} at r={4} ({5})",
                n, n - 2, violCount, maxExAll, bestRAll, bestDesc));
        }
    }
}
'@
Add-Type -TypeDefinition $code
[FinalVerify]::Run()
