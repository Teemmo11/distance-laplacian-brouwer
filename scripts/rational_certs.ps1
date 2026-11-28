$code = @'
using System;

public class RationalCerts
{
    public static void EigenDecomp(double[,] A, out double[] evals, out double[,] V)
    {
        int n = A.GetLength(0);
        double[,] M = (double[,])A.Clone();
        V = new double[n, n];
        for (int i = 0; i < n; i++) V[i, i] = 1.0;
        for (int iter = 0; iter < 200 * n * n; iter++)
        {
            int p = 0, q = 1; double maxOff = 0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (Math.Abs(M[i, j]) > maxOff) { maxOff = Math.Abs(M[i, j]); p = i; q = j; }
            if (maxOff < 1e-13) break;
            double app = M[p, p], aqq = M[q, q], apq = M[p, q];
            double tau = (aqq - app) / (2.0 * apq);
            double t = (tau >= 0 ? 1.0 : -1.0) / (Math.Abs(tau) + Math.Sqrt(1.0 + tau * tau));
            double c = 1.0 / Math.Sqrt(1.0 + t * t), s = t * c;
            for (int i = 0; i < n; i++)
            {
                if (i != p && i != q)
                {
                    double mip = M[i, p], miq = M[i, q];
                    M[i, p] = M[p, i] = c * mip - s * miq;
                    M[i, q] = M[q, i] = s * mip + c * miq;
                }
                double vip = V[i, p], viq = V[i, q];
                V[i, p] = c * vip - s * viq;
                V[i, q] = s * vip + c * viq;
            }
            M[p, p] = app - t * apq; M[q, q] = aqq + t * apq; M[p, q] = M[q, p] = 0;
        }
        double[] ev = new double[n];
        int[] idx = new int[n];
        for (int i = 0; i < n; i++) { ev[i] = M[i, i]; idx[i] = i; }
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (ev[idx[j]] > ev[idx[i]]) { int tmp = idx[i]; idx[i] = idx[j]; idx[j] = tmp; }
        double[] se = new double[n];
        double[,] sV = new double[n, n];
        for (int k = 0; k < n; k++)
        {
            se[k] = ev[idx[k]];
            for (int i = 0; i < n; i++) sV[i, k] = V[i, idx[k]];
        }
        evals = se; V = sV;
    }

    static long Gcd(long a, long b) { a = Math.Abs(a); b = Math.Abs(b); while (b != 0) { long t = a % b; a = b; b = t; } return a == 0 ? 1 : a; }

    // Given top r real eigenvectors, round to small integers and Gram-Schmidt over Q (cleared to exact integers!)
    static void FindIntOrthCert(string name, int[,] dist, int r, long targetRHS)
    {
        int n = dist.GetLength(0);
        double[,] DL = new double[n, n];
        int[,] DLi = new int[n, n];
        for (int i = 0; i < n; i++)
        {
            int tr = 0;
            for (int j = 0; j < n; j++) { tr += dist[i, j]; if (i != j) { DL[i, j] = -dist[i, j]; DLi[i, j] = -dist[i, j]; } }
            DL[i, i] = tr; DLi[i, i] = tr;
        }
        double[] ev; double[,] V;
        EigenDecomp(DL, out ev, out V);

        foreach (int scale in new int[] { 2, 3, 4, 5, 6, 8, 10, 12, 20 })
        {
            // Round each eigenvector to integer, then exact integer Gram-Schmidt!
            long[][] vecs = new long[r][];
            bool ok = true;
            for (int k = 0; k < r; k++)
            {
                long[] w = new long[n];
                for (int i = 0; i < n; i++) w[i] = (long)Math.Round(V[i, k] * scale);
                // Orthogonalize against previous vecs[0..k-1] using exact integer arithmetic
                for (int prev = 0; prev < k; prev++)
                {
                    long dot = 0, norm2 = 0;
                    for (int i = 0; i < n; i++) { dot += w[i] * vecs[prev][i]; norm2 += vecs[prev][i] * vecs[prev][i]; }
                    if (dot != 0)
                    {
                        long g = Gcd(dot, norm2);
                        long a = norm2 / g, b = dot / g;
                        for (int i = 0; i < n; i++) w[i] = a * w[i] - b * vecs[prev][i];
                    }
                }
                // Reduce by gcd
                long gg = 0;
                for (int i = 0; i < n; i++) gg = Gcd(gg, w[i]);
                if (gg == 0) { ok = false; break; }
                for (int i = 0; i < n; i++) w[i] /= gg;
                vecs[k] = w;
            }
            if (!ok) continue;

            // Verify pairwise orthogonality and compute exact rational sum of Rayleigh quotients!
            double totalRay = 0;
            for (int k = 0; k < r; k++)
            {
                long num = 0, den = 0;
                for (int i = 0; i < n; i++)
                {
                    den += vecs[k][i] * vecs[k][i];
                    for (int j = 0; j < n; j++) num += vecs[k][i] * DLi[i, j] * vecs[k][j];
                }
                totalRay += (double)num / den;
            }
            if (totalRay > targetRHS + 1e-6)
            {
                Console.WriteLine(string.Format("=== {0} (r={1}, targetRHS={2}) FOUND at scale={3}: sumRay={4:F6} > {2} ===",
                    name, r, targetRHS, scale, totalRay));
                for (int k = 0; k < r; k++)
                {
                    long num = 0, den = 0;
                    for (int i = 0; i < n; i++)
                    {
                        den += vecs[k][i] * vecs[k][i];
                        for (int j = 0; j < n; j++) num += vecs[k][i] * DLi[i, j] * vecs[k][j];
                    }
                    Console.WriteLine(string.Format("  v_{0} = [{1}]  (num={2}, den={3}, ray={4:F6})",
                        k, string.Join(", ", vecs[k]), num, den, (double)num / den));
                }
                return;
            }
        }
        Console.WriteLine("FAILED to find small integer cert for " + name);
    }

    public static void Run()
    {
        int[,] specs = new int[,] { {4, 2}, {5, 3}, {6, 4}, {7, 4}, {8, 5} };
        for (int s = 0; s < specs.GetLength(0); s++)
        {
            int n = specs[s, 0], r = specs[s, 1];
            int[,] dist = new int[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) dist[i, j] = Math.Abs(i - j);
            long W = (long)n * (n - 1) * (n + 1) / 6;
            long rhs = W + (long)r * (r + 1) * (r + 2) / 6;
            FindIntOrthCert("P_" + n, dist, r, rhs);
        }

        // Broom B(3, 4): n = 7. Path 0-1-2, plus 4 leaves 3,4,5,6 attached to vertex 0.
        // Distances:
        // 0: to 1 is 1, to 2 is 2, to 3..6 is 1
        // 1: to 0 is 1, to 2 is 1, to 3..6 is 2
        // 2: to 0 is 2, to 1 is 1, to 3..6 is 3
        // 3..6: to each other is 2
        int[,] bdist = new int[7, 7];
        int[][] adj = new int[][] {
            new int[]{1,3,4,5,6}, new int[]{0,2}, new int[]{1},
            new int[]{0}, new int[]{0}, new int[]{0}, new int[]{0}
        };
        for (int st = 0; st < 7; st++)
        {
            for (int i = 0; i < 7; i++) bdist[st, i] = -1;
            int[] q = new int[7]; int h = 0, tl = 0; q[tl++] = st; bdist[st, st] = 0;
            while (h < tl) { int u = q[h++]; foreach (int v in adj[u]) if (bdist[st, v] == -1) { bdist[st, v] = bdist[st, u] + 1; q[tl++] = v; } }
        }
        // W = 40, r = 4, binom(6,3) = 20 => rhs = 60
        FindIntOrthCert("Broom B(3,4)", bdist, 4, 60);
    }
}
'@
Add-Type -TypeDefinition $code
[RationalCerts]::Run()
