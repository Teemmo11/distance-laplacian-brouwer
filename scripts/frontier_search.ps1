$code = @'
using System;
using System.Collections.Generic;

public class FrontierSearch
{
    public static double[] Eigenvalues(double[,] A)
    {
        int n = A.GetLength(0);
        double[,] M = (double[,])A.Clone();
        for (int iter = 0; iter < 150 * n * n; iter++)
        {
            int p = 0, q = 1;
            double maxOff = 0.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                {
                    double v = Math.Abs(M[i, j]);
                    if (v > maxOff) { maxOff = v; p = i; q = j; }
                }
            if (maxOff < 1e-11) break;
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

    // Fast exact evaluation for lexicographic/weighted path (block-symmetric!)
    // Consider a path of length D (D+1 blocks: 0..D) where block i has size a[i] >= 1.
    // Within block i, vertices are either independent (intraDist = 2 if a[i]>1, provided connected to neighbor) or clique (intraDist = 1).
    // Wait: if block i is an independent set with a[i] >= 2, and all vertices of block i connect to all vertices of block i-1 and i+1,
    // then distance within block i is 2, and between block i and j (i!=j) is |i-j|.
    // What are the EXACT eigenvalues of D^L for such a graph?
    // 1) For each block i with a[i] > 1: (a[i]-1) eigenvalues equal to Tr(i) + intraDist[i] !
    // 2) Remaining (D+1) eigenvalues come from the (D+1)x(D+1) symmetric quotient matrix!
    public static double EvalBlowup(int[] a, bool isIndep, out int bestR, out double Wout)
    {
        int K = a.Length; // D = K - 1
        int n = 0;
        for (int i = 0; i < K; i++) n += a[i];
        int intra = isIndep ? 2 : 1;
        double[] Tr = new double[K];
        double W2 = 0;
        for (int i = 0; i < K; i++)
        {
            double tr = (a[i] - 1) * intra;
            for (int j = 0; j < K; j++)
                if (i != j) tr += a[j] * Math.Abs(i - j);
            Tr[i] = tr;
            W2 += a[i] * tr;
        }
        Wout = W2 / 2.0;

        // Build symmetrized quotient matrix Q (K x K):
        // Original quotient entry M[i,j] = -a[j]*|i-j| for i!=j, and M[i,i] = Tr[i] - (a[i]-1)*intra
        // Symmetrize by S = diag(sqrt(a)) * M * diag(1/sqrt(a)):
        // S[i,j] = -sqrt(a[i]*a[j])*|i-j| for i!=j, S[i,i] = Tr[i] - (a[i]-1)*intra
        double[,] S = new double[K, K];
        for (int i = 0; i < K; i++)
        {
            S[i, i] = Tr[i] - (a[i] - 1) * intra;
            for (int j = 0; j < K; j++)
                if (i != j) S[i, j] = -Math.Sqrt((double)a[i] * a[j]) * Math.Abs(i - j);
        }
        double[] qEvals = Eigenvalues(S);
        List<double> allEvals = new List<double>(n);
        for (int i = 0; i < K; i++)
        {
            allEvals.Add(qEvals[i]);
            for (int t = 1; t < a[i]; t++) allEvals.Add(Tr[i] + intra);
        }
        allEvals.Sort();
        allEvals.Reverse();

        double psum = 0;
        double maxEx = -1e18;
        bestR = 0;
        for (int r = 1; r <= n; r++)
        {
            psum += allEvals[r - 1];
            double binom = (double)(r + 2) * (r + 1) * r / 6.0;
            double ex = psum - (Wout + binom);
            if (ex > maxEx) { maxEx = ex; bestR = r; }
        }
        return maxEx;
    }

    public static void SearchDiameterFrontier()
    {
        Console.WriteLine("=== Max Failing Order n for Blown-Up Path of Diameter D ===");
        // Test symmetric ends (a, 1, 1, ..., 1, a) with both independent sets and cliques
        for (int D = 2; D <= 30; D++)
        {
            int maxN_indep = 0, bestA_indep = 0, bestR_indep = 0;
            double bestEx_indep = 0;
            int maxN_clique = 0;
            // Double broom (leaves at ends): a[0]=a, a[D]=a, middle 1s (indep at ends = double broom!)
            // Wait: in double broom, ends only connect to 1 and D-1, which is EXACTLY a[0]=a, a[1]=1, ..., a[D-1]=1, a[D]=a with indep!
            for (int a = 1; a <= 5 * D + 10; a++)
            {
                int[] arr = new int[D + 1];
                for (int i = 0; i <= D; i++) arr[i] = 1;
                arr[0] = a; arr[D] = a;
                int br; double W;
                double ex = EvalBlowup(arr, true, out br, out W);
                if (ex > 1e-6) { maxN_indep = 2 * a + D - 1; bestA_indep = a; bestR_indep = br; bestEx_indep = ex; }
                double ex2 = EvalBlowup(arr, false, out br, out W);
                if (ex2 > 1e-6) { maxN_clique = 2 * a + D - 1; }
            }
            if (D <= 15 || D % 5 == 0)
                Console.WriteLine(string.Format("D={0,2}: DoubleBroom max_n={1,3} (a={2,2}, r={3,2}, ex={4:F3}) | CliqueEnds max_n={5,3} | ratio n/D={6:F3}",
                    D, maxN_indep, bestA_indep, bestR_indep, bestEx_indep, maxN_clique, (double)maxN_indep / D));
        }

        Console.WriteLine("\n=== Testing Star-of-Blowups / Multi-Cluster of Diameter D (even D=2L) ===");
        // What about m independent clusters of size a at distance 2L from each other (center + m paths of length L-1 + a leaves at each end)?
        // Actually, even simpler: m clusters of size a, pairwise distance D between clusters, intra-cluster distance 2 (indep) or 1 (clique).
        // Let's test Diameter 2 (complete multipartite K_{a,a,...,a}) and Diameter 3, 4, 6 with hill-climbing on blowup vectors!
        var rng = new Random(123);
        foreach (int D in new int[] { 3, 4, 5, 6, 8, 10, 15, 20 })
        {
            // Try to maximize n = sum(a[i]) such that EvalBlowup(a, true) > 0
            int[] a = new int[D + 1];
            for (int i = 0; i <= D; i++) a[i] = 1;
            int n = D + 1;
            // Greedily add vertices to whichever block maximizes excess!
            while (true)
            {
                double bestEx = -1e18;
                int bestIdx = -1;
                for (int i = 0; i <= D; i++)
                {
                    a[i]++;
                    int br; double W;
                    double ex = EvalBlowup(a, true, out br, out W);
                    if (ex > bestEx) { bestEx = ex; bestIdx = i; }
                    a[i]--;
                }
                if (bestEx > 1e-6 && n < 2000)
                {
                    a[bestIdx]++;
                    n++;
                }
                else break;
            }
            int brf; double Wf;
            double exf = EvalBlowup(a, true, out brf, out Wf);
            Console.WriteLine(string.Format("Greedy Blowup D={0,2}: max_n={1,4} (n/D={2:F3}, r={3}) profile=[{4}] ex={5:F4}",
                D, n, (double)n / D, brf, string.Join(",", a), exf));
        }
    }
}
'@
Add-Type -TypeDefinition $code
[FrontierSearch]::SearchDiameterFrontier()
