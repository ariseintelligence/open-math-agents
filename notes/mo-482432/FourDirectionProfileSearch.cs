using System;
using System.Collections.Generic;

public sealed class FourDirectionProfileSearch
{
    private const int Labels = 4;
    private const int Slots = 2 * Labels;
    private static readonly int[] From = { 0, 0, 0, 1, 1, 2 };
    private static readonly int[] To = { 1, 2, 3, 2, 3, 3 };

    private readonly int modulus;
    private readonly int directionCount;
    private readonly int slots;
    private readonly int size;
    private readonly int[] place;
    private readonly byte[][] coordinate;
    private readonly int[] edges;
    private readonly int[] left;
    private readonly int[] right;
    private readonly int[] distance;
    private readonly int[] queue;

    private FourDirectionProfileSearch(int modulus, int directionCount = Labels)
    {
        this.modulus = modulus;
        this.directionCount = directionCount;
        slots = 2 * directionCount;
        place = new int[directionCount];
        place[0] = 1;
        for (int i = 1; i < directionCount; i++)
            place[i] = checked(place[i - 1] * modulus);
        size = place[directionCount - 1] * modulus;
        coordinate = new byte[directionCount][];
        for (int axis = 0; axis < directionCount; axis++)
        {
            coordinate[axis] = new byte[size];
            for (int index = 0; index < size; index++)
                coordinate[axis][index] = (byte)(index / place[axis] % modulus);
        }
        edges = new int[slots * size];
        left = new int[size];
        right = new int[size];
        distance = new int[size];
        queue = new int[size];
    }

    private void BuildEdges(int[,] matrix)
    {
        for (int direction = 0; direction < directionCount; direction++)
        {
            int[][] plus = new int[directionCount][];
            int[][] minus = new int[directionCount][];
            for (int axis = 0; axis < directionCount; axis++)
            {
                plus[axis] = new int[modulus];
                minus[axis] = new int[modulus];
                int shift = matrix[direction, axis];
                for (int value = 0; value < modulus; value++)
                {
                    plus[axis][value] = (value + shift + modulus) % modulus * place[axis];
                    minus[axis][value] = (value - shift + modulus) % modulus * place[axis];
                }
            }
            for (int vertex = 1; vertex < size; vertex++)
            {
                int start = slots * vertex + 2 * direction;
                if (coordinate[direction][vertex] == 0)
                {
                    edges[start] = -1;
                    edges[start + 1] = -1;
                    continue;
                }
                int forward = 0, backward = 0;
                for (int axis = 0; axis < directionCount; axis++)
                {
                    int value = coordinate[axis][vertex];
                    forward += plus[axis][value];
                    backward += minus[axis][value];
                }
                edges[start] = forward;
                edges[start + 1] = backward;
            }
        }
    }

    private bool Layers()
    {
        int end = 0;
        Array.Fill(distance, -1);
        for (int source = 1; source < size; source++)
        {
            if (left[source] >= 0) continue;
            queue[end++] = source;
            distance[source] = 0;
        }
        bool hasPath = false;
        for (int j = 0; j < end; j++)
        {
            int source = queue[j];
            for (int k = slots * source; k < slots * (source + 1); k++)
            {
                int target = edges[k];
                if (target < 0) continue;
                int owner = right[target];
                if (owner < 0)
                {
                    hasPath = true;
                    continue;
                }
                if (distance[owner] >= 0) continue;
                distance[owner] = distance[source] + 1;
                queue[end++] = owner;
            }
        }
        return hasPath;
    }

    private bool Augment(int source)
    {
        for (int k = slots * source; k < slots * (source + 1); k++)
        {
            int target = edges[k];
            if (target < 0) continue;
            int owner = right[target];
            if (owner >= 0 && (distance[owner] != distance[source] + 1 || !Augment(owner))) continue;
            left[source] = target;
            right[target] = source;
            return true;
        }
        distance[source] = -1;
        return false;
    }

    private int Match(int[,] matrix)
    {
        BuildEdges(matrix);
        Array.Fill(left, -1);
        Array.Fill(right, -1);
        int matched = 0;
        for (int vertex = 1; vertex < size; vertex++)
        {
            for (int k = slots * vertex; k < slots * (vertex + 1); k++)
            {
                int target = edges[k];
                if (target < 0 || right[target] >= 0) continue;
                left[vertex] = target;
                right[target] = vertex;
                matched++;
                break;
            }
        }
        while (matched < size - 1 && Layers())
        {
            for (int source = 1; source < size; source++)
                if (left[source] < 0 && Augment(source)) matched++;
        }
        return matched;
    }

    public static string Run(int p, int r, int coefficientSamples)
    {
        var search = new FourDirectionProfileSearch(p * r);
        int[] colors = new int[6];
        int[] incidence = new int[Labels];
        int[] values = new int[6];
        int[,] matrix = new int[Labels, Labels];
        int patterns = 0, checks = 0;
        var random = new Random(482432);
        for (int code = 0; code < 729; code++)
        {
            int number = code;
            Array.Clear(incidence, 0, incidence.Length);
            for (int k = 0; k < colors.Length; k++)
            {
                colors[k] = number % 3;
                number /= 3;
                if (colors[k] == 0) continue;
                incidence[From[k]] |= colors[k];
                incidence[To[k]] |= colors[k];
            }
            bool relevant = Array.TrueForAll(incidence, bits => bits != 0);
            for (int k = 0; k < colors.Length && relevant; k++)
            {
                if (colors[k] == 0) continue;
                int incidentColors = incidence[From[k]] | incidence[To[k]];
                if (incidentColors != 3) relevant = false;
            }
            if (!relevant) continue;
            patterns++;
            for (int test = 0; test < coefficientSamples; test++)
            {
                for (int k = 0; k < colors.Length; k++)
                {
                    int value = colors[k] == 1 ? r * (test == 0 ? 1 : random.Next(1, p))
                        : colors[k] == 2 ? p * (test == 0 ? 1 : random.Next(1, r)) : 0;
                    values[k] = value;
                    matrix[From[k], To[k]] = value;
                    matrix[To[k], From[k]] = -value;
                }
                checks++;
                int result = search.Match(matrix);
                if (result < search.size - 1)
                    return $"DEFICIT pattern={code} entries={string.Join(",", values)} matched={result} required={search.size - 1} checks={checks}";
            }
        }
        return $"No deficit modulo {p * r}: {patterns} support patterns, {checks} coefficient assignments tested, {search.size - 1} nonzero profiles per graph.";
    }
    private void VerifyCover()
    {
        for (int source = 1; source < size; source++)
        {
            int target = left[source];
            if (target <= 0 || target >= size || right[target] != source)
                throw new InvalidOperationException("The proposed matching is not a permutation.");
            bool allowed = false;
            for (int k = slots * source; k < slots * (source + 1); k++)
                if (edges[k] == target) { allowed = true; break; }
            if (!allowed)
                throw new InvalidOperationException("The proposed permutation uses a forbidden move.");
        }
    }

    // Multiplying every matrix entry and profile coordinate by a unit
    // preserves the graph. Normalize the earliest edge of each prime order.
    public static string RunExhaustiveMixed(int p, int r)
    {
        var search = new FourDirectionProfileSearch(p * r);
        int[] colors = new int[6];
        int[] options = new int[6];
        int[] values = new int[6];
        int[,] matrix = new int[Labels, Labels];
        int patterns = 0, checks = 0;
        for (int code = 0; code < 729; code++)
        {
            int number = code, firstP = -1, firstR = -1, cases = 1;
            for (int k = 0; k < colors.Length; k++)
            {
                int color = number % 3;
                colors[k] = color;
                number /= 3;
                options[k] = 1;
                if (color == 1)
                {
                    if (firstP < 0) firstP = k;
                    else options[k] = p - 1;
                }
                if (color == 2)
                {
                    if (firstR < 0) firstR = k;
                    else options[k] = r - 1;
                }
                cases *= options[k];
            }
            if (firstP < 0 || firstR < 0) continue;
            patterns++;
            for (int test = 0; test < cases; test++)
            {
                int digit = test;
                for (int k = 0; k < colors.Length; k++)
                {
                    int multiplier = 1 + digit % options[k];
                    digit /= options[k];
                    int value = colors[k] == 1 ? r * multiplier : colors[k] == 2 ? p * multiplier : 0;
                    values[k] = value;
                    matrix[From[k], To[k]] = value;
                    matrix[To[k], From[k]] = -value;
                }
                checks++;
                int matched = search.Match(matrix);
                if (matched < search.size - 1)
                    return $"DEFICIT pattern={code} entries={string.Join(",", values)} matched={matched} required={search.size - 1} checks={checks}";
                search.VerifyCover();
                if (checks % 1000 == 0)
                    Console.WriteLine($"Exhaustive search verified {checks} normalized matrices.");
            }
        }
        return $"Verified all mixed nonunit matrices modulo {p * r}: {patterns} labeled support patterns, {checks} normalized matrices, {search.size - 1} nonzero profiles per graph.";
    }

    private static int[][] BuildEdgePermutations()
    {
        var maps = new List<int[]>();
        for (int a = 0; a < Labels; a++)
        for (int b = 0; b < Labels; b++)
        for (int c = 0; c < Labels; c++)
        {
            if (a == b || a == c || b == c) continue;
            int[] permutation = { a, b, c, 6 - a - b - c };
            int[] map = new int[From.Length];
            for (int edge = 0; edge < map.Length; edge++)
            {
                int u = permutation[From[edge]], v = permutation[To[edge]];
                int low = Math.Min(u, v), high = Math.Max(u, v);
                for (int source = 0; source < From.Length; source++)
                {
                    if (From[source] != low || To[source] != high) continue;
                    map[edge] = u < v ? source + 1 : -(source + 1);
                    break;
                }
            }
            maps.Add(map);
        }
        return maps.ToArray();
    }

    private static int PermutedSupport(int[] colors, int[] edgeMap)
    {
        int code = 0, place = 1;
        foreach (int entry in edgeMap)
        {
            code += place * colors[Math.Abs(entry) - 1];
            place *= 3;
        }
        return code;
    }

    private static bool IsOddPrime(int p)
    {
        if (p < 3 || p % 2 == 0) return false;
        for (int d = 3; d <= p / d; d += 2)
            if (p % d == 0) return false;
        return true;
    }

    private static int[] NonzeroInverses(int p)
    {
        int[] inverses = new int[p];
        for (int a = 1; a < p; a++)
        for (int b = 1; b < p; b++)
            if (a * b % p == 1) { inverses[a] = b; break; }
        return inverses;
    }

    private static int ConjugatedEntry(int[] entries, int[] edgeMap, int mask, int edge, int m)
    {
        int from = edgeMap[edge];
        int value = entries[Math.Abs(from) - 1];
        bool negate = ((mask >> From[edge]) & 1) != ((mask >> To[edge]) & 1);
        return value == 0 || negate == (from < 0) ? value : m - value;
    }

    private static bool IsLeastRepresentative(int[] entries, int[] colors, List<int[]> stabilizer,
        int firstP, int firstR, int p, int r, int[] pInverse, int[] rInverse)
    {
        int m = p * r;
        foreach (int[] map in stabilizer)
        for (int mask = 0; mask < 8; mask++)
        {
            // Simultaneously reversing all four signs gives the same conjugation.
            int scaleP = pInverse[ConjugatedEntry(entries, map, mask, firstP, m) / r];
            int scaleR = rInverse[ConjugatedEntry(entries, map, mask, firstR, m) / p];
            for (int edge = 0; edge < entries.Length; edge++)
            {
                if (colors[edge] == 0) continue;
                int raw = ConjugatedEntry(entries, map, mask, edge, m);
                int candidate = colors[edge] == 1
                    ? r * (raw / r * scaleP % p)
                    : p * (raw / p * scaleR % r);
                if (candidate < entries[edge]) return false;
                if (candidate > entries[edge]) break;
            }
        }
        return true;
    }

    // Relabeling and simultaneous row/column sign changes preserve the matching question.
    // Renormalize the earliest edge of each prime order after each such transformation.
    public static string RunOrbitReducedMixed(int p, int r)
    {
        if (!IsOddPrime(p) || !IsOddPrime(r) || p == r)
            throw new ArgumentException("Expected distinct odd primes.");
        long m = (long)p * r;
        if (m > byte.MaxValue + 1 || Slots * m * m * m * m > Array.MaxLength)
            throw new ArgumentOutOfRangeException(nameof(r), "The profile table exceeds array bounds.");

        var search = new FourDirectionProfileSearch((int)m);
        int[][] permutations = BuildEdgePermutations();
        int[] inverseP = NonzeroInverses(p), inverseR = NonzeroInverses(r);
        int[] colors = new int[From.Length];
        int[] choices = new int[From.Length];
        int[] entries = new int[From.Length];
        int[,] matrix = new int[Labels, Labels];
        int labeledSupports = 0, supportOrbits = 0, checkedRepresentatives = 0;
        long normalizedMatrices = 0;
        for (int support = 0; support < 729; support++)
        {
            int digits = support, firstP = -1, firstR = -1, cases = 1;
            for (int edge = 0; edge < colors.Length; edge++)
            {
                int color = digits % 3;
                colors[edge] = color;
                digits /= 3;
                choices[edge] = 1;
                if (color == 1)
                {
                    if (firstP < 0) firstP = edge;
                    else choices[edge] = p - 1;
                }
                if (color == 2)
                {
                    if (firstR < 0) firstR = edge;
                    else choices[edge] = r - 1;
                }
                cases = checked(cases * choices[edge]);
            }
            if (firstP < 0 || firstR < 0) continue;
            labeledSupports++;
            normalizedMatrices += cases;

            var stabilizer = new List<int[]>();
            bool leastSupport = true;
            foreach (int[] map in permutations)
            {
                int candidate = PermutedSupport(colors, map);
                if (candidate < support) { leastSupport = false; break; }
                if (candidate == support) stabilizer.Add(map);
            }
            if (!leastSupport) continue;
            supportOrbits++;

            for (int code = 0; code < cases; code++)
            {
                int remaining = code;
                for (int edge = 0; edge < colors.Length; edge++)
                {
                    int coefficient = 1 + remaining % choices[edge];
                    remaining /= choices[edge];
                    entries[edge] = colors[edge] == 1 ? r * coefficient
                        : colors[edge] == 2 ? p * coefficient : 0;
                }
                if (!IsLeastRepresentative(entries, colors, stabilizer, firstP, firstR,
                    p, r, inverseP, inverseR)) continue;

                for (int edge = 0; edge < entries.Length; edge++)
                {
                    matrix[From[edge], To[edge]] = entries[edge];
                    matrix[To[edge], From[edge]] = -entries[edge];
                }
                checkedRepresentatives++;
                int matched = search.Match(matrix);
                if (matched < search.size - 1)
                    return $"DEFICIT modulus={m} entries={string.Join(",", entries)} matched={matched} required={search.size - 1}";
                search.VerifyCover();
                if (checkedRepresentatives % 100 == 0)
                    Console.WriteLine($"Modulo {m}: verified {checkedRepresentatives} orbit representatives.");
            }
        }
        return $"Verified all mixed nonunit matrices modulo {m}: {labeledSupports} labeled supports, {supportOrbits} support orbits, {normalizedMatrices} unit-normalized labeled matrices, {checkedRepresentatives} orbit representatives, {search.size - 1} nonzero profiles per graph.";
    }

    public static string RunFiveDirectionSupportExamples(int firstPrime, int secondPrime, int[] supports)
    {
        const int count = 5;
        const int supportCount = 59049;
        if (!IsOddPrime(firstPrime) || !IsOddPrime(secondPrime) || firstPrime == secondPrime)
            throw new ArgumentException("Two distinct odd primes are required.");
        if (supports == null || supports.Length == 0)
            throw new ArgumentException("Supply the mixed support codes to check.", nameof(supports));

        long product = (long)firstPrime * secondPrime;
        if (product > byte.MaxValue + 1 || 2 * count * product * product * product * product * product > Array.MaxLength)
            throw new ArgumentOutOfRangeException(nameof(secondPrime), "The profile table exceeds array bounds.");
        var search = new FourDirectionProfileSearch((int)product, count);
        var matrix = new int[count, count];
        int trials = 0;
        foreach (int support in supports)
        {
            if (support < 0 || support >= supportCount)
                throw new ArgumentOutOfRangeException(nameof(supports), support, "Support code must have at most ten ternary digits.");

            // Swapping the primes gives another numerical instance unless
            // a support-preserving relabeling happens to identify the two assignments.
            for (int swap = 0; swap <= 1; swap++)
            {
                int digits = support;
                bool hasFirst = false, hasSecond = false;
                for (int i = 0; i < count; i++)
                {
                    for (int j = i + 1; j < count; j++)
                    {
                        int color = digits % 3;
                        digits /= 3;
                        hasFirst |= color == 1;
                        hasSecond |= color == 2;
                        int value = color == 0 ? 0
                            : color == 1 ? (swap == 0 ? secondPrime : firstPrime)
                            : (swap == 0 ? firstPrime : secondPrime);
                        matrix[i, j] = value;
                        matrix[j, i] = -value;
                    }
                }
                if (!hasFirst || !hasSecond)
                    throw new ArgumentException($"Support {support} does not use both prime colors.", nameof(supports));

                int matched = search.Match(matrix);
                if (matched != search.size - 1)
                    return $"DEFICIT modulus={product} support={support} swapped={swap == 1} matched={matched} required={search.size - 1}";
                search.VerifyCover();
                trials++;
                if (trials % 10 == 0)
                    Console.WriteLine($"Modulo {product}: verified {trials} of {2 * supports.Length} five-direction examples.");
            }
        }
        return $"Verified {trials} five-direction examples across {supports.Length} support representatives modulo {product}, with {search.size - 1} nonzero profiles per graph.";
    }
}
