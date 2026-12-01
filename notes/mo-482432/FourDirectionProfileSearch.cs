using System;

public sealed class FourDirectionProfileSearch
{
    private const int Labels = 4;
    private const int Slots = 2 * Labels;
    private static readonly int[] From = { 0, 0, 0, 1, 1, 2 };
    private static readonly int[] To = { 1, 2, 3, 2, 3, 3 };

    private readonly int modulus;
    private readonly int size;
    private readonly int[] place;
    private readonly byte[][] coordinate;
    private readonly int[] edges;
    private readonly int[] left;
    private readonly int[] right;
    private readonly int[] distance;
    private readonly int[] queue;

    private FourDirectionProfileSearch(int modulus)
    {
        this.modulus = modulus;
        place = new[] { 1, modulus, modulus * modulus, modulus * modulus * modulus };
        size = place[Labels - 1] * modulus;
        coordinate = new byte[Labels][];
        for (int axis = 0; axis < Labels; axis++)
        {
            coordinate[axis] = new byte[size];
            for (int index = 0; index < size; index++)
                coordinate[axis][index] = (byte)(index / place[axis] % modulus);
        }
        edges = new int[Slots * size];
        left = new int[size];
        right = new int[size];
        distance = new int[size];
        queue = new int[size];
    }

    private void BuildEdges(int[,] matrix)
    {
        for (int direction = 0; direction < Labels; direction++)
        {
            int[][] plus = new int[Labels][];
            int[][] minus = new int[Labels][];
            for (int axis = 0; axis < Labels; axis++)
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
                int start = Slots * vertex + 2 * direction;
                if (coordinate[direction][vertex] == 0)
                {
                    edges[start] = -1;
                    edges[start + 1] = -1;
                    continue;
                }
                int a = coordinate[0][vertex], b = coordinate[1][vertex];
                int c = coordinate[2][vertex], d = coordinate[3][vertex];
                edges[start] = plus[0][a] + plus[1][b] + plus[2][c] + plus[3][d];
                edges[start + 1] = minus[0][a] + minus[1][b] + minus[2][c] + minus[3][d];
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
            for (int k = Slots * source; k < Slots * (source + 1); k++)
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
        for (int k = Slots * source; k < Slots * (source + 1); k++)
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
            for (int k = Slots * vertex; k < Slots * (vertex + 1); k++)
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
            for (int k = Slots * source; k < Slots * (source + 1); k++)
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

}