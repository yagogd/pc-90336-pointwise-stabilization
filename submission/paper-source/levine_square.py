# SPDX-License-Identifier: Apache-2.0
"""A finite legal word for the middle segment in Levine's example.

The boundary is absorbing. Each batch is a sequence of legal firings
of one vertex. Keeping all grains outside the box without firing those
sites would give exactly the same heights inside.
"""
from collections import deque


def square(radius=49, mass=5000):
    width = 2 * radius + 1
    stride = width + 2
    centre = (radius + 1) * (stride + 1)
    heights = [-1] * (stride * stride)  # -1 identifies a sink
    counts = [0] * len(heights)
    for j in range(1, width + 1):
        for i in range(1, width + 1):
            heights[j * stride + i] = 2
    heights[centre] += mass
    pending = deque([centre])
    offsets = (1, -1, stride, -stride)
    while pending:
        site = pending.popleft()
        times, heights[site] = divmod(heights[site], 4)
        counts[site] += times
        for offset in offsets:
            nbr = site + offset
            old = heights[nbr]
            if old < 0:
                continue
            heights[nbr] = old + times
            if old < 4 <= heights[nbr]:
                pending.append(nbr)
    row = counts[centre - radius:centre + radius + 1]
    result = (sum(counts), counts[centre], min(row))
    if max(heights) > 3 or result != (2796045, 4285, 7):
        raise RuntimeError("The finite firing check failed.")
    return result


if __name__ == "__main__":
    total, centre, least = square()
    print("Firings", total)
    print("Count at the origin", centre)
    print("Minimum on the central row", least)
