"""Exact-arithmetic checks for the L8 and L13 coefficient certificates.

The script uses only the Python standard library.  Polynomials are stored as
coefficient lists in the monomial order y^(D-j) z^j.  All K_m polynomials are
scaled by 6, so every calculation is integral.

This is an audit companion, not a replacement for the infinite-parameter
inequalities in the manuscript.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb


def convolve(left: list[int], right: list[int]) -> list[int]:
    result = [0] * (len(left) + len(right) - 1)
    for i, left_coefficient in enumerate(left):
        if left_coefficient == 0:
            continue
        for j, right_coefficient in enumerate(right):
            result[i + j] += left_coefficient * right_coefficient
    return result


def add(left: list[int], right: list[int], scale: int = 1) -> list[int]:
    result = [0] * max(len(left), len(right))
    for i, coefficient in enumerate(left):
        result[i] += coefficient
    for i, coefficient in enumerate(right):
        result[i] += scale * coefficient
    return result


def multiply_by_p_power(coefficients: list[int], power: int) -> list[int]:
    return [0] * power + coefficients + [0] * power


def h_coefficients(degree: int) -> list[int]:
    return [1] * (degree + 1)


def m_coefficients(degree: int) -> list[int]:
    if degree == 0:
        return [2]
    result = [0] * (degree + 1)
    result[0] = 1
    result[-1] = 1
    return result


def l_coefficients(size: int, epsilon: int) -> list[int]:
    if epsilon == 0:
        return [comb(size, j + 1) for j in range(size - 1)]
    return [size * comb(size - 1, j) for j in range(size)]


def a_coefficients(size: int, epsilon: int) -> list[int]:
    degree = size - 2 + epsilon
    return add(
        l_coefficients(size, epsilon),
        h_coefficients(degree),
        scale=-size,
    )


def scaled_k_coefficients(size: int, tails: tuple[int, ...]) -> list[int]:
    """Return the coefficients of 6 K_m(size; tails)."""
    m = len(tails)
    reserve_tail = [1]
    endpoint_tail = [1]
    for tail in tails:
        reserve_tail = convolve(reserve_tail, h_coefficients(tail + 1))
        endpoint_tail = convolve(endpoint_tail, h_coefficients(tail))

    reserve = multiply_by_p_power(
        convolve(l_coefficients(size, 0), reserve_tail),
        1,
    )
    endpoint = multiply_by_p_power(
        convolve(m_coefficients(size - m), endpoint_tail),
        m,
    )
    return add(reserve, endpoint, scale=12)


def scaled_extension_coefficients(
    size: int,
    extension_size: int,
    epsilon: int,
    tails: tuple[int, ...],
) -> list[int]:
    """Return the coefficients of 6 E_{t,epsilon} K_m."""
    new_tail = extension_size - 3 + epsilon
    background = convolve(
        a_coefficients(extension_size, epsilon),
        scaled_k_coefficients(size, tails),
    )
    extended = scaled_k_coefficients(size, tails + (new_tail,))
    return add(background, extended, scale=extension_size)


def scaled_uniform_extension_coefficients(
    size: int,
    extension_size: int,
    epsilon: int,
    tails: tuple[int, ...],
    u: Fraction,
) -> list[Fraction]:
    """Return 6 E^(u) K_m for kappa=t-epsilon*u."""
    degree = extension_size - 2 + epsilon
    new_tail = degree - 1
    kappa = Fraction(extension_size) - epsilon * u
    background_factor = add(
        l_coefficients(extension_size, epsilon),
        h_coefficients(degree),
        scale=-kappa,
    )
    background = convolve(
        background_factor,
        scaled_k_coefficients(size, tails),
    )
    extended = scaled_k_coefficients(size, tails + (new_tail,))
    return add(background, extended, scale=kappa)


def schur_coefficients(coefficients: list[int]) -> list[int]:
    """Return Schur coefficients, still scaled by 6."""
    return [
        coefficient - (coefficients[j - 1] if j else 0)
        for j, coefficient in enumerate(coefficients[: (len(coefficients) + 1) // 2])
    ]


def negative_atoms(coefficients: list[int]) -> tuple[tuple[int, int], ...]:
    return tuple(
        (j, coefficient)
        for j, coefficient in enumerate(schur_coefficients(coefficients))
        if coefficient < 0
    )


EXPECTED_EK0 = {
    (3, 3, 0): ((2, -27),),
    (3, 3, 1): ((2, -18),),
    (3, 4, 0): ((2, -6),),
    (3, 4, 1): ((3, -24),),
    (4, 3, 0): ((2, -18),),
    (4, 3, 1): ((2, -6), (3, -18)),
    (4, 4, 0): ((3, -28),),
    (4, 4, 1): ((3, -32),),
    (4, 5, 0): ((3, -10),),
    (4, 5, 1): ((4, -40),),
    (4, 6, 1): ((4, -12),),
    (4, 7, 1): ((5, -14),),
    (5, 3, 0): ((2, -6),),
    (5, 5, 0): ((4, -10),),
}

EXPECTED_EK1 = {
    (4, 0, 3, 0): ((3, -18),),
    (4, 1, 3, 1): ((4, -6),),
    (5, 1, 3, 0): ((4, -6),),
}


def verify_extension_scan(max_a: int, max_t: int, max_n: int) -> None:
    found_ek0 = {}
    found_ek1 = {}
    found_ek2 = {}

    for size in range(3, max_a + 1):
        for extension_size in range(3, max_t + 1):
            for epsilon in (0, 1):
                atoms = negative_atoms(
                    scaled_extension_coefficients(
                        size, extension_size, epsilon, ()
                    )
                )
                if atoms:
                    found_ek0[(size, extension_size, epsilon)] = atoms

                for tail in range(max_n + 1):
                    atoms = negative_atoms(
                        scaled_extension_coefficients(
                            size, extension_size, epsilon, (tail,)
                        )
                    )
                    if atoms:
                        found_ek1[(size, tail, extension_size, epsilon)] = atoms

                for first, second in combinations_with_replacement(
                    range(max_n + 1), 2
                ):
                    atoms = negative_atoms(
                        scaled_extension_coefficients(
                            size,
                            extension_size,
                            epsilon,
                            (first, second),
                        )
                    )
                    if atoms:
                        found_ek2[
                            (size, first, second, extension_size, epsilon)
                        ] = atoms

    expected_ek0 = {
        key: value
        for key, value in EXPECTED_EK0.items()
        if key[0] <= max_a and key[1] <= max_t
    }
    expected_ek1 = {
        key: value
        for key, value in EXPECTED_EK1.items()
        if key[0] <= max_a and key[2] <= max_t and key[1] <= max_n
    }

    if found_ek0 != expected_ek0:
        raise AssertionError(
            f"E K_0 mismatch\nexpected={expected_ek0}\nfound={found_ek0}"
        )
    if found_ek1 != expected_ek1:
        raise AssertionError(
            f"E K_1 mismatch\nexpected={expected_ek1}\nfound={found_ek1}"
        )
    if found_ek2:
        raise AssertionError(f"unexpected E K_2 negatives: {found_ek2}")

    print(
        "Extension scan PASS: "
        f"3<=a<={max_a}, 3<=t<={max_t}, 0<=n_i<={max_n}"
    )
    print("  E K_0: exactly 14 listed instances within the scanned box")
    print("  E K_1: exactly 3 listed instances within the scanned box")
    print("  E K_2: no negative Schur atoms within the scanned box")

    # The original scan is exactly u=0.  For epsilon=0 the operator is
    # independent of u, so only the genuinely new endpoint (u,epsilon)=(1,1)
    # needs an additional scan.
    endpoint_ek0 = {}
    endpoint_ek1 = {}
    endpoint_ek2 = {}
    u = Fraction(1)
    epsilon = 1
    for size in range(3, max_a + 1):
        for extension_size in range(3, max_t + 1):
            atoms = negative_atoms(
                scaled_uniform_extension_coefficients(
                    size, extension_size, epsilon, (), u
                )
            )
            if atoms:
                endpoint_ek0[(size, extension_size, epsilon)] = atoms

            for tail in range(max_n + 1):
                atoms = negative_atoms(
                    scaled_uniform_extension_coefficients(
                        size,
                        extension_size,
                        epsilon,
                        (tail,),
                        u,
                    )
                )
                if atoms:
                    endpoint_ek1[
                        (size, tail, extension_size, epsilon)
                    ] = atoms

            for first, second in combinations_with_replacement(
                range(max_n + 1), 2
            ):
                atoms = negative_atoms(
                    scaled_uniform_extension_coefficients(
                        size,
                        extension_size,
                        epsilon,
                        (first, second),
                        u,
                    )
                )
                if atoms:
                    endpoint_ek2[
                        (
                            size,
                            first,
                            second,
                            extension_size,
                            epsilon,
                        )
                    ] = atoms

    expected_endpoint_ek0 = {
        key: value for key, value in expected_ek0.items() if key[2] == 1
    }
    expected_endpoint_ek1 = {
        key: value for key, value in expected_ek1.items() if key[3] == 1
    }
    if endpoint_ek0 != expected_endpoint_ek0:
        raise AssertionError(
            f"uniform E K_0 mismatch at (u,epsilon)=(1,1): "
            f"{endpoint_ek0}"
        )
    if endpoint_ek1 != expected_endpoint_ek1:
        raise AssertionError(
            f"uniform E K_1 mismatch at (u,epsilon)=(1,1): "
            f"{endpoint_ek1}"
        )
    if endpoint_ek2:
        raise AssertionError(
            f"uniform E K_2 negatives at (u,epsilon)=(1,1): "
            f"{endpoint_ek2}"
        )

    print("  Uniform endpoint (u,epsilon)=(1,1) has the same classification")


def verify_atomic_kernels(max_a: int, max_n: int) -> None:
    expected_k2 = {
        (4, 0, 0): ((3, -6),),
        (5, 0, 1): ((4, -2),),
    }

    for size in range(3, max_a + 1):
        k0_atoms = negative_atoms(scaled_k_coefficients(size, ()))
        expected_k0 = ((1, size - 12),) if size < 12 else ()
        if k0_atoms != expected_k0:
            raise AssertionError(
                f"K_0 formula mismatch at a={size}: "
                f"expected={expected_k0}, found={k0_atoms}"
            )

        for tail in range(max_n + 1):
            k1_atoms = negative_atoms(
                scaled_k_coefficients(size, (tail,))
            )
            expected_k1 = ()
            if tail <= size - 3:
                index = min(tail + 1, size - tail - 3)
                coefficient = comb(size, index + 1) - 12
                if coefficient < 0:
                    expected_k1 = ((tail + 2, coefficient),)
            if k1_atoms != expected_k1:
                raise AssertionError(
                    f"K_1 formula mismatch at a={size}, n={tail}: "
                    f"expected={expected_k1}, found={k1_atoms}"
                )

        for first, second in combinations_with_replacement(
            range(max_n + 1), 2
        ):
            k2_atoms = negative_atoms(
                scaled_k_coefficients(size, (first, second))
            )
            expected = expected_k2.get((size, first, second), ())
            if k2_atoms != expected:
                raise AssertionError(
                    f"K_2 formula mismatch at "
                    f"a={size}, n=({first},{second}): "
                    f"expected={expected}, found={k2_atoms}"
                )

        for first, second, third in combinations_with_replacement(
            range(max_n + 1), 3
        ):
            k3_atoms = negative_atoms(
                scaled_k_coefficients(size, (first, second, third))
            )
            if k3_atoms:
                raise AssertionError(
                    f"unexpected K_3 negative at "
                    f"a={size}, n=({first},{second},{third}): {k3_atoms}"
                )

    print(
        "Atomic-kernel scan PASS: "
        f"3<=a<={max_a}, 0<=n_i<={max_n}"
    )
    print("  K_0 and K_1 agree with the closed coefficient formulas")
    print("  K_2 has exactly the two listed exceptional atoms")
    print("  K_3 has no negative Schur atoms within the scanned box")


def verify_two_endpoint_kernel(max_size: int) -> None:
    for first in range(3, max_size + 1):
        for second in range(first, max_size + 1):
            base = multiply_by_p_power(
                convolve(
                    l_coefficients(first, 0),
                    l_coefficients(second, 0),
                ),
                1,
            )
            correction = [0] * (first + second - 1)
            correction[first - 1] += 2
            correction[second - 1] += 2
            atoms = negative_atoms(add(base, correction))
            if atoms:
                raise AssertionError(
                    f"two-endpoint failure at ({first}, {second}): {atoms}"
                )
    print(
        "Two-endpoint kernel PASS: "
        f"3<=a<=b<={max_size}"
    )


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-a", type=int, default=20)
    parser.add_argument("--max-t", type=int, default=30)
    parser.add_argument("--max-n", type=int, default=10)
    parser.add_argument("--max-endpoint", type=int, default=80)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    verify_two_endpoint_kernel(args.max_endpoint)
    verify_atomic_kernels(args.max_a, args.max_n)
    verify_extension_scan(args.max_a, args.max_t, args.max_n)


if __name__ == "__main__":
    main()
