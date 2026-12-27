# #h-b34e862c5e2d9ca1 幂迹判定特征多项式与幂零性

推论 #h-f3b97c745cfc5f67（幂迹判定特征多项式与幂零性）：设 $A,B\in\mathbb C^{n\times n}$，$n\ge1$。对所有 $1\le k\le n$ 都有 $\operatorname{tr}(A^k)=\operatorname{tr}(B^k)$，当且仅当 $p_A=p_B$。特别地，$A$ 幂零当且仅当 $\operatorname{tr}(A^k)=0$ 对所有 $1\le k\le n$ 成立。

证明：前 $n$ 项幂迹相等时，Newton 递推给出全部特征系数相等。反过来，特征多项式相等就给出按代数重数相同的根，故各阶幂迹相等。取 $B=0$，其正阶幂迹均为零，而 $p_B(z)=z^n$。幂零判据说明 $A$ 幂零当且仅当 $p_A(z)=z^n$，从而得到第二个等价。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/199_trace_powers_and_newton_identities.md` 的第 82–84 行。第 7–12 行给出记法，第 14–24、32–53 行给出两个前置结果。
