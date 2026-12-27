# #h-e4259a7d9369acfe 有限交换环的极大理想幂与局部直积

教材来源：Git 修订 c054a935b1d31b3c45e97503351592a1e770677e 的 books/universal-algebra/50_finite_medial_quasigroup_local_operator_rings_and_monoliths.md，第 18–40 行。

引理 #h-9acb92024dc26d43（极大理想幂的有限局部直积分解）：非零有限交换含幺环 $B$ 的极大理想全体构成非空有限集合 $\mathcal M$。令 $J=\bigcap_{\mathfrak m\in\mathcal M}\mathfrak m$。存在正整数 $k$ 使 $J^k=0$，且对任意这样的 $k$，具有实际环同构
$$
 B\xrightarrow{\ \sim\ }\prod_{\mathfrak m\in\mathcal M} B/\mathfrak m^k,\qquad
 b\longmapsto(b+\mathfrak m^k)_{\mathfrak m\in\mathcal M}.
$$
各因子非零且为局部环，其唯一极大理想就是 $\mathfrak m/\mathfrak m^k$。

证明：在 Mathlib 中，有限性使原环成为 Artinian 环，实际极大谱是有限集合；非平凡含幺交换环具有极大理想。极大理想之交正是 Jacobson 根。直接复用已经证明的 Artinian 环 Jacobson 根幂零定理，得到某个 $n$ 使 $J^n=0$，取 $k=n+1$ 即是正的幂零指数（包括 $n=0$ 的边界）。

不同极大理想互素，且它们的任意幂仍互素。因此对任意整数 $k\geq 0$，有限族互素理想的积等于交，并且整数次幂与有限积交换，得实际等式
$$
 \bigcap_{\mathfrak m\in\mathcal M}\mathfrak m^k
 =\prod_{\mathfrak m\in\mathcal M}\mathfrak m^k
 =\left(\prod_{\mathfrak m\in\mathcal M}\mathfrak m\right)^k
 =J^k.
$$
其为零时，用真实零理想商的标准同构以及 Mathlib 的有限互素理想中国剩余定理，构造实际的环同构 $B\simeq\prod_{\mathfrak m}B/\mathfrak m^k$。证明它逐坐标恰是标准的商映射，不只是抽象同构的存在。

当 $k>0$，有 $\mathfrak m^k\subseteq\mathfrak m$，所以商环非零。由于已有的极大理想幂商单位判据，元素 $b+\mathfrak m^k$ 是单位当且仅当 $b\notin\mathfrak m$。若商中两元素和为一且都不是单位，则选原环代表元 $x,y\in\mathfrak m$；此时 $x+y-1\in\mathfrak m^k\subseteq\mathfrak m$，与 $1\notin\mathfrak m$ 矛盾。故两者至少一个为单位，得到真实局部环性质。再由其极大理想恰为非单位集合，使用上述单位判据可知极大理想沿商映射的原像正是 $\mathfrak m$。商映射满射，所以极大理想本身就是 $\mathfrak m$ 在商中的像，即 $\mathfrak m/\mathfrak m^k$。

这里直接复用已有 Artinian 幂零、一般互素理想及 CRT 定理；新增的是把这些标准工具拼接成原文要求的厚化局部因子实际同构、正指数、精确商映射和唯一极大理想的统一结论。它不同于已有的仅把约化 Artinian 环分解成域的结果。本对象不重复计入后续 50.3 的拟群分解或 50.4 的 socle 判据。
