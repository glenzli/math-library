# 第二十一章　同一张泊松点图，哪些波动会比另一些忘得更快

把一张泊松点图不断稀释再补齐，单纯的点数偏差按一个速率消失，来自成对点的偏差则可能消失得更快。难处在于，任意统计量未必现成地写成“单点项加点对项”；即使写出类似表达，低阶和高阶也可能混在一起。本章在有限强度下用一族显式生成函数，将平方可积的统计量拆成互相正交的部分。拆分后，每一阶在更新半群下都有固定衰减率；上一章的方差上界也就变成清楚的记账规则：总方差数每一份一次，添点能量则把第几阶再乘上几。

## 21.1　一个生成函数同时记住所有阶

沿用[第二十章](20_poisson_thinning_semigroup_and_poincare.md)的有限强度 $\mu$、$\eta$、$P_t$ 与 $D_x$。对于有界实简单函数 $f$，定义
$$
\mathcal E_{zf}(\zeta)
=\exp\!\left(-z\int f\,d\mu\right)\prod_{x\in\zeta}(1+zf(x)),\qquad
I_n(f^{\otimes n})=n!\,[z^n]\mathcal E_{zf}(\eta).
\tag{21.1}
$$
乘积按重数，空积为一，$z$ 可取复数；这个生成函数不需要 $1+zf$ 是正的。对固定 $R$ 及 $|z|\le R$，其模不超过 $e^{R\int |f|d\mu}(1+R\|f\|_\infty)^{\eta(E)}$，平方有有限期望。通过在更大的圆上使用 Cauchy 系数估计，可在每个有限圆盘内按 $L^2$ 收敛展开生成函数。因此可以分别提取两个变量的系数来算二阶矩。

**命题 21.1（阶数正交、范数与衰减）。** 若 $f,g$ 是有界实简单函数，$m,n\ge1$，则
$$
\mathbb E I_n(f^{\otimes n})I_m(g^{\otimes m})
=\mathbf1_{\{n=m\}}n!\langle f,g\rangle_{L^2(\mu)}^{\,n},\qquad
P_t I_n(f^{\otimes n})=e^{-nt}I_n(f^{\otimes n}).
\tag{21.2}
$$
每个 $I_n$ 的期望为零，零阶项恒为一。

**证明。** 对点数条件化（或按简单函数的共同分割用独立 Poisson 计数），乘积公式给
$$
\mathbb E\,\mathcal E_{zf}(\eta)=1,\qquad
\mathbb E[\mathcal E_{zf}(\eta)\mathcal E_{wg}(\eta)]
=\exp(zw\langle f,g\rangle).
$$
第二式中 $\int(zf+wg)$ 恰好消去，剩下逐点乘积的交叉项 $zwfg$。比较 $z^nw^m$ 系数即得正交性与因子 $n!$。对给定点图，保留决策把每个旧点的因子平均为 $1+e^{-t}zf(x)$，新点的乘积期望则为 $\exp[(1-e^{-t})z\int f\,d\mu]$。和归一化指数相乘，故 $P_t\mathcal E_{zf}=\mathcal E_{e^{-t}zf}$。因 $P_t$ 在 $L^2$ 收缩，逐项取系数合法，得到第二式。

## 21.2　这些阶数够不够拼出任意读数

令 $L^2_{\mathrm{sym}}(\mu^{\otimes n})$ 为对 $n$ 个坐标的排列不变的实平方可积核。纯张量 $f^{\otimes n}$（$f$ 有界简单）的线性张成在其中稠密：简单矩形张量在乘积空间中稠密；对称化后，再用多线性极化，把对称化的混合张量写成纯张量的线性组合。例如从 $(\sum_j t_j f_j)^{\otimes n}$ 的 $t_1\cdots t_n$ 系数读出对称化的 $f_1\otimes\cdots\otimes f_n$，这个系数也能用有限次函数取值重构。由 (21.2)，$I_n$ 按线性组合定义后一致：其 $L^2$ 范数的平方恰是核的范数平方乘 $n!$。故它有唯一连续延拓到全部对称核。

**定理 21.2（有限强度下的泊松混沌展开）。** 对每个实 $F(\eta)\in L^2$，存在唯一一列对称核 $f_n\in L^2_{\mathrm{sym}}(\mu^{\otimes n})$，使
$$
F=\mathbb EF+\sum_{n=1}^\infty I_n(f_n)\quad\text{在 }L^2\text{ 中},\qquad
\operatorname{Var}F=\sum_{n=1}^\infty n!\|f_n\|_2^2,
\qquad
P_tF=\mathbb EF+\sum_{n=1}^\infty e^{-nt} I_n(f_n).
\tag{21.3}
$$

**证明。** 延拓后的各阶像都是闭子空间、彼此正交，并与常数正交。只需证明没有非零 $F$ 与所有这些子空间都正交。若有这样的 $F$，则由 (21.1) 的展开，$\mathbb E[F\mathcal E_f(\eta)]=0$ 对有界实简单 $f$ 成立。给定任意有限个不交的可测集 $A_1,\ldots,A_d$，取 $f=\sum_j(t_j-1)\mathbf1_{A_j}$，得到
$$
\mathbb E\!\left[F\prod_j t_j^{\eta(A_j)}\right]=0
$$
对实数 $t_j$ 在一附近成立。左端是各 $t_j$ 的整生成函数：在任意有界圆盘上绝对收敛由 Cauchy–Schwarz 和泊松计数的指数矩保证。逐变量使用恒等定理，得到每个计数组合所对应的系数 $\mathbb E[F\mathbf1_{\{\eta(A_j)=k_j,\ \forall j\}}]=0$。有限组计数的事件（任意重叠的集合可先分成不交小块）生成点图的计数 $\sigma$ 代数。由单调类定理，$F$ 与这个 $\sigma$ 代数的所有有界函数正交，因此 $F=0$。从而各正交像张满 $L^2$，给出展开、Parseval 等式，且由收缩性将 (21.2) 的衰减传到整个和。

## 21.3　第几阶，添点能量就乘上几

**定理 21.3（添点能量的阶数公式）。** 设 $F$ 的核如 (21.3)。则在非负扩展实数意义下，
$$
\mathbb E\int |D_xF(\eta)|^2\,\mu(dx)=\sum_{n\ge1} n\,n!\,\|f_n\|_2^2.
\tag{21.4}
$$
特别地，[泊松 Poincaré 不等式](20_poisson_thinning_semigroup_and_poincare.md) 取等当且仅当 $F=\mathbb EF+I_1(f_1)$。

**证明。** 先设 $F$ 有界。利用 (21.3) 的正交性，
$$
\frac{\mathbb E[F(F-P_tF)]}{t}
=\sum_{n\ge1}\frac{1-e^{-nt}}{t}\,n!\|f_n\|_2^2 .
$$
当 $t\downarrow0$，左端由生成元及能量式 (20.4) 收敛到添点能量；右端系数单调趋于 $n$，由单调收敛定理得 (21.4)。

为覆盖一般 $L^2$ 读数，需要区分两个方向。若添点能量有限，将 $F$ 截断为有界函数，截断的添点能量不超过原值；由 $L^2$ 收敛，每个固定阶的核收敛。先只取前 $N$ 项，再让 $N$ 增大，得右端不超过原能量。

反过来，若右端有限，可用有限个纯张量的线性组合逼近 $F$ 的各有限前段，使逼近在 $L^2$ 范数和右端加权范数下都收敛。对每个纯张量，在 (21.1) 左边添一个点只多乘 $1+zf(x)$，所以
$$
D_x I_n(f^{\otimes n})=n f(x) I_{n-1}(f^{\otimes(n-1)}).
$$
因降阶后不同阶仍正交，同阶内的添点内积由 (21.2) 正好给 $n\,n!$ 乘核的内积，故公式对这些有限组合成立。于是逼近序列的添点差在 $L^2$ 的乘积测度下为 Cauchy。它的极限只能是 $D_xF$：从 $L^2$ 收敛选取一个几乎处处收敛的子列；第二十章的 Mecke 零集计算保证这一子列在 $\eta+\delta_x$ 上也对乘积测度几乎处处收敛，差自动趋向 $F(\eta+\delta_x)-F(\eta)$。再与差的 $L^2$ 极限比较得到相等，证明 (21.4)。如果一边无穷而另一边有限，前面两个蕴涵分别排除这种情况。取等时每个 $n\ge2$ 的核都必须为零，反之也成立。

**例 21.4（成对统计先除掉自己的单点项）。** 对 $N=\eta(E)\sim\operatorname{Poisson}(\lambda)$，取 $f=1$，生成式是 $e^{-\lambda z}(1+z)^N$。一阶为 $N-\lambda$，二阶为 $N(N-1)-2\lambda N+\lambda^2$。原始指标 $N(N-1)$ 不是纯二阶；减掉其中的一阶和常数之后，纯二阶的更新读数以 $e^{-2t}$ 衰减，方差为 $2\lambda^2$、添点能量为 $4\lambda^2$。这正是二阶“多乘一次二”的意思。一般强度下的 Fock 与混沌展开可参见 [Last 与 Penrose](https://arxiv.org/abs/0909.3205)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $N\sim\operatorname{Poisson}(\lambda)$，从 $e^{-\lambda z}(1+z)^N$ 写出三阶纯混沌。求它的方差和添点能量，并写出它的添点差。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 对不相交区域 $A,B$，记 $N_A=\eta(A),N_B=\eta(B)$ 与强度 $\alpha,\beta$。证明 $(N_A-\alpha)(N_B-\beta)$ 只有二阶分量，求其方差与能量。若两区域有重叠，这个简单的断言还能直接使用吗？

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 令 $F=N(N-1)$，用例 21.4 将 $F-\mathbb EF$ 分成两阶。求方差和能量，并用 $D_aF=2N$ 的直接差分核对能量（每个位置添一点对 $N$ 的效果相同）。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 设 $F$ 的常数、一阶项皆为零。利用 (21.3) 给出 $\|P_tF\|_2$ 关于 $\|F\|_2$ 的上界；在什么情况下存在非零的取等函数？

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 若 $F$ 只有常数、一阶、二阶项，分别写出 $\operatorname{Var}F$、$\operatorname{Var}P_tF$ 与添点能量。若已知总方差 $v$ 和能量 $D$，能否反推出两阶的方差贡献？

</div>
