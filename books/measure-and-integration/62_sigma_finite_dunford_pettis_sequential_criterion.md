# 第六十二章　σ 有限空间的 Dunford–Pettis 子列判据

有限测度空间的 Dunford–Pettis 判据刻画一致可积性与 $L^1$ 中相对弱紧性的等价关系。在 σ 有限测度空间中，还需控制穷尽集补集上的积分，因为弱收敛涉及所有有界可测测试函数。本章通过对角子列抽取与一个固定测试函数的构造，建立相应的弱序列紧性判据。

## 62.1 弱序列紧性判据

仍取 [第六十一章](61_sigma_finite_vitali_and_integral_tightness.md) 的有限测度递增穷尽 $E_k$ 与两个尾函数 $\tau(M),\rho(k)$。本章考虑实值 $L^1$ 空间，其弱收敛可由所有 $L^\infty$ 中的测试函数刻画：

$$
f_n\rightharpoonup f\quad\Longleftrightarrow\quad
\int_X f_n h\,d\mu\longrightarrow\int_X fh\,d\mu
\quad(h\in L^\infty(\mu)).
$$

该等价关系来自第十四章的对偶表示定理。

**定理。** 对非空函数族 $\mathcal U\subseteq L^1(\mu)$，下列两个条件等价（空间为 σ 有限，函数族取实值可积函数）：

- $\tau(M)\to0$ 且 $\rho(k)\to0$；
- 从 $\mathcal U$ 中取出的每个序列都具有在 $L^1$ 中弱收敛的子列（极限可以不在 $\mathcal U$ 内）。

若使用经典 Eberlein–Šmulian 定理，还可将后一条件表达为相对弱紧性；本章只需直接证明上述序列版本。

## 62.2 充分性：对角子列与局部弱极限

由上章，两个尾条件推出 $\sup_{f\in\mathcal U}\|f\|_1\le C$。给定任意序列 $(f_n)$，将其限制于 $E_1$，用 [第二十三章](23_dunford_pettis_weak_compactness_and_uniform_integrability.md) 的有限测度结论选取弱收敛子列。再将该子列限制于 $E_2$ 并选取进一步的弱收敛子列，依次进行，最后取对角子列 $(g_n)$。对于每个固定 $k$，它的尾部属于第 $k$ 次抽取所得的子列，因而在 $E_k$ 上弱收敛于某个 $u_k\in L^1(E_k)$。

这些极限相容：若 $m\ge k$，任取 $h\in L^\infty(E_k)$ 并将其零延拓至 $E_m$，两个限制序列的弱收敛性给出 $\int_{E_k}u_k h=\int_{E_k}u_m h$。由有界测试函数的分离性，$u_m=u_k$ 在 $E_k$ 几乎处处成立。故在各不交层 $E_k\setminus E_{k-1}$（取 $E_0=\varnothing$）上用 $u_k$ 定义 $u$，得到全局可测函数，且它在每个 $E_k$ 上几乎处处等于 $u_k$。

由局部弱收敛及范数弱下半连续性 $\int_{E_k}|u|\le C$。单调收敛推出 $u\in L^1$。更精确地在 $E_m\setminus E_k$（$m>k$）上应用同样估计：

$$
\int_{E_m\setminus E_k}|u|\le\liminf_n\int_{E_m\setminus E_k}|g_n|
\le\rho(k).
$$

令 $m\to\infty$，得 $\int_{X\setminus E_k}|u|\le\rho(k)$。对任意 $h\in L^\infty(X)$，将积分分解为穷尽集及其补集上的积分：

$$
\left|\int_X(g_n-u)h\right|
\le\left|\int_{E_k}(g_n-u)h\right|+2\|h\|_\infty\rho(k).
$$

先在固定 $k$ 上令 $n\to\infty$，再令 $k\to\infty$，得到 $g_n\rightharpoonup u$。

## 62.3 弱收敛序列的积分紧性

设 $f_n\rightharpoonup f$ 于 $L^1$。减去极限，令 $v_n=f_n-f\rightharpoonup0$；只需证明 $(v_n)$ 具有积分紧性，因为 $f$ 自身的积分尾趋零。

反设积分紧性不成立，则存在 $\epsilon>0$，对于每个 $k$ 都有指标任意大的 $v_n$ 满足 $\int_{X\setminus E_k}|v_n|\ge\epsilon$。这可以从紧性失败推出：若对某个 $k$ 只有有限个满足该下界的项，则增大 $k$ 可使这有限项在补集上的积分也小于 $\epsilon$，与紧性失败给出的统一正下界矛盾（取 $\epsilon$ 严格小于 $\lim_{k\to\infty}\sup_n\int_{X\setminus E_k}|v_n|$）。据此构造递增索引 $k_j,n_j$，并构造一个固定的测试函数 $h$。设 $k_0=0,E_{k_0}=\varnothing$。在第 $j$ 步，$h$ 已定义在 $E_{k_{j-1}}$，绝对值不超过一；将其作零延拓，作为固定有界测试。由弱收敛可取充分大的 $n_j$，同时满足

$$
\left|\int_{E_{k_{j-1}}}h v_{n_j}\right|<\epsilon/4,\qquad
\int_{X\setminus E_{k_{j-1}}}|v_{n_j}|\ge\epsilon.
$$

然后增大 $k_j>k_{j-1}$，使所选函数在补集上的积分 $\int_{X\setminus E_{k_j}}|v_{n_j}|<\epsilon/4$。在差集 $E_{k_j}\setminus E_{k_{j-1}}$ 上定义 $h=\operatorname{sgn}(v_{n_j})$。这样得到一个全局可测、绝对值不超过一的测试函数（在未定义部分取零）。

对每个 $j$，新选差集的积分至少 $3\epsilon/4$，此前各差集的积分之和的绝对值小于 $\epsilon/4$，后续各差集的积分之和的绝对值也小于 $\epsilon/4$。所以

$$
\int_X h v_{n_j}>\epsilon/4.
$$

这与弱收敛 $v_n\rightharpoonup0$ 矛盾。此处使用的是同一个固定函数 $h$，而非随 $v_{n_j}$ 变化的测试函数。这一点保证了弱收敛性质的适用性。

## 62.4 必要性：全局一致可积性

若 $f_n\rightharpoonup f$，弱收敛在每个有限测度区域 $E_k$ 上保持，因为有界测试函数可作零延拓。有限测度 Dunford–Pettis 结论保证 $\{f_n|_{E_k}\}$ 高度一致可积：弱收敛序列加上其极限是弱紧集。由上一节的全局积分紧性，对任意 $\epsilon>0$ 可先选 $k$ 使穷尽集补集上的积分小于 $\epsilon/2$，再在 $E_k$ 中选择 $M$ 使截尾积分小于 $\epsilon/2$。从而得到全局高度一致可积。

若从 $\mathcal U$ 任取序列都有弱收敛子列，则 $\mathcal U$ 自身具有两个尾条件。否则，若积分紧性失败，选 $\epsilon>0$ 与 $f_j\in\mathcal U$ 满足 $\int_{X\setminus E_j}|f_j|\ge\epsilon$；任何弱收敛子列由于索引仍趋于无穷，都会违反弱收敛序列的积分紧性。若高度一致可积失败，则类似地选择 $\int_{\{|f_j|>j\}}|f_j|\ge\epsilon$，其任意弱收敛子列都违反上一段的全局高度一致可积。这两个反证分别证明两个必要条件。

## 62.5 习题

<div data-mb-exercise="ch62-ex01">

设 $(u_k)$ 是第 62.2 节的各有限区域局部弱极限。证明其相容性，并说明由不交层定义的 $u$ 为什么在每个 $E_k$ 上等于 $u_k$ 几乎处处。

</div>

<div data-mb-exercise="ch62-ex02">

从局部弱收敛和积分紧性独立证明 $\int_{X\setminus E_k}|u|\le\rho(k)$，然后完成全空间的一个固定 $L^\infty$ 测试的收敛估计。

</div>

<div data-mb-exercise="ch62-ex03">

详细说明 62.3 中为什么对每个穷尽集，其补集上的积分达到正下界的序列项具有任意大的指标，并核对所构造测试函数的最终正下界。

</div>

<div data-mb-exercise="ch62-ex04">

在实半线上给出一个高度一致可积但不可能有 $L^1$ 弱收敛子列的序列；由本章定理证明其不具有所要求的弱收敛子列，而非仅讨论逐点极限。

</div>

<div data-mb-exercise="ch62-ex05">

若 $f_n\rightharpoonup f$，证明全局高度一致可积。明确指出有限测度结论及积分紧性分别用于估计哪一部分积分。

</div>

[本章习题解答](SOLUTIONS.md#第六十二章)
