# 第五十一章　迹类算子、迹与对偶表示

迹类算子由紧算子的奇异值绝对可和性刻画。该条件比有限秩算子的算子范数逼近更强，使有限维迹能够连续延拓并保持正交基不变性。本章证明迹类的 Banach 算子理想结构、迹的循环性和对偶表征，以及两个 Hilbert–Schmidt 算子的乘积属于迹类。

## 51.1 迹类算子与迹范数

设 $\mathcal H$ 是无限维可分复 Hilbert 空间，内积对第一项线性。对紧算子 $T$，令 $s_j(T)$ 为 $|T|=(T^*T)^{1/2}$ 的非零本征值从大到小排列（按重数计，有限秩时补零）。由紧自伴算子的谱定理，有奇异值展开
$$
 T=\sum_j s_j\, R_{u_j,v_j},\qquad
 R_{x,y}z=\langle z,y\rangle x ,
$$
其中对应正奇异值的 $(u_j)$ 与 $(v_j)$ 分别正交归一。具体地，取 $v_j$ 为 $T^*T$ 在正谱上的单位本征向量，令 $u_j=T v_j/s_j$，可验证 $\langle u_i,u_j\rangle=\delta_{ij}$。由紧自伴谱定理，所取 $v_j$ 的闭线性张成空间为 $(\ker(T^*T))^\perp=(\ker T)^\perp$；在其正交补上 $T$ 为零，级数按算子范数收敛。

称紧算子 $T$ 为迹类，若 $\|T\|_1=\sum_j s_j(T)<\infty$；全体迹类记作 $\mathcal S_1$。本章的下标 $1$ 特指奇异值序列的绝对和范数，并不表示从 $L^1$ 到 $L^1$ 的算子范数。

**引理 51.1（奇异值部分和的变分表示）。** 对每个正整数 $n$，
$$
 \sum_{j=1}^n s_j(T)=\sup\left|\sum_{i=1}^n\langle T e_i,f_i\rangle\right|,
$$
上确界取遍所有两组长度为 $n$ 的正交归一向量 $(e_i)$、$(f_i)$。

**证明。** 在奇异值展开中，记对应于 $s_j$ 的系数为 $\alpha_j=\sum_i\langle e_i,v_j\rangle\langle u_j,f_i\rangle$。Cauchy–Schwarz 及算术几何平均不等式得
$$
 |\alpha_j|\le \frac12\left(\sum_i|\langle e_i,v_j\rangle|^2+
                                  \sum_i|\langle u_j,f_i\rangle|^2\right)\le1.
$$
对 $j$ 求和，Bessel 不等式又给 $\sum_j|\alpha_j|\le n$。令 $b_j=|\alpha_j|$，利用其总和不超过 $n$ 及非负递减权重 $s_j$，加权和由前 $n$ 项之和控制。具体地，
$$
 \sum_j s_j b_j\le
 \sum_{j\le n}s_j b_j+s_n\sum_{j>n}b_j
 \le\sum_{j\le n}s_j .
$$
由此得上界。若正奇异值至少有 $n$ 个，取 $e_i=v_i,f_i=u_i$ 即可取得等号；否则先选取全部对应正奇异值的奇异向量，再把两组分别扩充到长度 $n$，在输入侧以 $\ker T$ 中的单位正交向量补足。因此新增项为零；$T=0$ 的情形同样成立。

**定理 51.2（迹类 Banach 理想）。** $\mathcal S_1$ 在通常算子的线性运算下为 Banach 空间，范数为 $\|\cdot\|_1$，有限秩算子在其中稠密，并且对任意有界算子 $A,B$，
$$
 \|ATB\|_1\le\|A\|\,\|T\|_1\,\|B\|,\qquad T\in\mathcal S_1.
$$

**证明。** 令引理 51.1 中的 $n$ 遍取所有有限整数，得到迹范数为相应有限测试族的共同上确界。由于紧算子的和仍紧，这一有限测试上界保证迹类对相加封闭，并给出齐次性与三角不等式；$\|T\|\le\|T\|_1$ 还保证非退化性。对迹范数的 Cauchy 列 $T_m$，它也在算子范数下 Cauchy，极限 $T$ 仍紧。对固定的一组有限测试向量，$\sum\langle (T_m-T_k)e_i,f_i\rangle$ 随 $k\to\infty$ 收敛到对 $T_m-T$ 的测试。原来的迹范数 Cauchy 界因此传递给一切有限测试。再由引理的上确界形式，得到 $T_m-T\in\mathcal S_1$ 且 $\|T_m-T\|_1\to0$；进而 $T$ 属于同一空间。

对 $T\in\mathcal S_1$，奇异值展开截断至前 $N$ 项时，差的迹范数恰为 $\sum_{j>N}s_j\to0$，故有限秩稠密。秩一算子 $R_{x,y}$ 的唯一可能非零奇异值为 $\|x\|\|y\|$。因而在迹类 Banach 空间中，级数
$$
 \sum_j s_j R_{Au_j,B^*v_j}
$$
绝对收敛，各项迹范数之和不超过 $\|A\|\|B\|\sum_j s_j$。另一方面，算子范数收敛的极限为 $ATB$，因为秩一项满足 $A R_{u,v}B=R_{Au,B^*v}$。由此得理想估计。

上述理想估计表明，迹范数收敛在与固定有界算子左右复合时保持成立。以下关于迹的延拓均以迹范数为依据，而非算子范数。

## 51.2 迹的基不变性、循环性及对偶

**定理 51.3（迹与循环）。** 对任意迹类 $T$ 和任意正交归一基 $(e_i)$，级数 $\sum_i\langle T e_i,e_i\rangle$ 绝对收敛，其和 $\operatorname{Tr}T$ 与基无关。且
$$
 |\operatorname{Tr}T|\le\|T\|_1,\qquad
 \operatorname{Tr}(AT)=\operatorname{Tr}(TA)\quad(A\in\mathcal B(\mathcal H)).
$$

**证明。** 从奇异值展开和 Bessel 不等式，
$$
 \sum_i|\langle T e_i,e_i\rangle|
 \le \sum_j s_j \sum_i
       |\langle e_i,v_j\rangle\langle u_j,e_i\rangle|
 \le\sum_j s_j .
$$
最后一步关于 $i$ 应用 Cauchy–Schwarz，两个平方和由 Parseval 恒等式均为一。由上述绝对和界可交换求和次序。正交基展开给出 $\sum_i\langle e_i,v_j\rangle\langle u_j,e_i\rangle=\langle u_j,v_j\rangle$，从而
$$
 \operatorname{Tr}T=\sum_j s_j\langle u_j,v_j\rangle .
$$
右端仅依赖所固定的奇异值展开，从而与用于对角元计算的正交基无关，且给出迹的绝对值界。线性性也由任一固定正交基上的绝对收敛级数得到。

对秩一算子有 $\operatorname{Tr}R_{x,y}=\langle x,y\rangle$。因此 $\operatorname{Tr}(A R_{x,y})=\langle Ax,y\rangle=\operatorname{Tr}(R_{x,y}A)$。对有限秩求和，再由迹范数稠密性、理想估计及迹的连续性取极限，循环恒等式得证。这里的推导要求 $T$ 本身迹类且 $A$ 有界；这保证两种积都迹类。它没有证明在两个原因子均非迹类时的任何更强结论，尤其不能仅因交换子属于迹类就把其迹写成两个可能未定义的迹之差。

**定理 51.4（迹配对的精确范数）。** 对迹类 $T$，
$$
 \|T\|_1=\sup_{\|A\|\le1}|\operatorname{Tr}(AT)|.
$$
而且 $\mathcal S_1$ 的每个连续复线性泛函都能唯一写成 $T\mapsto\operatorname{Tr}(AT)$，其中 $A$ 有界；泛函范数为 $\|A\|$。

**证明。** 第一式的上界由理想估计和迹界得到。为证明下界，构造有界算子 $A$ 将每个 $u_j$ 映为 $v_j$，在由 $u_j$ 张成的闭子空间的正交补上取零。它是收缩算子，且从秩一表达和迹的连续性可见 $\operatorname{Tr}(AT)=\sum_j s_j$。

对给定连续线性泛函 $\Lambda$，将其作用于秩一算子。由 $\|R_{x,y}\|_1=\|x\|\|y\|$，则 $b(x,y)=\Lambda(R_{x,y})$ 为有界的半双线性形式，对 $x$ 线性、对 $y$ 共轭线性。Hilbert 空间 Riesz 表示定理保证存在唯一有界算子 $A$ 使 $b(x,y)=\langle Ax,y\rangle$，且 $\|A\|\le\|\Lambda\|$。于是 $\Lambda(R_{x,y})=\operatorname{Tr}(A R_{x,y})$；由有限秩稠密性推知该表示对全部迹类成立。理想估计与迹界给 $\|\Lambda\|\le\|A\|$，故两范数相等，唯一性已由在所有秩一算子上的取值确定。

## 51.3 Hilbert–Schmidt 算子的乘积

沿用 Hilbert–Schmidt 类 $\mathcal S_2$，即奇异值平方可和的紧算子；其范数 $\|B\|_2^2=\sum_j s_j(B)^2$。对任一正交归一基 $(e_j)$，将 $\sum_j\|B e_j\|^2$ 用奇异值展开式表示，应用 Tonelli 定理和 Parseval 等式得 $\sum_j\|B e_j\|^2=\|B\|_2^2$，同样有 $\|B^*\|_2=\|B\|_2$。

**推论 51.5（Hilbert–Schmidt 算子的乘积估计）。** 若 $A,B\in\mathcal S_2$，则 $AB\in\mathcal S_1$ 且
$$
 \|AB\|_1\le \|A\|_2\|B\|_2.
$$

**证明。** 用任意正交归一基展开中间向量，
$$
 AB=\sum_j R_{A e_j,B^*e_j}.
$$
有限部分和是 $AP_NB$，其中 $P_N$ 为前 $N$ 个基向量的投影；它在强算子意义下趋于 $AB$。另一方面秩一算子的迹范数和满足
$$
 \sum_j\|Ae_j\|\|B^*e_j\|
 \le\left(\sum_j\|Ae_j\|^2\right)^{1/2}
     \left(\sum_j\|B^*e_j\|^2\right)^{1/2}
 =\|A\|_2\|B\|_2 .
$$
故该秩一级数还在迹范数下收敛。两个极限必相同，且迹范数收敛及上式的估计给出所求不等式。

## 习题

<div data-mb-exercise="ch51-ex01">

**51.1　秩一算子的迹与迹范数。** 求 $R_{x,y}$ 的迹范数与迹；在 $x,y$ 非零且正交时，比较迹与迹范数。

</div>

<div data-mb-exercise="ch51-ex02">

**51.2　对角级数的条件收敛反例。** 在 $\ell^2(\mathbb N)$ 中取 $Te_n=(-1)^n e_n/n$，证明它是 Hilbert–Schmidt 算子而不是迹类。标准基对应的对角元级数条件收敛，说明为什么不能据此定义本章的迹。

</div>

<div data-mb-exercise="ch51-ex03">

**51.3　Hilbert–Schmidt 乘积估计的取等。** 取对角算子 $Ae_n=e_n/n$、$Be_n=(-1)^n e_n/n$，证明 $\|AB\|_1=\|A\|_2\|B\|_2$。写出其迹的绝对收敛级数。

</div>

<div data-mb-exercise="ch51-ex04">

**51.4　循环迹恒等式的适用条件。** 令单边移位 $Se_n=e_{n+1}$，求 $S^*S-SS^*$，以及它的迹。解释这为什么不与定理 51.3 的循环性矛盾。

</div>

<div data-mb-exercise="ch51-ex05">

**51.5　任意正交基上的有限秩压缩。** 若 $P_N$ 是任何正交归一基的前 $N$ 项投影、$T\in\mathcal S_1$，证明 $\|T-P_NTP_N\|_1\to0$，并推出这些有限截断的迹收敛到 $\operatorname{Tr}T$。

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
