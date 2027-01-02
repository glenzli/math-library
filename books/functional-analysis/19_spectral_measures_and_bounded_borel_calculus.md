# 第十九章　连续函数代入算子以后，怎样按一段谱切开向量

在 $L^2([0,1])$ 上，乘以坐标 $t$ 的算子没有非零特征向量，但保留函数在 $[0,1/2]$ 上的值、在其余部分置零，仍定义了一个自然的正交投影。第十六章建立了连续函数演算，尚不能直接处理区间的示性函数。为推广至有界 Borel 函数，本章首先确定向量 $x$ 的谱测度，再借助此测度证明相应算子的强收敛。

## 19.1　从连续读数重建向量的谱质量

设 $A$ 是非零复 Hilbert 空间 $H$ 上的有界自伴算子，$K=\sigma(A)\subset\mathbb R$，内积对第一变量线性。由[第十六章](16_selfadjoint_continuous_functional_calculus.md)的连续函数演算，对实值非负 $f\in C(K)$ 有 $\langle f(A)x,x\rangle\ge0$。对固定的 $x$，这里使用 Riesz–Markov 定理（《测度与积分》第十三章）作为外部输入：紧度量空间 $K$ 上的正连续线性泛函由唯一有限正正则 Borel 测度表示。将它用在上述正线性读数上，给出唯一有限正 Borel 测度 $\mu_x$：
$$
\langle f(A)x,x\rangle=\int_K f\,d\mu_x,\qquad
\mu_x(K)=\|x\|^2.
\tag{19.1}
$$
先对实值 $f$ 应用正线性泛函表示定理，再对复值函数按实部与虚部分解。所得测度由连续函数的积分唯一确定，并不要求谱由离散特征值组成。

对 $x,y\in H$，再定义复测度
$$
\mu_{x,y}=\frac14\sum_{k=0}^3 i^k\mu_{x+i^k y}.
$$
极化公式给出 $\langle f(A)x,y\rangle=\int f\,d\mu_{x,y}$；系数 $i^k$ 对应目前第一变量线性的约定。极化式对一般复 $f$ 也成立，因为对任意半双线性形式，展开各 $x+i^k y$ 的对角读数后，乘 $i^k$ 求和恰好留下第一变量为 $x$、第二变量为 $y$ 的项。有限复测度由连续测试唯一识别：若两个有限复测度对所有 $f\in C(K)$ 的积分相等，则它们相等。对非空闭集 $F$ 用连续函数 $\max(0,1-n\,d(\cdot,F))$ 有界逐点逼近 $\mathbf1_F$，就得两测度在闭集上一致；闭集对有限交封闭并生成 Borel 集，由测度唯一性推出结论。空集不需逼近。

**引理 19.1（交叉测度估计）。** 对任意 Borel 集 $B$，$(x,y)\mapsto\mu_{x,y}(B)$ 是半正定的半双线性形式，即对第一变量线性、第二变量共轭线性，且 $\mu_{x,x}(B)=\mu_x(B)\ge0$。因此
$$
|\mu_{x,y}(B)|\le\mu_x(B)^{1/2}\mu_y(B)^{1/2},\qquad
|\mu_{x,y}|(K)\le\|x\|\|y\|.
\tag{19.2}
$$

**证明。** 所有线性关系可先对 $f(A)$ 的内积验证，再由连续函数积分表示的唯一性得到相应测度的等式；同理可得 $\overline{\mu_{x,y}}=\mu_{y,x}$。固定 $B$ 之后，对半正定形式应用 Cauchy–Schwarz：若 $\mu_y(B)>0$，在 $\mu_{x-\alpha y}(B)\ge0$ 中取使它最小的 $\alpha=\mu_{x,y}(B)/\mu_y(B)$；若 $\mu_y(B)=0$，利用 $\alpha$ 的任意性可知交叉项为零。将所得不等式在有限 Borel 分割上求和，再对两列 $\sqrt{\mu_x(B)}$、$\sqrt{\mu_y(B)}$ 用通常的 Cauchy–Schwarz，得总变差界。

## 19.2　有界 Borel 函数仍可以相乘再代入

**定理 19.2（有界 Borel 函数演算）。** 对有界 Borel 函数 $g:K\to\mathbb C$，存在唯一有界算子 $T_g$ 满足
$$
\langle T_gx,y\rangle=\int_K g\,d\mu_{x,y}.
\tag{19.3}
$$
这延拓连续函数演算，并保持线性、单位元、乘积及共轭：
$$
T_1=I,\qquad T_gT_h=T_{gh},\qquad T_g^*=T_{\bar g},
\qquad \|T_g\|\le\sup_K|g|.
\tag{19.4}
$$

**证明。** (19.2) 使 (19.3) 右侧成为有界的半双线性形式，模不超过 $\sup_K|g|\,\|x\|\|y\|$；固定 $x$，右侧关于 $y$ 共轭线性，故先取其共轭再用[Hilbert 空间表示定理](06_riesz_representation_for_hilbert_spaces.md)，得唯一 $T_gx$ 及 $\|T_gx\|\le\sup_K|g|\,\|x\|$；表示的唯一性和第一变量的线性保证 $x\mapsto T_gx$ 线性。线性、单位元及原有连续函数演算都可由配对读数直接核对；共轭测度的关系给出伴随公式。

以下证明演算的乘法性。若 $f\in C(K)$，先对所有 $p\in C(K)$ 测试：
$$
\int p\,d\mu_{f(A)x,y}
=\langle p(A)f(A)x,y\rangle
=\int pf\,d\mu_{x,y}.
$$
所以 $\mu_{f(A)x,y}=f\mu_{x,y}$，进而 $T_g f(A)=T_{gf}$；取伴随还得 $f(A)T_g=T_{fg}$。再对连续函数利用此恒等式，得到
$$
\int f\,d\mu_{T_gx,y}=\int fg\,d\mu_{x,y}\quad(f\in C(K)).
$$
由同一个唯一性原理知 $\mu_{T_gx,y}=g\mu_{x,y}$。对此测度等式两边关于任意有界 Borel 函数 $h$ 积分，得 $T_hT_g=T_{hg}$。该论证不需要以连续函数一致逼近一般 Borel 函数。

特别地，由 (19.4) 得
$$
\|T_gx\|^2=\int_K|g|^2\,d\mu_x.
\tag{19.5}
$$
因此若 $(g_n)$ 一致有界且逐点趋于 $g$，由支配收敛，$\|(T_{g_n}-T_g)x\|\to0$ 对每个固定 $x$ 成立，即 $T_{g_n}$ 强收敛到 $T_g$。这不一定是算子范数收敛。

## 19.3　集合的指标函数就是频带投影

令 $E(B)=T_{\mathbf1_B}$，$B\subseteq K$ 为 Borel 集。对实轴上的任意 Borel 集 $B$，亦约定 $E(B)=E(B\cap K)$。由 (19.4)，$E(B)^*=E(B)=E(B)^2$，所以是正交投影。又 $E(K)=I$，$E(B)E(C)=E(B\cap C)$。对两两不交的 $(B_j)$，部分和 $\sum_{j=1}^n\mathbf1_{B_j}$ 一致有界并逐点收敛到 $\mathbf1_{\bigcup_jB_j}$，所以
$$
E\Big(\bigcup_jB_j\Big)x=\sum_j E(B_j)x\qquad (x\in H).
\tag{19.6}
$$
这就是投影值测度的可数可加性，式中的级数按向量范数收敛。记号 $\int g\,dE$ 表示 $T_g$，其矩阵元由 (19.3) 确定。特别地 $A=\int_K t\,dE(t)$。

**命题 19.3（单点谱投影与特征空间）。** 对实数 $\lambda$，将 $E(\{\lambda\})$ 理解为 $E(K\cap\{\lambda\})$。其值域为 $\ker(A-\lambda I)$。

**证明。** 令 $g(t)=t-\lambda$，由 (19.5) 得
$$
\|(A-\lambda I)x\|^2=\int_K|t-\lambda|^2\,d\mu_x(t).
$$
右端为零当且仅当 $\mu_x$ 集中于 $K\cap\{\lambda\}$，因为非负被积函数在其他区域严格为正。这个条件等价于 $\|(I-E(\{\lambda\}))x\|=0$，此由 (19.5) 应用于补集的示性函数即得。谱点不一定对应非零单点谱投影。

例如，对 $A=M_t$ 作用在 $L^2([0,1])$，连续演算就是乘以 $f(t)$；由 (19.1) 的唯一性，$\mu_x(B)=\int_B |x(t)|^2\,dt$，再由极化知 $\mu_{x,y}(B)=\int_B x(t)\overline{y(t)}\,dt$，代入 (19.3) 即得 $E(B)$ 是乘以 $\mathbf1_B$。取 $a\in(0,1)$，$g_n(t)=\min\{1,n(a-t)_+\}$，这里 $s_+=\max\{s,0\}$。其算子强收敛到 $E([0,a))$，但差的算子范数对每个 $n$ 都是 $1$：在 $a$ 左侧有正测度的任意窄区间内，差的模能任意接近 $1$，把单位向量局部放在这样的区间便能检测到这点。[下一章](20_cyclic_spectral_representation_and_unbounded_multipliers.md)说明为何这不只是一个乘法算子的例子：任意有界自伴算子都能正交拆成这样的模型。

## 习题

<div data-mb-exercise="ch19-ex01">

**习题 19.1。** 在 $\mathbb C^4$ 上取 $A=\operatorname{diag}(-2,0,0,3)$，$x=(1,2,i,3)$，$y=(2,1,i,-1)$。求 $\mu_x,\mu_{x,y}$ 和 $E((-1,3])x$。

</div>

<div data-mb-exercise="ch19-ex02">

**习题 19.2。** 对 $A=M_t$ 在 $L^2([0,1])$ 上的模型，取 $x(t)=1+t$。求 $\|E([1/3,2/3])x\|^2$，并求 $\|E([0,1/3))x+E((2/3,1])x\|^2$。

</div>

<div data-mb-exercise="ch19-ex03">

**习题 19.3。** 设 $B_n$ 是递减的 Borel 集列，$B=\bigcap_n B_n$。证明 $E(B_n)$ 强收敛到 $E(B)$。在本章的乘法算子模型中构造一例，使 $\|E(B_n)-E(B)\|=1$ 对每个 $n$ 都成立。

</div>

<div data-mb-exercise="ch19-ex04">

**习题 19.4。** 对 $s\in\mathbb R$、$\delta>0$，证明
$$
\|E(\{t:|t-s|\ge\delta\})x\|\le\delta^{-1}\|(A-sI)x\|.
$$
构造一个一维例子使等号成立，解释为什么不能统一地把右边系数改小。

</div>

<div data-mb-exercise="ch19-ex05">

**习题 19.5。** 若 $\lambda\in K$，证明对任意 $\varepsilon>0$，$K\cap(\lambda-\varepsilon,\lambda+\varepsilon)$ 的谱投影均非零，并据此选出单位向量 $x_\varepsilon$ 满足 $\|(A-\lambda I)x_\varepsilon\|\le\varepsilon$。说明这不要求 $\lambda$ 是特征值。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
