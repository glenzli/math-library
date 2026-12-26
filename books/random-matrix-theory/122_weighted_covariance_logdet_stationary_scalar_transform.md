# 第一百二十二章　可分离协方差的对数行列式：从双标量方程得到驻点公式

前两章的耦合负轴预解式确定了可分离协方差的整体谱。实际应用还常需要对数行列式，它把所有特征值共同压缩为一个标量，例如度量正则化后的体积变化。弱谱收敛本身不能直接用于无界的对数测试函数；另一方面，若只通过预解式积分获得对数行列式，可能需要在许多参数处重复求解耦合方程。本章严格处理第一项问题，并从后者推导一个在每个固定正则参数只需解一次标量对的公式。

## 122.1　一阶矩控制保证对数谱积分收敛

沿用第一百二十一章的模型：$S_n=\sum_j b_{j,n} y_jy_j^*$，其中 $y_j=A_p^{1/2}\xi_j/\sqrt n$，$p/n\to\gamma>0$，两侧总体矩阵与样本权重统一有界，条目独立、均值零、二阶绝对矩一、四阶绝对矩统一有界。令 $\nu$ 为该样本谱几乎必然弱极限，并定义
$$
\mathcal I_n(s)=\frac1p\log\det(I+S_n/s),\qquad
\mathcal I(s)=\int\log(1+x/s)\,d\nu(x)\quad(s>0).
\tag{122.1}
$$
$I+S_n/s$ 正定，所以行列式严格正，无需选择复对数分支；零样本根仅贡献 $\log1=0$。

**引理 122.1（实际样本一阶矩强收敛）。** 写 $a_1=\int a\,dH_A(a)$、$b_1=\int b\,dH_B(b)$。则
$$
\operatorname{tr}_p S_n\longrightarrow a_1 b_1
\quad\text{几乎必然}.
\tag{122.2}
$$

**证明。** 因
$$
\operatorname{tr}_p S_n=\frac1{pn}\sum_{j=1}^n b_{j,n}\xi_j^*A_p\xi_j,
$$
利用列二阶矩为单位阵，期望为 $\operatorname{tr}_pA_p\cdot (n^{-1}\sum_j b_{j,n})$，趋于 $a_1b_1$。不同列独立，因此由 (114.1) 的四阶二次型估计，
$$
\operatorname{Var}(\operatorname{tr}_p S_n)
\le\frac1{p^2n^2}\sum_{j=1}^n b_{j,n}^2 C_K\|A_p\|_{\mathrm F}^2
\le \frac{C_K M_A^2 M_B^2}{pn}.
$$
$p/n\to\gamma>0$，所以这个方差序列可对 $n$ 求和。Chebyshev 不等式与 Borel–Cantelli 给实际迹和期望的差几乎必然趋零，即得到 (122.2)。不同尺寸的随机矩阵不需要相互独立。证毕。

**定理 122.2（对数行列式的几乎必然极限）。** 对任意固定 $s>0$，$\mathcal I_n(s)\to\mathcal I(s)$ 几乎必然。

**证明。** 对任意 $R>0$，连续函数 $x\mapsto \min(\log(1+x/s),\log(1+R/s))$ 在非负轴上有界，可由弱谱收敛推知其经验积分趋于极限积分。剩余的非负误差不超过
$$
\int_{x>R}\log(1+x/s)\,d\nu_n(x)
\le\left(\sup_{x>R}\frac{\log(1+x/s)}x\right)\operatorname{tr}_p S_n.
$$
括号内的上确界在 $R\to\infty$ 时趋零（对数增长次线性）；引理 122.1 保证右侧的迹沿该概率一事件最终一致有界。极限测度因为与上一章的高斯整体谱相同而紧支撑，也可用相同截断。先固定 $R$ 令 $n\to\infty$，再令 $R\to\infty$，得到所需极限。证毕。

本证明除了弱分布收敛，还使用了一阶矩的独立浓缩；若不给出任何尾部矩控制，极少数巨大特征值也能对经验对数行列式贡献不可忽略的常数。

## 122.2　耦合标量与对数变换的导数

沿用 (121.3) 的唯一非负耦合解 $(d_s,c_s)$：
$$
d_s=\gamma\int\frac{a}{s+a c_s}dH_A(a),\qquad
c_s=\int\frac{b}{1+b d_s}dH_B(b).
\tag{122.3}
$$
上一章的负轴变换公式为 $m_\nu(-s)=\int(s+a c_s)^{-1}dH_A(a)$。因此可直接获得 $\mathcal I(s)$ 的导数。

**命题 122.3（参数导数及归一化条件）。** 对 $s>0$，
$$
\mathcal I'(s)=m_\nu(-s)-\frac1s=-\frac{c_s d_s}{\gamma s},\qquad
\lim_{s\to\infty}\mathcal I(s)=0.
\tag{122.4}
$$

**证明。** 对 $\log(1+x/s)=\log(s+x)-\log s$ 求导，得到 $(s+x)^{-1}-s^{-1}$。在固定正 $s$ 的小邻域内导数统一有界，因此可以对积分求导。由 (122.3) 得 $1-sm_\nu(-s)=c_s d_s/\gamma$，代入即得第一式。又 $0\le\log(1+x/s)\le x/s$，极限谱一阶矩为 $a_1b_1$，所以 $\mathcal I(s)\le a_1b_1/s\to0$。证毕。

这是一个可计算的积分表示：$\mathcal I(s)=\int_s^\infty c_t d_t/(\gamma t)\,dt$。但在应用中每个 $t$ 都重新求方程代价较大，下面的驻点恒等式正可以消去这一步。

## 122.3　一次耦合求解的驻点公式

**定理 122.4（对数谱变换的标量表达）。** 对 $s>0$，
$$
\mathcal I(s)=
\int\log(1+a c_s/s)\,dH_A(a)+
\frac1\gamma\int\log(1+b d_s)\,dH_B(b)
-\frac{c_s d_s}{\gamma}.
\tag{122.5}
$$
两个积分只需在总体谱上取值。特别地，两个总体尺度改变时，不必直接求整体谱密度。

**证明。** 若任一总体测度为 $\delta_0$，样本谱为 $\delta_0$；按定理 121.3 的退化耦合解，右边也为零。以下设两者均有正非零质量，则 $d_s,c_s>0$。首先说明它们关于 $s>0$ 可微。把 (122.3) 写成两个方程，记
$$
P_s=\gamma\int\frac{a^2}{(s+a c_s)^2}dH_A(a),\qquad
Q_s=\int\frac{b^2}{(1+b d_s)^2}dH_B(b).
$$
定理 121.3 的唯一性证明中已建立 $P_sQ_s<1$。两方程写成左侧减右侧，其关于 $(d,c)$ 的 Jacobian 为
$$
\begin{pmatrix}1&P_s\\Q_s&1\end{pmatrix}
$$
行列式 $1-P_sQ_s>0$，故由隐函数定理和解唯一性知 $d_s,c_s$ 在正轴均可微。

定义三变量实函数
$$
F(s,d,c)=\int\log(1+a c/s)dH_A(a)
+\gamma^{-1}\int\log(1+b d)dH_B(b)-\gamma^{-1}cd.
$$
对 $d,c$ 求偏导（两总体支撑紧，分母在正域有统一界），
$$
\partial_d F=\frac1\gamma\left(\int\frac{b}{1+b d}dH_B-c\right),\qquad
\partial_c F=\int\frac{a}{s+a c}dH_A-d/\gamma .
$$
故在 $(d_s,c_s)$ 处两偏导同时为零，原因正是 (122.3)。沿解曲线求导时这两个链式贡献消失，得到
$$
\frac{d}{ds}F(s,d_s,c_s)=
\partial_s F(s,d_s,c_s)=
\int\left(\frac1{s+a c_s}-\frac1s\right)dH_A
=m_\nu(-s)-1/s .
$$
右边与 (122.4) 完全一致。再看无穷远：$0\le c_s\le b_1$、$0\le d_s\le\gamma a_1/s$，故两个对数积分分别不超过 $a_1 b_1/s$ 与 $\gamma^{-1}b_1 d_s$，乘积项也趋零。因此 $F(s,d_s,c_s)\to0$，和 $\mathcal I(s)$ 具有相同边界值。这证明二者在 $(0,\infty)$ 上恒等，得到 (122.5)。证毕。

需要注意这组耦合解对应驻点而不一定是联合极小点：$F$ 对 $(d,c)$ 的 Hessian 在解处为
$$
-\frac1\gamma\begin{pmatrix}Q_s&1\\1&P_s\end{pmatrix},
$$
行列式是 $(P_sQ_s-1)/\gamma^2<0$，故为鞍点。计算时应该求唯一的耦合正解，而不是误把联合最小化当成等价算法。

## 122.4　两个边界情形的核对

当 $H_A=\delta_a,H_B=\delta_b$ 且 $a,b>0$ 时，整个样本谱是 $ab$ 倍 MP 参数 $\gamma$ 的测度。耦合正方程变为 $d_s=\gamma a/(s+a c_s)$、$c_s=b/(1+b d_s)$，公式 (122.5) 则由两项普通对数加上一个乘积校正组成。对于大 $s$，由于极限谱紧支撑，Taylor 展开可写作
$$
\mathcal I(s)=\frac{m_1(\nu)}s-\frac{m_2(\nu)}{2s^2}+O(s^{-3})
=\frac{a_1b_1}s-\frac{a_2 b_1^2+\gamma a_1^2 b_2}{2s^2}+O(s^{-3}).
$$
第一百二十章已经独立由自由乘积确定这些矩，所以这个展开是解耦合标量时的一个有用核对。反过来当 $s$ 很小时，对数变换的发散受零原子和近零谱控制，下一章将计算这时的精确主项。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十二章)

<div data-mb-exercise="ch122-ex01">

**习题 122.1。** 对任意两个紧支撑总体谱，从 (122.3) 证明 $s\to\infty$ 时 $c_s\to b_1$，$s d_s\to\gamma a_1$，并据此核对 (122.4) 的导数主项。

</div>

<div data-mb-exercise="ch122-ex02">

**习题 122.2。** 取 $H_A=H_B=\delta_1$、$\gamma=s=1$。使用习题 121.1 的耦合根计算 $\mathcal I(1)$，并将结果写成含黄金比 $\phi=(1+\sqrt5)/2$ 的表达式。

</div>

<div data-mb-exercise="ch122-ex03">

**习题 122.3。** 对任意固定 $s>0$，证明 $\mathcal I(s)$ 非增且凸，并指出什么时候严格递减且严格凸。利用其积分表达式即可，无需对耦合标量作二次求导。

</div>

<div data-mb-exercise="ch122-ex04">

**习题 122.4。** 固定 $s$，验证 (122.5) 右侧的未代入函数 $F(s,d,c)$ 在耦合解处的 Hessian 行列式；说明该驻点不是通常意义上的联合最小点。

</div>

<div data-mb-exercise="ch122-ex05">

**习题 122.5。** 设 $H_A=\delta_2,H_B=\delta_3,\gamma=1/2$。写出大 $s$ 时 $\mathcal I(s)$ 的前两个非零项，并通过直接缩放 MP 的一、二阶矩核对。

</div>
