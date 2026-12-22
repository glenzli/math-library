# 第十一章　SU(2) 的类积分与不可约特征标

在圆群上只要按角度均匀积分，就能读出全部 Fourier 系数。在 $\operatorname{SU}(2)$ 中，每个共轭类也可以用一个角度标记，但把 Haar 测度压到这个角度时，权重不再均匀。角度两端几乎没有球面的横截面积，正好出现一个 $\sin^2\theta$。这个因子抵消特征标公式的分母，使不可约特征标的正交与完备性化为通常的正弦级数，也给出一个不用预先知道最高权分类的证明。

## 11.1 共轭类由特征值的角度标记

**命题 11.1（共轭类与三维球面权重）。** 每个 $g\in\operatorname{SU}(2)$ 均在 $\operatorname{SU}(2)$ 内共轭于唯一的
$$
t_\theta=\operatorname{diag}(e^{i\theta},e^{-i\theta}),\qquad 0\le\theta\le\pi.
$$
对可积类函数 $F$（在共轭下不变）有
$$
\int_{\operatorname{SU}(2)}F(g)\,\mathrm d\mu(g)=\frac{2}{\pi}\int_0^\pi
F(t_\theta)\sin^2\theta\,\mathrm d\theta.
\tag{11.1}
$$

**证明。** 酉矩阵可以酉对角化，行列式一使两个特征值互为倒数，取 $\theta$ 在 $[0,\pi]$ 就可确定无序特征值组。将酉对角化矩阵乘上一个模长为一的标量使行列式成为一，并不改变共轭结果。因此共轭是在 $\operatorname{SU}(2)$ 内完成。由 $\operatorname{tr} g=2\cos\theta$ 可唯一读出 $\theta$。

参考第七章，把 $g$ 写成
$$
g=\begin{pmatrix}a&b\\-\overline b&\overline a\end{pmatrix},\qquad
|a|^2+|b|^2=1.
$$
四个实坐标给出单位三维球面 $S^3\subset\mathbb R^4$。左、右乘单位四元数都在 $\mathbb R^4$ 上线性且保持范数，因此球面体积在二者下不变，归一化后就是 Haar 测度。迹为 $2\operatorname{Re}a$，故将四维坐标写成 $(\cos\theta,\sin\theta\,\omega)$，其中 $\omega\in S^2$。$0<\theta<\pi$ 时，沿 $\theta$ 的参数导数长度为一，且与球面方向正交；后两维的长度各缩放 $\sin\theta$，所以体积因子是 $\sin^2\theta\,\mathrm d\theta\,\mathrm dS(\omega)$。端点是两个零测点。类函数在固定 $\theta$ 的截面上为常数，归一化时 $\int_0^\pi\sin^2\theta\,\mathrm d\theta=\pi/2$，得到 (11.1)。

## 11.2 从对称张量读出特征标

令 $V_n=\operatorname{Sym}^n(\mathbb C^2)$，$n\ge0$，视为 $(\mathbb C^2)^{\otimes n}$ 的对称张量子空间，$n=0$ 时是平凡表示。$\rho_n(g)$ 是自然作用 $g^{\otimes n}$ 的限制；张量积内积使它酉。若 $e_+,e_-$ 分别为对角元 $e^{i\theta},e^{-i\theta}$ 的标准方向，则包含 $j$ 个 $e_-$ 与 $n-j$ 个 $e_+$ 的对称张量提供一根基向量。固定 $j$ 时，置换不变性迫使同一多重集合的各个张量基元系数相等，因而这样的基恰有 $n+1$ 根。它们在 $t_\theta$ 下的特征值为 $e^{i(n-2j)\theta}$。因此特征标为
$$
\chi_n(t_\theta)=\sum_{j=0}^n e^{i(n-2j)\theta}
=\frac{\sin((n+1)\theta)}{\sin\theta}\qquad(0<\theta<\pi).
\tag{11.2}
$$
有限和的推导只需乘 $e^{i\theta}-e^{-i\theta}$ 后相邻项抵消。在两个端点，有限和分别给 $n+1$ 和 $(-1)^n(n+1)$。

**定理 11.2（SU(2) 的不可约列表）。** 上述 $V_n$ 两两不同构且都不可约；任何连续有限维复不可约 $\operatorname{SU}(2)$ 表示都同构于其中唯一一个。

**证明。** 将 (11.2) 代入 (11.1)，两份特征标的内积为
$$
\frac2\pi\int_0^\pi \sin((n+1)\theta)\sin((m+1)\theta)\,\mathrm d\theta
=\mathbf1_{\{n=m\}},
\tag{11.3}
$$
由积化和差公式可直接验证最后一步。第九章的完全可约性与特征标正交性说明，对任一有限维表示，其特征标平方范数等于各不可约重数平方的和。因此范数为一的 $V_n$ 只含一个不可约因子，且重数为一；(11.3) 也排除了同构重复。

考虑角度上的加权空间 $L^2([0,\pi],(2/\pi)\sin^2\theta\,\mathrm d\theta)$。把类函数写成角度函数，再乘 $\sin\theta$，给出到 $L^2((0,\pi),(2/\pi)\,\mathrm d\theta)$ 的等距同构：两边范数按权重恰相同；逆在开区间除以 $\sin\theta$，端点值不影响相应平方积分。由通常的 Fourier 完备性，正整数频率的正弦在后一空间是正交归一基；可将函数奇延拓到 $(-\pi,\pi)$，若与全部正弦正交，则奇性还使常数和余弦系数为零，所以奇延拓本身为零。于是 $\chi_n$ 在加权空间完备。若还有不与任何 $V_n$ 同构的不可约表示，其特征标由 Schur 正交与所有 $\chi_n$ 正交，因此在加权空间范数为零，与该特征标范数为一矛盾。

**推论 11.3（类函数的展开与迹的读数）。** 设 $\mathcal F$ 是按 (11.1) 平方可积的类函数，则
$$
\mathcal F=\sum_{n=0}^\infty b_n\chi_n\quad (L^2),\qquad
b_n=\frac2\pi\int_0^\pi \mathcal F(t_\theta)\sin\theta\sin((n+1)\theta)\,\mathrm d\theta .
$$
在不可约块 $\rho_n$ 中，第十章的矩阵读数为 $\widehat{\mathcal F}(\rho_n)=\dfrac{b_n}{n+1}I_{n+1}$。

**证明。** 前式是定理 11.2 证明中得到的加权正交展开，积分式由 (11.1) 和 (11.2) 得出。$\mathcal F$ 在共轭下不变，故 Fourier 矩阵与所有 $\rho_n(a)$ 交换：将 $x$ 换为 $a^{-1}xa$ 就得到这一点。Schur 引理使其成为标量矩阵；对矩阵读数取迹给 $\int\mathcal F\,\overline{\chi_n}\,\mathrm d\mu=b_n$，因此该标量为 $b_n/(n+1)$。

**例 11.4。** 令 $t=\operatorname{tr}g=2\cos\theta$。$V_0$、$V_1$、$V_2$ 的特征标分别是 $1,t,t^2-1$。因此 $t^2=1+\chi_2$，其 Haar 均值为 $1$，且 $\|t^2\|_2^2=2$。相反，若误用均匀角度 $\mathrm d\theta/\pi$，就会算出 $t^2$ 的均值为 $2$。这个差别是测度换元的结果，不是特征标归一化的任意选择。可对读 [Katz 与 Sarnak 关于紧群 Haar 测度和旋转群的论述](https://web.math.princeton.edu/~nmk/RMFEM.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 在 $\operatorname{SU}(2)$ 上令 $t(g)=\operatorname{tr}g$。求它在 Haar 测度的前四个原点矩 $\int t^j\,\mathrm d\mu$（$1\le j\le4$），分别说明奇数矩和偶数矩是怎样得到的。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 令 $t=2\cos\theta$，用正弦加法公式证明 $t\chi_n=\chi_{n+1}+\chi_{n-1}$（$n\ge1$）。求 $t^3$ 的特征标展开，以及第十章中它对应的全部非零 Fourier 矩阵。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 对 $m,n\ge0$，用 (11.2) 和一个望远镜和式证明
$$
V_m\otimes V_n\simeq\bigoplus_{j=0}^{\min(m,n)}V_{m+n-2j}.
$$
说明何处使用了全部不可约表示的列表和重数的唯一性。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 从 (11.1) 推出 $t=\operatorname{tr}g$ 的实值概率密度，并求 $\mu\{g:\operatorname{tr}g>1\}$ 的精确值。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 利用第七章的双覆盖 $\operatorname{SU}(2)\to\operatorname{SO}(3)$，证明 $V_n$ 恰在 $n$ 为偶数时下降为 $\operatorname{SO}(3)$ 的表示。证明连续有限维复不可约 $\operatorname{SO}(3)$ 表示已被这些下降表示全部枚举，最后写出 $V_2$ 在转角 $\varphi$ 的三维旋转处的特征标。

</div>
