# 第三十一章　立方体上的扩散谱怎样解释单坐标差分、方差和随机翻转后的相关性

前两章使用有限图的熵与能量不等式，证明均匀 Boolean 立方体的超收缩及低次数多项式范数界。本章换一个角度研究同一半群：对给定函数，每个坐标的独立变化贡献了多少平方差？若随机翻转若干坐标，函数的前后读数又有多大的相关性？Walsh 正交展开使这些问题有精确的层次分解，并将总方差表达成低维坐标差分经过噪声算子的积分。后一个恒等式将在下一章连接超收缩与坐标影响量的对数级下界。

## 31.1　坐标差分是一个正交投影

令 $X=(X_1,\ldots,X_m)$ 在 $\{-1,1\}^m$ 上均匀分布，所有范数与内积均由此概率测度定义。记 $x^{(i)}$ 为将 $x$ 第 $i$ 个坐标符号翻转后的向量。对实函数 $f$，定义坐标反对称投影
$$
 D_i f(x)=\tfrac12[f(x)-f(x^{(i)})].
 \tag{31.1}
$$
翻转算子 $U_i f(x)=f(x^{(i)})$ 保持均匀测度，故其在 $L^2$ 上自伴、平方为恒等式；于是 $D_i=(I-U_i)/2$ 为正交投影。其像恰为在第 $i$ 个坐标翻转时改变符号的函数空间。记 $E_i=I-D_i$，则
$$
 E_i f(x)=\tfrac12[f(x)+f(x^{(i)})],
$$
它对应对第 $i$ 坐标作条件平均，结果不依赖该坐标。

沿用第三十章的 Walsh 正交基 $\chi_S(x)=\prod_{j\in S}x_j$（$S=\varnothing$ 时为一），展开
$$
 f=\sum_{S\subseteq[m]}\widehat f(S)\chi_S,\qquad
 \widehat f(S)=\mathbb E[f(X)\chi_S(X)].
$$
由翻转操作，
$$
 D_i\chi_S=\begin{cases}\chi_S,&i\in S,\\0,&i\notin S,\end{cases}
 \quad E_i\chi_S=\begin{cases}0,&i\in S,\\\chi_S,&i\notin S.
                     \end{cases}
$$
因此 Parseval 恒等式给
$$
 \|D_if\|_2^2=\sum_{S\ni i}\widehat f(S)^2,\qquad
 \sum_i\|D_if\|_2^2=\sum_{S\ne\varnothing}|S|\widehat f(S)^2.
 \tag{31.2}
$$

若 $f$ 仅取 $-1,1$ 两值，称第 $i$ 坐标影响量为
$$
 I_i(f)=\mathbb P(f(X)\ne f(X^{(i)})).
 \tag{31.3}
$$
在这类函数中，平方差 $|D_if|^2$ 在翻转改变值时为一，不改变时为零，所以 $I_i(f)=\|D_if\|_2^2=\|D_if\|_1$。总影响记为 $I(f)=\sum_i I_i(f)$，由 (31.2) 等于 Fourier 系数平方的次数加权和。对一般实函数可以研究 $\|D_if\|_2^2$，但它不再是概率意义的影响量。

## 31.2　Poincaré 方差不等式及其精确取等

方差的 Parseval 表达为
$$
 \operatorname{Var}(f)=\sum_{S\ne\varnothing}\widehat f(S)^2 .
$$

**命题 31.1（立方体方差与坐标差分）。** 对任何实函数，
$$
 \operatorname{Var}(f)\le\sum_{i=1}^m\|D_if\|_2^2 .
 \tag{31.4}
$$
等号当且仅当 $\widehat f(S)=0$ 对所有 $|S|\ge2$ 成立，即 $f$ 为常数加一次 Walsh 多项式。

**证明。** 由 (31.2) 将两侧相减，得到
$$
 \sum_i\|D_if\|_2^2-\operatorname{Var}(f)
    =\sum_{|S|\ge2}(|S|-1)\widehat f(S)^2\ge0.
$$
每个高阶项非负且乘子严格正，故取等条件正如所述。证毕。

例如 $f=x_1$ 方差为一、只有第一个坐标影响量为一，取等；若 $f=x_1x_2$，方差为一、总影响二，严格不等。这个差别正反映在 Fourier 质量处于一次还是二次层。

当每个坐标翻转率为 $r>0$，第三十章的生成元可改写为 $L=-2r\sum_iD_i$，故 Dirichlet 能量为 $-\langle f,Lf\rangle=2r\sum_i\|D_if\|_2^2$。因此 (31.4) 对应立方体正生成元谱隙 $2r$。这里直接由展开得到常数锐性，而非仅引用一个抽象 Poincaré 常数。

## 31.3　噪声算子与相关性的精确谱表达

对 $0\le\rho\le1$，定义从固定 $x$ 得到随机 $Y$：各坐标独立，令 $Y_i=x_i$ 的概率为 $(1+\rho)/2$、$Y_i=-x_i$ 的概率为 $(1-\rho)/2$。定义
$$
 T_\rho f(x)=\mathbb E[f(Y)\mid X=x].
 \tag{31.5}
$$
均匀 $X$ 时 $Y$ 也均匀；同时 $\mathbb E[\chi_S(Y)\mid X=x]=\rho^{|S|}\chi_S(x)$。所以
$$
 T_\rho f=\sum_S\rho^{|S|}\widehat f(S)\chi_S .
 \tag{31.6}
$$
当 $\rho=0$，按约定 $\rho^{|\varnothing|}=1$，其他项为零；当 $\rho=1$，$T_\rho$ 为恒等。与第三十章的半群比较，$\rho=e^{-2rt}$，因为 $L\chi_S=-2r|S|\chi_S$，所以 $T_\rho=P_t$。

**定理 31.2（噪声协方差公式）。** 对上述耦合及任何实函数 $f$，
$$
 \operatorname{Cov}(f(X),f(Y))
 =\sum_{S\ne\varnothing}\rho^{|S|}\widehat f(S)^2 .
 \tag{31.7}
$$
若 $f$ 仅取 $\pm1$，其随机翻转后的变值概率（noise sensitivity）满足
$$
 \operatorname{NS}_\rho(f):=\mathbb P(f(X)\ne f(Y))
 =\tfrac12\sum_{S\ne\varnothing}(1-\rho^{|S|})
                                    \widehat f(S)^2 .
 \tag{31.8}
$$
特别地，
$$
 0\le \operatorname{NS}_\rho(f)\le
                 \tfrac{1-\rho}{2}I(f),\qquad
 \lim_{\rho\uparrow1}\frac{\operatorname{NS}_\rho(f)}{1-\rho}
                     =\frac{I(f)}2 .
 \tag{31.9}
$$

**证明。** 条件期望与正交展开给 $\mathbb E[f(X)f(Y)]=\langle f,T_\rho f\rangle=\sum_S\rho^{|S|}\widehat f(S)^2$；减去两个均值的乘积 $\widehat f(\varnothing)^2$ 即得 (31.7)。对于 $\pm1$ 值函数，乘积等于一减去二倍的不等值指示函数，而 $\sum_S\widehat f(S)^2=\mathbb E f^2=1$，故 (31.8) 成立。最后对 $k\ge1$，有
$1-\rho^k=(1-\rho)(1+\rho+\cdots+\rho^{k-1})\le k(1-\rho)$，而且除以 $1-\rho$ 在 $\rho\uparrow1$ 时趋 $k$。代入有限求和并利用 (31.2)，即得 (31.9)。证毕。

这是对所有坐标独立轻微扰动的初阶响应。注意一次翻转概率是 $(1-\rho)/2$，所以总影响出现在变值概率的系数中时含有因子一半。若改变噪声参数定义，系数也会随之改变。

例如平衡的单坐标函数 $f=x_1$，变值概率恰为 $(1-\rho)/2$；对所有坐标的乘积 $f=\chi_{[m]}$，变值概率为 $(1-\rho^m)/2$。二者方差相同，但噪声响应在高维时可以显著不同。

## 31.4　把坐标差分变成少一个坐标的函数

由于 $D_i f$ 翻转第 $i$ 坐标时变号，存在唯一不依赖 $x_i$ 的函数 $g_i$ 使
$$
 D_i f(x)=x_i g_i(x_{\ne i}),\qquad
 g_i(x_{\ne i})=\tfrac12[f(x_i=1,x_{\ne i})-f(x_i=-1,x_{\ne i})].
 \tag{31.10}
$$
在剩余 $m-1$ 个坐标的均匀乘积测度下，对任意 $1\le p<\infty$，有
$\|g_i\|_p=\|D_i f\|_p$，因为乘 $x_i$ 不改绝对值。Walsh 展开也直接给
$$
 g_i=\sum_{S\ni i}\widehat f(S)\chi_{S\setminus\{i\}} .
 \tag{31.11}
$$
记 $T_\rho^{(-i)}$ 为只在其他坐标上使用 (31.5) 的噪声算子。当 $m=1$ 时，空坐标空间只有一个点，噪声算子为恒等。由 (31.6)、(31.11)，
$$
 T_\rho D_i f=\rho x_i T_\rho^{(-i)}g_i,
 \qquad \|T_\rho D_i f\|_2
                   =\rho\|T_\rho^{(-i)}g_i\|_2 .
 \tag{31.12}
$$

这里出现的额外 $\rho$ 正来自被差分的那个坐标。它允许我们把原空间上的半群积分转成剩余坐标空间上的无奇异积分，正是下一章调用超收缩的重要技术步骤。

## 31.5　方差的精确噪声积分恒等式

**定理 31.3（方差的坐标噪声分解）。** 对任意实函数 $f$，
$$
 \operatorname{Var}(f)=
          \sum_{i=1}^m\int_0^1
                      \|T_{\sqrt s}^{(-i)}g_i\|_2^2\,ds .
 \tag{31.13}
$$
也可等价写为 $\operatorname{Var}(f)=2\sum_i\int_0^1\|T_\rho D_i f\|_2^2\,d\rho/\rho$，其中零端按 (31.12) 可积。

**证明。** 由 (31.11) 和剩余坐标的 Parseval 恒等式，
$$
 \|T_{\sqrt s}^{(-i)}g_i\|_2^2
      =\sum_{S\ni i}s^{|S|-1}\widehat f(S)^2.
$$
对 $s$ 从零到一积分，并对 $i$ 求和，任一非空 $S$ 一共出现 $|S|$ 次，而单次贡献为 $\widehat f(S)^2/|S|$；两者抵消，得到 $\sum_{S\ne\varnothing}\widehat f(S)^2=\operatorname{Var}(f)$。等价形式取 $s=\rho^2$ 并使用 (31.12) 即得。证毕。

简单地用 $L^2$ 收缩性对每个 $s$ 上界：
$\|T_{\sqrt s}^{(-i)}g_i\|_2^2\le\|g_i\|_2^2$，
就从 (31.13) 再次得到 (31.4)。但对低噪声参数，第三十章的超收缩可以用低于二的初始范数控制这个二范数；若坐标差分在很少的点上非零，这种改进尤其有意义。下一章将利用 (31.13) 严格导出比 (31.4) 更精细的对数级方差界。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　一阶与二阶差分。** 取 $m=2$、$f(x)=2x_1-x_1x_2$，写 $D_1f,D_2f$，计算 $\operatorname{Var}(f)$ 及 $\sum_i\|D_if\|_2^2$。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　乘积函数的影响。** 对 $f(x)=\prod_{j=1}^m x_j$，计算每个坐标影响量、总影响以及噪声变值概率。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　两个坐标的 AND 型函数。** 定义 $f=1$ 若 $x_1=x_2=1$，其他情况 $f=-1$。求其 Walsh 系数、方差及两个影响量。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　轻噪声首项。** 对上一题的函数，使用 (31.8) 写出 $\operatorname{NS}_\rho(f)$，并验证 (31.9) 的极限。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　噪声积分的逐项核对。** 对 $m=2$、$f=x_1+x_1x_2$，写两个 $g_i$，直接计算 (31.13) 右侧的两个积分，核对方差。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
