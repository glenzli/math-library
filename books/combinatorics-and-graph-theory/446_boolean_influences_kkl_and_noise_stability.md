# 第四百四十六章　布尔函数的影响力、KKL 界与噪声稳定：一个二值决定能否平均分摊到所有坐标上？

许多离散组合问题可以编码为一个布尔函数：输入是一组二值坐标，输出也是一个二值结果。给某个输入坐标改变符号，有时会改变输出，有时完全没有影响，因此可以用均匀随机输入中的输出变化概率定义该坐标的影响力。若所有坐标的影响力都很小，我们自然希望知道函数是否可以具有很大的整体波动。单纯的方差与总影响力关系只能给出平均级别的约束；KKL 型定理表明，在一个显著非常数的布尔函数中，总有某个坐标的影响明显超过简单平均量。本章利用上一章的超收缩工具完整证明一组定量影响力界，并将其与噪声稳定性联系。

## 446.1 立方体上的 Fourier 系数与差分

取 $\Omega=\{-1,1\}^m$（$m\ge2$），均匀概率。函数 $f:\Omega\to\{-1,1\}$。记 $x^{(i)}$ 为翻转 $x$ 的第 $i$ 个坐标所得的新点，定义

$$
 D_i f(x)=\frac{f(x)-f(x^{(i)})}{2},\qquad
 I_i(f)=\Pr_x(f(x)\ne f(x^{(i)})).
$$

由于输出为 $\pm1$，$D_i f$ 的取值只能为 $0,1,-1$，因此 $\mathbb E(D_if)^2=I_i(f)$。称 $I_i$ 为第 $i$ 坐标的影响力，$I(f)=\sum_{i=1}^m I_i(f)$ 为总影响力。

记 $\chi_S(x)=\prod_{j\in S}x_j$，由 Fourier 展开，

$$
 f(x)=\sum_{S\subseteq[m]}\widehat f(S)\chi_S(x),
 \qquad \widehat f(S)=\mathbb E[f(x)\chi_S(x)].
$$

翻转第 $i$ 坐标时，含 $i$ 的字符变号，其余字符不变。所以

$$
 D_i f(x)=\sum_{S\ni i}\widehat f(S)\chi_S(x),\qquad
 I_i(f)=\sum_{S\ni i}\widehat f(S)^2.
$$

求和得到

$$
 I(f)=\sum_{S\subseteq[m]}|S|\widehat f(S)^2.
 \tag{446.1}
$$

另一方面，方差和 Parseval 恒等式给

$$
 \operatorname{Var}f=\sum_{S\ne\varnothing}\widehat f(S)^2,\qquad
 \sum_S\widehat f(S)^2=\mathbb Ef^2=1.
$$

由于非空集合的基数至少一，立即有 Poincaré 型关系 $\operatorname{Var}f\le I(f)$。这已经说明有限维布尔函数若所有影响力都为零就必须为常数，但仅能保证最大影响力至少 $\operatorname{Var}f/m$；将证明对大维数还必有对数因子增益。

## 446.2 超收缩控制每个坐标的低阶差分谱

使用第 445 章中的噪声算子 $T_\rho$，满足 $T_\rho\chi_S=\rho^{|S|}\chi_S$。取某个 $0<\rho<1$，对 $D_i f$ 应用式 (445.8)（取 $p=1+\rho^2,q=2$）：

$$
 \sum_{S\ni i}\rho^{2|S|}\widehat f(S)^2
 =\|T_\rho D_i f\|_2^2
 \le\|D_i f\|_{1+\rho^2}^2.
$$

非零的 $D_i f$ 绝对值为一，故 $\mathbb E|D_if|^{1+\rho^2}=I_i(f)$。因此

$$
 \sum_{S\ni i}\rho^{2|S|}\widehat f(S)^2
 \le I_i(f)^{\,2/(1+\rho^2)}.
 \tag{446.2}
$$

当影响力很小，右端比 $I_i$ 本身还小一个幂次。这种改进来自超收缩而非普通的 $L^2$ 收缩。选 $\rho=1/\sqrt3$，则 $1+\rho^2=4/3$，右端为 $I_i^{3/2}$。令 $\delta=\max_iI_i(f)$，对所有坐标求和，

$$
 \sum_{S\ne\varnothing}|S|3^{-|S|}\widehat f(S)^2
 \le\sum_iI_i^{3/2}\le\sqrt\delta\, I(f).
 \tag{446.3}
$$

这是连接最大影响力和整体 Fourier 层级的关键估计。

## 446.3 KKL 型总影响力下界

**定理。** 对非恒定布尔函数 $f$、$\delta=\max_iI_i(f)>0$，有

$$
 I(f)\ge\frac16\operatorname{Var}(f)\log(1/\delta).
 \tag{446.4}
$$

**证明。** 若 $\delta=1$，右端为零，结论平凡。以下设 $0<\delta<1$，写 $L=\log(1/\delta)>0$，任取非负整数 $k$。将非平凡 Fourier 质量按次数拆分。由式 (446.3)，对于 $1\le |S|\le k$，有 $|S|3^{-|S|}\ge3^{-k}$，因此

$$
 \sum_{1\le|S|\le k}\widehat f(S)^2
 \le3^k\sqrt\delta\, I(f).
$$

若 $k=0$，低阶和为空，式子仍然成立。另一方面，高阶部分由式 (446.1) 控制：

$$
 \sum_{|S|\ge k+1}\widehat f(S)^2
 \le\frac{I(f)}{k+1}.
$$

将两部分相加得

$$
 \operatorname{Var}f
 \le I(f)\left(3^k\sqrt\delta+\frac1{k+1}\right).
$$

选取 $k=\lfloor L/(4\log3)\rfloor\ge0$，则 $3^k\sqrt\delta\le e^{-L/4}$，且 $k+1>L/(4\log3)$。因为对 $L>0$ 有 $Le^{-L/4}\le4/e$（函数最大值在 $L=4$），从而

$$
 \operatorname{Var}f
 \le I(f)\frac{4/e+4\log3}{L}
 \le\frac{6I(f)}{L}.
$$

最后一个不等式用到 $4/e+4\log3\approx5.865<6$。移项即得式 (446.4)。证毕。

这里的常数是为了推导方便选取的普遍常数，并非最佳。重要之处在于：当所有单坐标影响力都很小，维持固定的方差所需的总影响力至少按 $\log(1/\delta)$ 增大。

**推论（KKL 最大影响力界）。** 对任意 $m\ge2$ 的布尔函数，

$$
 \boxed{\ \max_iI_i(f)\ge
 \frac{\operatorname{Var}(f)\log m}{12m}.\ }
 \tag{446.5}
$$

**证明。** 若 $f$ 常数，双方为零。否则记 $\delta>0$。若 $\delta\ge m^{-1/2}$，又 $\log m\le\sqrt m$（可由函数 $\sqrt x-\log x$ 在 $x>0$ 的最小值位于 4 验证）及 $\operatorname{Var}(f)\le1$，则 $\delta\ge\log m/m\ge\operatorname{Var}(f)\log m/(12m)$。

若 $\delta<m^{-1/2}$，由式 (446.4) 得

$$
 m\delta\ge I(f)\ge\frac16\operatorname{Var}(f)\log(1/\delta)
 \ge\frac1{12}\operatorname{Var}(f)\log m.
$$

除以 $m$ 即证。这个结果相较 Poincaré 关系提供的平均下界，多出一个随维数增长的 $\log m$ 因子（常数不追求最优）。

## 446.4 对称函数与全局影响力

如果布尔函数对所有坐标置换不变，则每个坐标具有相同影响力 $\delta$，总影响力为 $m\delta$。当方差不小且维数大时，式 (446.5) 保证总影响力至少为固定正倍数的 $\log m$。

例如奇数维多数函数，$f(x)=\operatorname{sign}(x_1+\cdots+x_m)$，其均值为零，方差一。翻转第 $i$ 位改变输出，当且仅当其余 $m-1$ 位的和为零，于是

$$
 I_i(f)=2^{-(m-1)}\binom{m-1}{(m-1)/2}.
$$

由中心二项系数的 Stirling 估计，该概率为 $\Theta(m^{-1/2})$，比 KKL 的普遍单点下界 $\Omega((\log m)/m)$ 更大。这里 KKL 并不声称多数函数恰达到最小可能最大影响力，只是限制每个平衡函数不可能把影响力均摊到 $O(1/m)$。

另一个例子是独裁函数 $f(x)=x_1$，仅第一个影响力为一，其余为零，总影响力一、方差一。奇偶函数 $f(x)=\prod_{i=1}^m x_i$ 每个坐标翻转都改变输出，全部影响力均为一，总影响力 $m$、方差一。它们都满足 KKL 界，但 Fourier 结构及噪声表现截然不同。

## 446.5 噪声稳定性与谱次数

给均匀 $X$，再根据第 445.5 节的噪声规则条件于 $X$ 生成 $Y$，保留参数为 $0\le\rho\le1$。定义噪声稳定性

$$
 \operatorname{Stab}_\rho(f)=\mathbb E[f(X)f(Y)]
 =\langle f,T_\rho f\rangle.
$$

字符的正交性与式 (445.6) 给

$$
 \operatorname{Stab}_\rho(f)
 =\sum_{S\subseteq[m]}\rho^{|S|}\widehat f(S)^2.
 \tag{446.6}
$$

对于布尔函数，$f(X)f(Y)=1$ 对应输出相同、$-1$ 对应输出不同，所以若定义噪声敏感性为 $\Pr(f(X)\ne f(Y))$，准确地有

$$
 \operatorname{NS}_\rho(f)
 =\frac{1-\operatorname{Stab}_\rho(f)}2
 =\frac12\sum_S(1-\rho^{|S|})\widehat f(S)^2.
 \tag{446.7}
$$

这里噪声参数是“保留并重采模型”中的 $\rho$；真正翻转一个坐标的概率为 $(1-\rho)/2$。因此用常见的翻转率 $\varepsilon$ 表示时，$\rho=1-2\varepsilon$。

对整数 $k\ge1$ 和 $\rho\in[0,1]$，由几何和恒等式 $1-\rho^k=(1-\rho)\sum_{j=0}^{k-1}\rho^j\le k(1-\rho)$，结合式 (446.1) 得

$$
 \operatorname{NS}_\rho(f)\le\frac{1-\rho}{2}I(f).
 \tag{446.8}
$$

而令 $\rho\uparrow1$，由于有限项求和，

$$
 \lim_{\rho\uparrow1}\frac{\operatorname{NS}_\rho(f)}{1-\rho}
 =\frac12 I(f).
 \tag{446.9}
$$

总影响力就是无穷小噪声下的敏感性斜率。对于独裁函数，式 (446.6) 给稳定性 $\rho$；对于奇偶函数，特征方向位于第 $m$ 层，稳定性为 $\rho^m$。因此即使二者方差均为一，固定正翻转率下高次数奇偶函数比低次数独裁函数更容易丧失原输出。这样，噪声算子的谱描述不仅测量当前函数波动有多大，还解释波动集中在哪一层，以及它在随机扰动下消失得有多快。

## 习题

<div data-mb-exercise="ch446-ex01">

在三维立方体上，定义 $f(x)=1$ 当至少两个坐标为 $+1$，否则 $f(x)=-1$。计算每个坐标影响力、总影响力和方差，核对 Poincaré 关系及式 (446.5) 的显式下界。

</div>

<div data-mb-exercise="ch446-ex02">

给 $f(x)=x_1x_2$（定义于 $m\ge2$ 的立方体）。求 Fourier 系数、各影响力、噪声稳定性与噪声敏感性；核对式 (446.8) 与式 (446.9)。

</div>

<div data-mb-exercise="ch446-ex03">

设某布尔函数有方差 $1/2$、最大影响力 $\delta=1/1024$。用式 (446.4) 求总影响力下界，并给维数 $m$ 的必要下界（使用 $I(f)\le m\delta$）。

</div>

<div data-mb-exercise="ch446-ex04">

在二维立方体上，定义 $f(x)=1$ 当且仅当 $x=(1,1)$，其余状态取 $-1$。计算全部四个 Fourier 系数、总影响力和准确的噪声稳定性表达式，验证它在 $\rho=0$ 和 $\rho=1$ 时的含义。

</div>

<div data-mb-exercise="ch446-ex05">

设布尔函数的 Fourier 次数至多 $k$。证明 $I(f)\le k\operatorname{Var}f$，并由式 (446.6) 给噪声稳定性的下界，写为均值与方差的表达式。说明这个下界在奇偶函数上为何达到等号。

</div>
