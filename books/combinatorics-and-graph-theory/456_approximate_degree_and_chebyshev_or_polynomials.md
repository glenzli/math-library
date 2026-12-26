# 第四百五十六章　近似多项式次数与 Chebyshev 型 OR 近似：为什么低次连续曲线能够逼近离散决定？

精确多线性次数要求多项式在立方体的每个顶点完全等于布尔输出，这是相当强的条件。如果容许每个顶点上有一个固定小误差，那么一个次数高的布尔函数可能存在次数明显较低的多项式近似。近似次数并不直接给出一个查询算法，但它是随机查询复杂度的一个重要代数下界，因为随机决策树的平均接受概率本身具有低次多项式表达。本章建立这一关系，利用敏感块上的对称化和经典多项式导数估计给出近似次数下界，并通过 Chebyshev 多项式构造 OR 函数的平方根级近似，展示代数近似和随机查询之间的真实差异。

## 456.1 一致近似次数

取布尔函数 $f:\{0,1\}^m\to\{0,1\}$。对 $0\le\varepsilon<1/2$，定义其近似次数为

$$
 \widetilde{\deg}_\varepsilon(f)
 =\min\{\deg p:p\text{ 为实多项式，且 }|p(x)-f(x)|\le\varepsilon
       \quad\text{对所有 }x\in\{0,1\}^m\}.
 \tag{456.1}
$$

这里要求对每个输入逐点成立，而不是只在某个输入分布下有小均方误差。因为在立方体上 $x_i^k=x_i$（$k\ge1$），所以可以把任意候选多项式化为多线性形式而不增大次数。精确次数是 $\varepsilon=0$ 的情形。给任意非常数布尔函数，$\varepsilon<1/2$ 时常数多项式无法同时近似输出零和输出一，因此 $\widetilde{\deg}_\varepsilon(f)\ge1$。

对于固定函数，随着误差容忍度增大，近似次数只会下降或保持。定义不要求候选多项式在立方体之外有界，甚至在立方体顶点也允许略小于零或略大于一；这一点对后面的 Chebyshev 构造十分重要。

## 456.2 随机决策树产生低次近似

给一棵确定性二叉决策树 $T$，深度为 $q$，叶标签为 0 或 1。对于输出 1 的某个叶，其根到叶的路径固定了一些输入坐标取值；将一次值为 1 的查询对应因子 $x_i$，一次值为 0 的查询对应因子 $1-x_i$。该路径的指标函数就是所有这些因子的乘积（对于同一坐标重复查询也可这样计算，矛盾分支贡献零）。

因此确定性树的输出等于对所有标签为 1 的叶路径指标求和，这给出次数至多 $q$ 的多项式。之所以可以直接求和，是由于每个确定输入恰沿一条路径到达一个叶，绝不重复计入。

随机查询算法是深度至多 $q$ 的确定性树的混合。取其输出的期望

$$
 p(x)=\mathbb E_T T(x)=\Pr_T(T(x)=1).
$$

由于树集合有限，概率加权求和仍得到次数至多 $q$ 的实多项式。如果对每个输入错误概率至多 $\varepsilon$，当 $f(x)=0$ 时 $p(x)\le\varepsilon$，当 $f(x)=1$ 时 $p(x)\ge1-\varepsilon$，且总有 $p(x)\in[0,1]$。因此 $|p(x)-f(x)|\le\varepsilon$，我们得

$$
 \boxed{\ \widetilde{\deg}_\varepsilon(f)\le R_\varepsilon(f).\ }
 \tag{456.2}
$$

这是从查询上界到多项式近似上界的单向推理。其逆否命题提供查询下界，但不能反过来宣称任意低次近似多项式都对应同成本的随机决策树。多项式可以利用任意实系数的抵消，其值并不总是某种合法且低成本的随机接受概率。

## 456.3 在敏感块上限制并对称化

取达到块敏感性 $\operatorname{bs}(f)=k$ 的某个输入 $x$，及 $k$ 个两两不交敏感块 $B_1,\ldots,B_k$。令辅助输入为 $y\in\{0,1\}^k$，当 $y_i=1$ 时翻转原输入中块 $B_i$ 的全部坐标。像第 454.4 节一样，通过将原多项式变量代入 $y_i$ 或 $1-y_i$（未分入块的坐标固定），再把输出必要时变为 $1-f$，得到限制函数 $F$ 满足 $F(0)=0,F(e_i)=1$。若原 $f$ 有次数 $d$ 的 $\varepsilon$-近似多项式，则 $F$ 有同样次数上界与逐点误差的多项式近似 $P(y)$。

现在按全部辅助坐标置换对称化该近似多项式。对权重 $t=\sum_i y_i$ 的均匀输入层，令 $p(t)$ 为 $P(y)$ 的该层平均值。本章上一方法已证明：对于多线性单项式 $\prod_{i\in S}y_i$，其层均值为 $\binom{t}{|S|}/\binom{k}{|S|}$，即关于 $t$ 的次数 $|S|$ 多项式。故存在次数不超过 $d$ 的一元实多项式 $p(t)$，在整数 $0,\ldots,k$ 上与这些层均值相等。

由近似保证及 $0\le F(y)\le1$，

$$
 |p(0)|\le\varepsilon,\quad
 p(1)\ge1-\varepsilon,\quad
 -\varepsilon\le p(j)\le1+\varepsilon\quad(j=0,\ldots,k).
 \tag{456.3}
$$

因此 $p(1)-p(0)\ge1-2\varepsilon>0$。这一步充分保留对称化前的误差性质，而不要求 $F$ 本身为关于重量的对称函数。以下用一元多项式的导数上界推导次数必须足够大。

## 456.4 经典 Markov 导数估计与近似次数下界

使用一元多项式的经典 Markov 不等式：若 $g$ 是次数不超过 $d$ 的实多项式，在 $[-1,1]$ 上的最大绝对值为 $\|g\|_\infty$，则 $\|g'\|_\infty\le d^2\|g\|_\infty$。这是经典多项式逼近论中的标准导数估计（最优因子 $d^2$ 由 Chebyshev 多项式在端点处达到），这里不重新证明。第 454.5 节已给出不使用该标准定理的初等估计 $\|g'\|_\infty\le2d^3\|g\|_\infty$，后者同样可以推出一种较弱的近似次数下界。

**定理。** 对任意布尔函数和 $0\le\varepsilon<1/2$，其近似次数 $d=\widetilde{\deg}_\varepsilon(f)$ 满足

$$
 \operatorname{bs}(f)\le
 \frac{2(1+2\varepsilon)}{1-2\varepsilon}\,d^2.
 \tag{456.4}
$$

**证明。** 若 $f$ 为常数则块敏感性零，结论显然；否则 $d\ge1,k=\operatorname{bs}(f)\ge1$。取式 (456.3) 的多项式，令 $q(t)=p(t)-1/2$，
$B=1/2+\varepsilon$，
$M=\max_{0\le t\le k}|q(t)|$。在各整数网格点处有 $|q(j)|\le B$。将 Markov 不等式由 $[-1,1]$ 线性换元到 $[0,k]$，得到

$$
 \|q'\|_{\infty,[0,k]}\le\frac{2d^2}{k}M.
$$

取达到 $M$ 的点，选距离它不超过 $1/2$ 的整数网格点，由中值定理，

$$
 M\le B+\frac{d^2}{k}M.
$$

若 $k\le 2d^2$，式 (456.4) 已成立（其系数至少为二）；否则 $d^2/k<1/2$，所以 $M<2B$，导数界给 $\|q'\|_\infty<4Bd^2/k$。而由 $p(1)-p(0)\ge1-2\varepsilon$，在 $(0,1)$ 内必有一点的导数至少 $1-2\varepsilon$。因此

$$
 1-2\varepsilon<\frac{4Bd^2}{k}.
$$

整理并代入 $B=1/2+\varepsilon$，得式 (456.4)，完成证明。

特别地，取 $\varepsilon=1/3$，得到

$$
 \widetilde{\deg}_{1/3}(f)\ge\sqrt{\operatorname{bs}(f)/10}.
 \tag{456.5}
$$

这个常数非最佳，但已给出清晰的平方根尺度。如果希望不使用经典 Markov 定理，直接采用第 454.5 节已证明的导数估计，线性换元后的界变成 $\|q'\|_\infty\le4d^3M/k$。相同推理得 $M\le B+(2d^3/k)M$；当 $k>4d^3$ 时 $M<2B$，再与斜率至少 $1-2\varepsilon$ 比较，便得到

$$
 \operatorname{bs}(f)\le
 \frac{4(1+2\varepsilon)}{1-2\varepsilon}d^3.
$$

这是完全初等证明下的较弱版本。两种论证都利用了全部整数网格点的限制；只有 $p(0),p(1)$ 的条件而无其他网格约束，无法推导块敏感性的多项式界。

## 456.5 Chebyshev 多项式逼近 OR

下面展示下界的平方根尺度在 OR 函数上可以达到。设 $m\ge2$，$f=\mathrm{OR}_m$，其输入重量 $s=\sum_{i=1}^m x_i$。当 $s=0$ 时 $f=0$，当 $1\le s\le m$ 时 $f=1$。

第 454.5 节定义了 Chebyshev 多项式 $T_d$，满足 $T_d(\cos\theta)=\cos(d\theta)$。因此当 $z\in[-1,1]$，$|T_d(z)|\le1$；而对于 $z=\cosh t\ge1$，同一多项式递推
$T_{d+1}(z)=2zT_d(z)-T_{d-1}(z)$ 与双曲余弦公式吻合，故

$$
 T_d(\cosh t)=\cosh(dt).
$$

令

$$
 z(s)=\frac{m+1-2s}{m-1}.
$$

当 $1\le s\le m$ 时它把区间 $[1,m]$ 线性映射到 $[1,-1]$；当 $s=0$ 时 $z(0)=(m+1)/(m-1)>1$。定义多项式

$$
 Q_d(x)=1-\frac{T_d(z(s))}{T_d(z(0))},
 \qquad s=\sum_{i=1}^m x_i.
 \tag{456.6}
$$

这确实是次数至多 $d$ 的实多项式。当输入全零，$s=0$，于是 $Q_d(x)=0$，准确等于 OR。当其余输入，$1\le s\le m$，则

$$
 |Q_d(x)-1|\le\frac1{T_d(z(0))}.
$$

取 $t_0=\operatorname{arcosh}(z(0))>0$。由 $\cosh t=(e^t+e^{-t})/2$ 的反解，

$$
 t_0=\log\!\left(z(0)+\sqrt{z(0)^2-1}\right)
 =\log\frac{\sqrt m+1}{\sqrt m-1}
 \ge \frac{2}{\sqrt m}.
$$

最后一步设 $u=1/\sqrt m\in(0,1)$，则 $\log((1+u)/(1-u))=\int_0^u 2/(1-v^2)\,dv\ge2u$。由 $\cosh(dt_0)\ge e^{dt_0}/2$，得 $T_d(z(0))\ge\frac12 e^{2d/\sqrt m}$。若取整数

$$
 d=\left\lceil\frac{\sqrt m}{2}\log\frac2\varepsilon\right\rceil
 \quad(0<\varepsilon<1/2),
 \tag{456.7}
$$

便有 $1/T_d(z(0))\le\varepsilon$，证明给出的 $Q_d$ 是 OR 的一致 $\varepsilon$-近似。当这个 $d$ 超过 $m$ 时，也可用 OR 的原精确表示 $1-\prod_i(1-x_i)$ 给次数 $m$ 的平凡上界。因此

$$
 \widetilde{\deg}_\varepsilon(\mathrm{OR}_m)
 \le\min\left(m,\left\lceil\frac{\sqrt m}{2}\log\frac2\varepsilon\right\rceil\right).
$$

这里构造的多项式不被强求在 $[0,1]$ 内，它可以在某些非零输入上略超出 1，只要误差不大于 $\varepsilon$，就符合定义 (456.1)。

## 456.6 近似次数与随机查询的分离

OR 的块敏感性是 $m$（全零输入处的所有 $m$ 个单坐标块均敏感），所以由式 (456.4)，对每个固定 $0<\varepsilon<1/2$，

$$
 \widetilde{\deg}_\varepsilon(\mathrm{OR}_m)
 \ge\sqrt{\frac{1-2\varepsilon}{2(1+2\varepsilon)}m}.
$$

与式 (456.7) 的上界合并，得到

$$
 \widetilde{\deg}_\varepsilon(\mathrm{OR}_m)=\Theta_\varepsilon(\sqrt m)
 \qquad(m\to\infty).
$$

相反，第 455 章随机查询下界给 $R_\varepsilon(\mathrm{OR}_m)\ge(1-2\varepsilon)m$，查询全部坐标又可在 $m$ 次内精确计算。因此 $R_\varepsilon(\mathrm{OR}_m)=\Theta_\varepsilon(m)$。这提供了明确的分离例子：式 (456.2) 的近似次数下界可能与真实随机查询复杂度相差一个平方根因子。尽管 Chebyshev 多项式在所有输入上准确近似 OR，它的运算需要的全局重量信息并不等价于一棵平方根深度的随机决策树。

## 习题

<div data-mb-exercise="ch456-ex01">

对于一个非恒定布尔函数，证明其 $\varepsilon$-近似次数在 $0\le\varepsilon<1/2$ 时至少为一；并说明若 $\varepsilon=1/2$，为何同一结论不再成立。

</div>

<div data-mb-exercise="ch456-ex02">

给一个深度为二的确定性决策树：第一步查询 $x_1$；若为 0 则输出 0，若为 1 则查询 $x_2$ 并输出它的取值。写出该树的精确输出多项式，并说明若以概率 $1/4$ 使用恒输出零的树、其余概率使用此树，所得到的平均接受多项式与原函数的最大误差。

</div>

<div data-mb-exercise="ch456-ex03">

假设函数的块敏感性为 1000，允许近似误差 $1/3$。用式 (456.4) 给精确整数近似次数必要下界，再由此给随机查询预算下界，并与第 455 章的直接块敏感性查询下界比较。

</div>

<div data-mb-exercise="ch456-ex04">

对 $\mathrm{OR}_{100}$，允许逐点误差 $1/4$。用式 (456.7) 给 Chebyshev 近似所保证的整数次数上界，并由式 (456.4) 给必要次数下界。

</div>

<div data-mb-exercise="ch456-ex05">

在 $m=3$ 时构造式 (456.6) 的次数二多项式。写出它关于输入重量 $s$ 的表达式，计算 $s=0,1,2,3$ 处的值及最大绝对近似误差，说明近似值是否必须始终位于 $[0,1]$。

</div>
