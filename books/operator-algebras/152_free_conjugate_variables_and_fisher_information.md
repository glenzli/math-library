# 第一百五十二章　自由共轭变量与非微状态 Fisher 信息

经典 Fisher 信息通过概率密度的对数导数衡量随机变量分布的集中程度。在自由概率中，类似的积分分部关系涉及两个独立谱变量之间的差商，而不是普通导数。本章用抽象多项式的自由差商定义单变量共轭变量，将其存在性化为平方可积空间中的有界线性泛函问题。随后证明自由 Fisher 信息的方差下界、等号与半圆分布的精确等价，并证明具有有限自由 Fisher 信息的概率测度不能含原子。这为下一章利用自由独立性建立 Fisher 信息的加法不等式提供分析基础。

## 152.1　作为抽象多项式的差商

设 $(M,\tau)$ 为带忠实正规归一迹的有限 von Neumann 代数，$X=X^*\in M$，谱分布为紧支撑实概率测度 $\mu$。在抽象多项式代数 $\mathbb C[t]$ 上定义
$$
\partial(1)=0,\qquad
\partial(t^n)=\sum_{j=0}^{n-1}t^j\otimes t^{n-1-j}\quad(n\ge1).
$$
在两个实谱变量 $s,t$ 上，它满足
$$
(\partial p)(s,t)=
\begin{cases}
(p(s)-p(t))/(s-t),&s\ne t,\\
p'(s),&s=t.
\end{cases}
\tag{152.1}
$$
这是由单项式的差幂公式以及对角极限得到的。注意这里先对抽象多项式定义：若 $X$ 存在代数关系 $p(X)=0$，未必有 $\partial p(X,X)=0$，因此不能不加论证地宣称该算子已下降到 $X$ 生成的实际代数。

记 $H_X=L^2(W^*(X),\tau)$，其中多项式 $p(X)$ 稠密。事实上，自伴变量的谱表示把 $H_X$ 认作 $L^2(\mu)$，连续函数稠密于紧支撑有限测度的 $L^2$，且多项式由 Weierstrass 一致逼近连续函数。使用内积第二变量线性的约定 $\langle a,b\rangle_2=\tau(a^*b)$，定义抽象多项式线性泛函
$$
L_X(p)=\iint(\partial p)(s,t)\,d\mu(s)d\mu(t).
$$

**定义。** 若存在 $\xi_X\in H_X$ 使任意抽象多项式 $p$ 均满足
$$
\langle\xi_X,p(X)\rangle_2=L_X(p),
\tag{152.2}
$$
则称 $\xi_X$ 为 $X$ 的共轭变量。定义非微状态自由 Fisher 信息
$$
\Phi^*(X)=
\begin{cases}
\|\xi_X\|_2^2,&\xi_X\text{ 存在},\\
+\infty,&\text{否则}.
\end{cases}
$$
这里仅定义单变量版本，不引入微状态体积或其他熵概念。

**命题 152.1（存在性与唯一性）。** 共轭变量存在，当且仅当存在有限常数 $C$ 使所有抽象多项式满足
$$
|L_X(p)|\le C\|p(X)\|_2.
$$
若存在则唯一，在谱表示中为实函数，且有
$$
\tau(\xi_X)=0,\qquad
\langle\xi_X,X\rangle_2=1.
\tag{152.3}
$$

**证明。** 若共轭变量存在，Cauchy–Schwarz 给所述界。反向，该界保证只要 $p(X)=q(X)$ 于 $L^2$，则 $L_X(p-q)=0$，因此泛函良定义于实际多项式像。由稠密性延拓为 $H_X$ 上的有界线性泛函，Riesz 表示定理给唯一的 $\xi_X$。对实系数多项式，差商是实函数，故 $L_X(p)$ 为实数。谱表示下 $\xi_X$ 的虚部与所有实多项式正交，由稠密性知虚部为零，所以 $\xi_X$ 自伴（在 $L^2$ 意义）。最后对 $p=1,t$ 应用 (152.2)，分别得 $\partial1=0,\partial t=1\otimes1$，即 (152.3)。证毕。

若 $X$ 为常数元素，$p(t)=t-\tau(X)$ 满足 $p(X)=0$ 却 $L_X(p)=1$，所以没有共轭变量，其 Fisher 信息按约定为无穷。

## 152.2　方差下界与半圆等号

写 $m=\tau(X)$、$v=\tau((X-m1)^2)$。如果 $v>0$ 且 Fisher 信息有限，(152.3) 与 Cauchy–Schwarz 得
$$
1=|\langle\xi_X,X-m1\rangle_2|^2
\le\Phi^*(X)v.
$$

**定理 152.2（自由 Fisher 方差界及等号）。** 有非零方差 $v$ 的自伴有界变量满足
$$
\Phi^*(X)\ge\frac1v.
\tag{152.4}
$$
等号当且仅当 $X$ 的谱分布为中心 $m$、方差 $v$ 的半圆分布；此时 $\xi_X=(X-m1)/v$。

**证明。** 有限情形的不等式已由 Cauchy–Schwarz 得到，无穷情形自然成立。若等号成立，Cauchy–Schwarz 取等说明 $\xi_X$ 与 $X-m1$ 线性相关，且 $\langle\xi_X,X-m1\rangle_2=1$ 确定系数为 $1/v$。

令 $Z=X-m1$，由所求 $\xi_X=Z/v$。将 (152.2) 用于 $p(t)=(t-m)^n$，记 $a_n=\tau(Z^n)$，则
$$
a_{n+1}=v\sum_{j=0}^{n-1}a_j a_{n-1-j}\quad(n\ge1),
\qquad a_0=1,\quad a_1=0.
\tag{152.5}
$$
这是逐阶唯一决定矩的递推，给出奇阶矩零、偶阶矩 $v^k C_k$，其中 $C_k$ 为 Catalan 数；这一点可按奇偶分别归纳，偶阶递推就是 Catalan 递推。第 138 章表明半圆分布具有相同矩；两者紧支撑故矩唯一性识别出 $X$ 的分布为相应平移半圆。

反之若 $X$ 具有该半圆分布，其中心化矩满足 (152.5)。对所有中心化单项式 $(t-m)^n$，上述递推正意味着 (152.2) 以 $\xi=Z/v$ 成立；对常数项也成立（$a_1=0$）。这些多项式张成全部多项式，故该 $\xi$ 确为共轭变量，并有平方模 $v/v^2=1/v$。证毕。

当方差为零，忠实迹给 $X=m1$，因此 Fisher 信息无穷。若用扩展实数的不等式书写可将其单独视为无穷对无穷的退化边界，不能把它说成一个具有有限共轭变量的半圆等号情形。

## 152.3　有限信息排除原子

**引理 152.3（向一阶连续函数延拓）。** 若 $\xi_X$ 存在，取一个包含 $\mu$ 支撑的紧区间 $I$。对任意 $f\in C^1(I)$，定义差商如 (152.1)（以 $f$ 替代 $p$），则
$$
\langle\xi_X,f(X)\rangle_2=\iint \partial f(s,t)\,d\mu(s)d\mu(t).
\tag{152.6}
$$

**证明。** 设 $I=[A,B]$（若单点支撑则另取非退化的包含区间）。由 Weierstrass 逼近取多项式 $q_j$ 一致逼近连续函数 $f'$，令 $p_j(t)=f(A)+\int_A^t q_j(u)\,du$，仍是多项式，且 $p_j\to f$、$p_j'\to f'$ 均一致。对于 $s,t\in I$，由积分形式的差商
$$
\partial f(s,t)=\int_0^1 f'\big(t+\theta(s-t)\big)\,d\theta
$$
得 $\partial p_j\to\partial f$ 一致（包括 $s=t$）。同时 $\|p_j(X)-f(X)\|_2\le\|p_j-f\|_\infty\to0$，由 (152.2) 取极限即得 (152.6)。证毕。

**定理 152.4（原子障碍）。** 若紧支撑谱分布 $\mu$ 具有任意一个正质量原子，则 $\Phi^*(X)=+\infty$。

**证明。** 假设共轭变量存在，又 $\mu(\{a\})=d>0$。取实 $C^1$ 紧支撑函数 $\eta$，满足 $\eta(0)=1$，例如
$$
\eta(u)=\begin{cases}(1-u^2)^2,&|u|\le1,\\0,&|u|>1.\end{cases}
$$
令 $f_\varepsilon(t)=(t-a)\eta((t-a)/\varepsilon)$，其中 $\varepsilon>0$。则 $\|f_\varepsilon\|_\infty\le C\varepsilon$，并且
$$
f_\varepsilon'(t)=\eta((t-a)/\varepsilon)
+\frac{t-a}{\varepsilon}\eta'((t-a)/\varepsilon)
$$
有与 $\varepsilon$ 无关的上界；在 $t=a$ 处导数恒等于一，在每个固定 $t\ne a$ 处导数最终为零。根据 (152.6)，左侧 $\langle\xi_X,f_\varepsilon(X)\rangle_2\to0$。另一方面，$\partial f_\varepsilon(s,t)$ 由统一导数界控制，对 $s\ne t$ 因函数一致趋零而逐点趋零；在对角 $s=t$，由导数公式知它趋于 $\mathbf1_{\{a\}}(s)$。所以由支配收敛，右侧积分趋于 $\mu(\{a\})^2=d^2>0$，矛盾。因此共轭变量不能存在。证毕。

该结论只说明无原子是有限 Fisher 信息的必要条件；它并没有断言任意无原子测度都具有有限信息。

## 152.4　仿射尺度

**命题 152.5（尺度规则）。** 若 $Y=aX+b1$，其中 $a,b\in\mathbb R$、$a\ne0$，则 $X$ 有共轭变量当且仅当 $Y$ 有共轭变量，并且
$$
\xi_Y=a^{-1}\xi_X,\qquad
\Phi^*(Y)=a^{-2}\Phi^*(X).
$$

**证明。** 因 $a\ne0$，两变量生成同一 von Neumann 代数及 $L^2$ 空间。对任意多项式 $p$，令 $q(t)=p(at+b)$，从差商公式（含对角的链式法则）得 $\partial q(s,t)=a(\partial p)(as+b,at+b)$。若 $\xi_X$ 存在，对 $q$ 应用 (152.2) 后除以实标量 $a$，即得 $a^{-1}\xi_X$ 满足 $Y$ 的共轭变量定义。逆方向将 $X=(Y-b1)/a$ 得到。范数平方给 Fisher 尺度式；两者若均不存在，扩展实数约定也一致。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第一百五十二章)

<div data-mb-exercise="ch152-ex01">

**练习 152.1（差商的核）。** 设 $X$ 为自伴幺正元，$\mu(\{1\})=q\in(0,1)$、$\mu(\{-1\})=1-q$。用一个满足 $p(X)=0$ 的具体多项式，直接证明 $X$ 不存在共轭变量。

</div>

<div data-mb-exercise="ch152-ex02">

**练习 152.2（矩与共轭变量）。** 若 $X$ 有共轭变量，且均值为 $m$、方差为 $v$，计算 $\langle\xi_X,X^2\rangle_2$ 与 $\langle\xi_X,X^3\rangle_2$。

</div>

<div data-mb-exercise="ch152-ex03">

**练习 152.3（半圆的五阶检验）。** 若 $X$ 为中心零方差 $v>0$ 的半圆，计算 $\langle\xi_X,X^5\rangle_2$，并分别用共轭变量的显式形式与差商定义验证。

</div>

<div data-mb-exercise="ch152-ex04">

**练习 152.4（原子反例和支撑）。** 对自由 Poisson 分布 $\pi_\lambda$，说明当 $\lambda<1$ 时 Fisher 信息为无穷。对于 $\lambda=1$，零处无原子，是否仅凭定理 152.4 即可推出 Fisher 信息有限？

</div>

<div data-mb-exercise="ch152-ex05">

**练习 152.5（最佳线性近似误差）。** 若 $\Phi^*(X)<\infty$ 且方差 $v>0$，证明
$$
\left\|\xi_X-\frac{X-m1}{v}\right\|_2^2=\Phi^*(X)-\frac1v.
$$
说明该式如何刻画半圆分布的等号条件。

</div>
