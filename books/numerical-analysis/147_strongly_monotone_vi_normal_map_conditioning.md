# 第一百四十七章 强单调变分不等式的法映射与残差条件数

在第一象限内，向量场 $F(x)=(x_1-4x_2-1,4x_1+x_2+1)^T$ 不能写成二次目标的梯度：两个交叉偏导数一个是 $-4$，另一个是 $4$。但沿两个输入点的连线，旋转部分在内积中恰好消失，仍可问哪里满足约束下的平衡。把原来的可行点和法向力分别登记在两个变量里当然可行；欧氏投影允许只保留一个不受约束的变量。这个变量给出的方程是否有唯一根，以及一个小残差能保证多小的误差，是两个可以一并回答的问题。

## 147.1 用投影点和法向量表示平衡

取非空闭凸集 $C\subseteq\mathbb R^d$。以下内积、向量范数和诱导矩阵范数均为欧氏的。设 $F:\mathbb R^d\to\mathbb R^d$ 满足

$$
\langle F(x)-F(y),x-y\rangle\ge m\|x-y\|^2,\qquad
\|F(x)-F(y)\|\le L\|x-y\|\qquad(x,y\in\mathbb R^d)
$$

其中 $0<m\le L<\infty$。这分别是强单调性和 Lipschitz 条件，不要求 $F$ 来自势函数。给定 $\beta\in\mathbb R^d$，变分不等式要求 $x\in C$，且

$$
\langle F(x)-\beta,u-x\rangle\ge0\quad(u\in C).
$$

按外法向约定，$N_C(x)=\{n:\langle n,u-x\rangle\le0\ (u\in C)\}$。投影 $P_Cz$ 对每个 $z\in\mathbb R^d$ 都存在且唯一：平方距离的有界次水平集与 $C$ 的交集紧，严格凸性给唯一性。沿可行线段比较平方距离，得到 $x=P_Cz$ 当且仅当 $x\in C$ 且 $z-x\in N_C(x)$；充分性也直接来自平方距离展开。

固定尺度 $a>0$，定义**法映射**

$$
\Phi_a(z)=a F(P_Cz)+z-P_Cz,\qquad z\in\mathbb R^d .
$$

若 $\Phi_a(z)=a\beta$，则 $x=P_Cz$ 的外法向量 $z-x=a(\beta-F(x))$，所以 $x$ 满足变分不等式。反过来，若 $x$ 满足它，则 $z=x+a(\beta-F(x))$ 投影回 $x$，并且 $\Phi_a(z)=a\beta$。原变量是 $x$，方程变量是 $z$；当法向力非零，它们不相等。与第145章把投影放在梯度求值之后的残差相比，这里的 $F$ 只在已经投影到 $C$ 的点上求值。

## 147.2 解存在不依赖法映射尺度

对任意 $s>0$，定义

$$
q_s=\sqrt{1-2sm+s^2L^2}.
$$

根号内等于 $(1-sm)^2+s^2(L^2-m^2)$，因而非负。展开平方范数并应用 $F$ 的两条假设，得

$$
\|(x-y)-s(F(x)-F(y))\|^2\le q_s^2\|x-y\|^2 .
$$

只要 $0<s<2m/L^2$ 就有 $q_s<1$。为核对投影不增大距离，设 $x=P_Cz$、$x'=P_Cz'$、$n=z-x$、$n'=z'-x'$。两个法向条件分别给 $\langle n,x-x'\rangle\ge0$、$\langle n',x-x'\rangle\le0$，因此

$$
\langle x-x',n-n'\rangle\ge0,\qquad
\|z-z'\|^2
\ge\|x-x'\|^2+\|n-n'\|^2 .
$$

于是 $T_s(x)=P_C\bigl(x-s(F(x)-\beta)\bigr)$ 在 $C$ 上自映且为 $q_s$-收缩。由任意 $x_0\in C$ 开始迭代，相邻差满足 $\|x_{k+1}-x_k\|\le q_s^k\|x_1-x_0\|$。几何级数尾和趋零，所以迭代收敛到闭集 $C$ 中的一个点。由连续性此点不动；若有两个不动点，收缩不等式迫使其距离为零。投影等价给出它正是变分不等式解。

这里 $s$ 只用于证明存在和唯一。方程尺度 $a$ 仍可取任意正值。给定任意右端 $r\in\mathbb R^d$，用 $\beta=r/a$ 上述论证，得到唯一的 $x$ 和唯一的 $z=x+r-aF(x)$；故 $\Phi_a$ 是从 $\mathbb R^d$ 到自身的双射。

## 147.3 残差怎样同时限制可行误差和方程误差

**定理（全局双边误差界）。** 在上面的假设下，对任意 $a>0$、$z,z'\in\mathbb R^d$，记 $r=\Phi_a(z)-\Phi_a(z')$、$K_a=1+q_a/(am)$，则

$$
\|P_Cz-P_Cz'\|\le\frac{\|r\|}{am},\qquad
K_a^{-1}\|z-z'\|\le\|r\|\le(1+aL)\|z-z'\|.
$$

**证明。** 令 $p=P_Cz-P_Cz'$，$n=(z-P_Cz)-(z'-P_Cz')$，$\Delta F=F(P_Cz)-F(P_Cz')$。由上一节，$\langle p,n\rangle\ge0$。于是

$$
am\|p\|^2\le\langle p,a\Delta F+n\rangle=\langle p,r\rangle\le\|p\|\|r\| .
$$

若 $p=0$ 第一式已成立；否则除以 $am\|p\|$。再用 $z-z'=r+p-a\Delta F$，由上一节的平方估计有 $\|p-a\Delta F\|\le q_a\|p\|$，得到下界。上界来自 $\|r\|\le aL\|p\|+\|n\|$，而 $\|p\|,\|n\|\le\|z-z'\|$。证毕。

取 $z'$ 为 $\Phi_a(z')=a\beta$ 的根，可用同一残差验收 $x=P_Cz$ 和 $z$，但两个误差常数不同。若只想让 $\|x-x_*\|\le\varepsilon$，门槛为 $am\varepsilon$，无需先估计 $z_*$ 或知道解落在哪个面。这个界也不暗含法映射本身强单调：证明中的关键内积搭配的是 $p$，不是 $z-z'$。

## 147.4 强单调向量场并不使法映射单调

回到开头的第一象限例，取 $a=1,\beta=0$。记

$$
A=\begin{pmatrix}1&-4\\4&1\end{pmatrix},\qquad b=(-1,1)^T,\qquad F(x)=Ax+b .
$$

因为 $A+A^T=2I$ 且 $A^TA=17I$，可取 $m=1,L=\sqrt{17}$。点 $x_*=(1,0)^T$ 满足 $F(x_*)=(0,5)^T$；对每个 $u$ 在第一象限，$\langle F(x_*),u-x_*\rangle=5u_2\ge0$。所以 $z_*=(1,-5)^T$ 是唯一方程根。在区域 $z_1>0,z_2<0$，$P_Cz=(z_1,0)^T$，从而

$$
\Phi_1(z)=(z_1-1,\,4z_1+1+z_2)^T.
$$

令 $z'=z_*$，$z=z_*+(1,-1)^T=(2,-6)^T$，尺度不变且两点都在该区域。此时 $r=(1,3)^T$，所以 $\langle z-z',r\rangle=1-3=-2<0$。不能对 $\Phi_1$ 直接套用强单调方程的下降论证。另一方面，$p=(1,0)^T$，$\langle p,r\rangle=1$ 恰达到强单调推导的下界；可行误差控制仍然有效。

如果连原向量场的强单调性都去掉，结论可能失效：在 $C=[0,\infty)$ 上取 $F=0$，则 $\Phi_a(z)=\min(z,0)$，右端为0的解不唯一，正右端甚至没有原像。接下来在多面体和仿射向量场的条件下，让法映射的片区结构承担 Newton 步，而让第2节的收缩承担全局保护。

## 习题

<div data-mb-exercise="ch147-ex01">

设 $C$ 非空闭凸，令 $p=P_Cz-P_Cz'$，$n=(z-P_Cz)-(z'-P_Cz')$。说明 $\|p\|^2+\|n\|^2\le\|z-z'\|^2$ 何时取等；对仿射子空间证明始终取等，再在半轴上给出同一侧取等、两侧严格的例子。

</div>

<div data-mb-exercise="ch147-ex02">

当 $C=c+V$ 是仿射子空间、$F(x)=Ax+b$、$A$ 的对称部分下界为 $mI$ 时，给出把 $\Phi_a(z)=r$ 分解为 $V$ 上的线性方程和 $V^\perp$ 上的显式更新的公式。对 $c=(0,2)^T$、$V=\operatorname{span}\{(1,0)^T\}$、$A=\begin{pmatrix}2&-1\\3&2\end{pmatrix}$、$b=(1,-2)^T$、$a=2$、$r=(6,-1)^T$ 求 $z$ 和 $P_Cz$。

</div>

<div data-mb-exercise="ch147-ex03">

设 $C=[0,\infty)$、$F(x)=\lambda x+\gamma$，其中 $\lambda>0,\gamma\in\mathbb R$。找出 $\Phi_a$ 的最佳全局双边 Lipschitz 常数和任意右端 $r$ 的逆像。若用最佳上界与最佳下界之比作为条件数，找出最佳尺度。

</div>

<div data-mb-exercise="ch147-ex04">

令 $V=\operatorname{span}(C-C)$。以 $z(r)=\Phi_a^{-1}(r)$ 表示方程解、$x(r)=P_Cz(r)$ 表示可行解。把 $\|x(r)-x(r')\|\le\|r-r'\|/(am)$ 右边替换为切向投影的范数并证明。若 $r-r'\in V^\perp$，写出 $z(r)-z(r')$。

</div>

<div data-mb-exercise="ch147-ex05">

仅知道一个近似投影 $\widetilde x$ 满足 $\|\widetilde x-P_Cz\|\le\delta$，并算得 $\widetilde r=aF(\widetilde x)+z-\widetilde x-a\beta$。给出用 $\|\widetilde r\|$ 和 $\delta$ 验收 $\|\widetilde x-x_*\|$ 的公式。以 $a=1,F(x)=x+b$ 说明即使 $\widetilde r=0$，没有投影精度证书仍不能验收 $\widetilde x$。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十七章)
