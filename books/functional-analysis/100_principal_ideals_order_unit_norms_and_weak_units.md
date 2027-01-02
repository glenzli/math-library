# 第一百章　主理想、序单位范数与弱序单位

主带投影由生成元 $u$ 的格不交补确定，而与 $u$ 在其支撑集上的量值无关。另一类由 $u$ 生成的子空间是其主理想，由格模受 $u$ 有限倍支配的向量构成。控制倍数的下确界定义序单位范数。本章建立主理想在序单位范数下的完备性及 AM 性质，讨论弱序单位与主理想稠密性的关系，并给出序截断收敛不蕴涵原范数收敛的反例。

## 100.1 主理想与序单位范数

设 $X$ 为实 Banach 格，取 $u\in X_+$、$u\ne0$。定义

$$
I_u=\{x\in X:|x|\le c u\text{ 对某个有限 }c\ge0\text{ 成立}\}.
$$

由格三角不等式，$I_u$ 对加法与实数乘法封闭；若 $x\in I_u$ 且 $|y|\le|x|$，则 $y\in I_u$。故为序理想，因而也是向量子格（例如由 $x\vee y=(x+y+|x-y|)/2$）。在其上定义序单位范数

$$
\|x\|_u=\inf\{c\ge0:|x|\le cu\}.
$$

记 $\alpha=\inf\{c\ge0:|x|\le cu\}$，由 $x\in I_u$ 知 $\alpha$ 有限，且存在控制常数列 $c_n\to\alpha$。原 Banach 格中 $c_n u-|x|\to\alpha u-|x|$，正锥闭性推出 $\alpha u-|x|\ge0$，故下确界达到，即 $|x|\le\|x\|_u u$。若 $\|x\|_u=0$ 则 $x=0$。格三角不等式给 $\|x+y\|_u\le\|x\|_u+\|y\|_u$；对非零标量 $\lambda$，由于 $|\lambda x|=|\lambda||x|$，相应控制常数集合经正数乘法 $|\lambda|$ 一一对应，故 $\|\lambda x\|_u=|\lambda|\|x\|_u$；零标量亦成立。由序支配关系的传递性，$|x|\le|y|$ 时 $\|x\|_u\le\|y\|_u$。因此该函数是格范数。另有

$$
\|x\|_X\le\|u\|_X\|x\|_u,\qquad\|u\|_u=1.
$$

前一不等式由原范数的格单调性得到。又 $|u|=u\le1\cdot u$，而若 $0\le c<1$ 且 $u\le cu$，则 $(1-c)u\le0$，与 $u\ge0$、$u\ne0$ 矛盾，故 $\|u\|_u=1$。对主理想的原范数与序单位范数，反方向的统一估计一般不存在（见100.4 的 $c_0$ 实例的单位坐标向量）。

## 100.2 主理想的完备性与 AM 性质

设 $(x_n)$ 在 $\|\cdot\|_u$ 下为 Cauchy 序列。由上述原范数的控制，该序列在 $X$ 中亦为 Cauchy 序列，故存在 $x\in X$ 使 $\|x_n-x\|_X\to0$。对给定 $\varepsilon>0$，取 $N$ 使 $n,m\ge N$ 时 $\|x_n-x_m\|_u\le\varepsilon$，即 $|x_n-x_m|\le\varepsilon u$。固定 $n\ge N$ 并令 $m\to\infty$，由格模连续、正锥闭性得到

$$
|x_n-x|\le\varepsilon u.
$$

所以 $x-x_n\in I_u$ 且 $\|x_n-x\|_u\le\varepsilon$；因 $x_n\in I_u$，也有 $x\in I_u$。故 $(I_u,\|\cdot\|_u)$ 完备，是一个Banach 格。主理想未必在原范数下闭，但在序单位范数下是完备的。

对两个正元素 $x,y\in I_u$，记 $\alpha=\max(\|x\|_u,\|y\|_u)$。二者均由 $\alpha u$ 序支配，故 $x\vee y\le\alpha u$，得 $\|x\vee y\|_u\le\alpha$。反向由 $x,y\le x\vee y$，得 $\|x\vee y\|_u\ge\alpha$。故

$$
\|x\vee y\|_u=\max(\|x\|_u,\|y\|_u)\quad(x,y\ge0).
$$

称 Banach 格为 AM 空间（abstract M-space），若对任意正向量均满足上述格上确界范数等式。这里 $u$ 是 $I_u$ 的序单位，且该空间的范数为由该序单位诱导的范数。因此 $(I_u,\|\cdot\|_u)$ 为带序单位的 AM 空间。这一结论只使用格运算、范数及完备性，并不依赖 Kakutani 表示定理。

## 100.3 弱序单位与主理想的稠密性

称 $u\ge0$ 为弱序单位，若 $u^\perp=\{0\}$，即与 $u$ 不交的向量只有零。弱序单位与序单位应予区分：前者只要求不交补为零，并不要求所有向量均由 $u$ 的有限倍序支配。

如果 $X$ 具有序列 Dedekind 完备性，则由99.3，主带投影 $P_u$ 的核为 $u^\perp$。当 $u$ 为弱序单位时，该核为零；由于 $P_u(I-P_u)=0$，可知 $I-P_u=0$，即 $P_u=I$。由99.2的构造，对任意 $x\ge0$ 有

$$
x\wedge nu\uparrow x.
$$

若再假设 $X$ 的范数序列序连续，则 $x-(x\wedge nu)\downarrow0$，由序连续性

$$
\|x-(x\wedge nu)\|_X\longrightarrow0.
$$

且每个截断属于 $I_u$。对一般 $x$，分别截断 $x^+$ 和 $x^-$ 并取差，得到 $x_n=(x^+\wedge nu)-(x^-\wedge nu)\in I_u$ 并范数收敛于 $x$。故在上述假设下，$I_u$ 在原 Banach 格范数中稠密。

反之，无需序连续性或 Dedekind 完备性：若 $I_u$ 在原范数中稠密，则 $u$ 必为弱序单位。事实上，设 $y\perp u$，则 $y$ 与任何 $x\in I_u$ 不交（因为 $|x|\le cu$，且不交性在非负数乘下保持）。取 $x_n\in I_u$ 范数趋向 $y$，由格模与格下确界运算连续，$|y|\wedge|x_n|=0$ 取极限得 $|y|\wedge|y|=0$，所以 $y=0$。因此在序列 Dedekind 完备且序列序连续的 Banach 格内，弱序单位与主理想稠密性等价。

## 100.4 序单位与弱序单位的实例及反例

在 $c_0$ 中令 $u=(1/n)_{n\ge1}$，则各坐标均为正，且任意 $y\perp u$ 满足 $\min(|y_n|,1/n)=0$，故 $y=0$。对应主理想为 $I_u=\{x\in c_0:\sup_n n|x_n|<\infty\}$，其范数为 $\|x\|_u=\sup_n n|x_n|$。所有有限支撑数列属于 $I_u$；由 $c_0$ 中有限支撑截断按原范数收敛，知 $I_u$ 稠密。取数列 $x=(n^{-1/2})_{n\ge1}$，则 $x\in c_0$，但 $\sup_n n|x_n|=\infty$，故 $I_u\ne c_0$，从而 $u$ 不是 $c_0$ 的序单位。又标准基向量满足 $\|e_n\|_\infty=1$、$\|e_n\|_u=n$，因此不存在统一常数 $C$ 使 $\|x\|_u\le C\|x\|_\infty$ 对所有 $x\in I_u$ 成立。稠密性不等于生成元为整个空间的序单位。

在 $L^\infty(0,1)$ 中令 $u(t)=t$。该函数几乎处处严格正，故为弱序单位；由99.4，对任意正元素 $x$，截断 $x\wedge nu$ 在格序中递增至 $x$。但 $I_u$ 在原范数下并不稠密。对任意 $f\in I_u$，有 $|f(t)|\le ct$ 几乎处处成立，其中 $c\ge0$。若 $c>0$，对任意 $0<\varepsilon<1$，在区间 $(0,\min(1,\varepsilon/c))$ 上有 $|1-f(t)|\ge1-|f(t)|\ge1-\varepsilon$ 几乎处处成立。该区间有正测度，故 $\|1-f\|_\infty\ge1-\varepsilon$，由 $\varepsilon$ 的任意性知 $\|1-f\|_\infty\ge1$；若 $c=0$ 则 $f=0$，亦有该下界。取 $f=0$ 即知常量一到主理想的距离为一。并且 $\|1-1\wedge nu\|_\infty=\|\max(1-nt,0)\|_\infty=1$ 对所有 $n\ge1$ 成立，因其在 $(0,\varepsilon/n)$ 上大于 $1-\varepsilon$。序截断收敛并不蕴涵原范数收敛，该例不满足序列序连续性假设。

因此弱序单位、主理想稠密性及序单位是不同的概念。由序截断收敛推出范数收敛需要附加条件。

## 100.5 习题

<div data-mb-exercise="ch100-ex01">

证明 $I_u$ 是序理想，$\|\cdot\|_u$ 为范数且下确界能达到，并核对 $\|x\|_X\le\|u\|_X\|x\|_u$。

</div>

<div data-mb-exercise="ch100-ex02">

从原 Banach 格的完备性和正锥闭性证明主理想在序单位范数下完备，并证明正元素的 AM 范数性质。

</div>

<div data-mb-exercise="ch100-ex03">

在 $c_0$ 中取 $u_n=1/n$，求 $I_u$ 的显式刻画，然后证明其原范数稠密但不是整个 $c_0$；并证明 $u$ 为弱序单位。

</div>

<div data-mb-exercise="ch100-ex04">

假设 $X$ 序列 Dedekind 完备且范数序列序连续，证明弱序单位的主理想稠密；再证明稠密主理想的生成元必是弱序单位，即使不加前述两项假设。

</div>

<div data-mb-exercise="ch100-ex05">

在 $L^\infty(0,1)$ 中取 $u(t)=t$。证明 $u$ 为弱序单位但常量一到主理想的距离恰为一。计算 $\|1-1\wedge nu\|_\infty$，说明序收敛和范数收敛的差异。

</div>

[本章习题解答](SOLUTIONS.md#第一百章)
