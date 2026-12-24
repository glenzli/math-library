# 第七十四章　Talagrand 型 L¹–L² 方差不等式与影响度

第65章利用一次固定指数的超收缩估计得到 KKL 下界，第70章则证明了完整的超收缩曲线。现在我们沿噪声半群对所有时间的梯度能量积分，从而直接利用完整范数曲线，而非先选择一个频率阈值。结果是一个对任意实函数都成立的方差不等式，其中每个坐标的平方平均能量被一个由绝对平均能量决定的对数因子除掉。

## 74.1 方差的半群能量积分

在均匀布尔立方体 $\Omega_n=\{-1,1\}^n$ 上，沿用前章的 $D_i f=(f(x)-f(x^i))/2$、$P_t=T_{e^{-t}}$。Fourier 展开给

$$
\sum_i\|P_tD_i f\|_2^2
=\sum_{S\ne\varnothing}|S|e^{-2t|S|}|\widehat f(S)|^2.
$$

对 $t\in[0,\infty)$ 积分，并注意 $2|S|\int_0^\infty e^{-2t|S|}dt=1$ 对每个非空 $S$ 成立，得到

$$
\boxed{\operatorname{Var}(f)=2\int_0^\infty\sum_i\|P_t D_i f\|_2^2dt.}
$$

这也可由第70章的 $L^2$ 能量微分公式及 $P_tf\to\mathbb Ef$ 得到。与粗略的 Poincaré 不等式相比，积分保留了每个频率的实际衰减时间。

## 74.2 提取翻转坐标的额外因子

对每个 $i$，$D_i f$ 关于坐标 $x_i$ 为奇函数，故有 $D_i f(x)=x_i g_i(x_{\widehat i})$，其中 $x_{\widehat i}$ 表示其余坐标，$g_i=\tfrac12(f(x_i=1)-f(x_i=-1))$。乘以 $x_i$ 不改变绝对值，因此 $\|g_i\|_r=\|D_i f\|_r$ 对任意 $r\ge1$。逐坐标噪声相互独立，故

$$
P_t D_i f=e^{-t}x_i P_t^{\widehat i} g_i .
$$

这里 $P_t^{\widehat i}$ 只作用于剩余坐标（$n=1$ 时是单点空间上的恒等算子）。对其应用第70章的完整超收缩，任选 $t>0$，取 $p=1+e^{-2t},q=2$，有

$$
\|P_t D_i f\|_2^2
\le e^{-2t}\|D_i f\|_{1+e^{-2t}}^2.
$$

将这一因子保留在积分中，作换元 $u=e^{-2t}$，由 $du=-2e^{-2t}dt$ 得

$$
\boxed{\operatorname{Var}(f)\le
\sum_i\int_0^1\|D_i f\|_{1+u}^2du.}
$$

端点 $u=0$ 处的 $L^1$ 值可按连续性理解，并不需要使用 $p=1$ 的正时间微分证明。

## 74.3 L¹ 与 L² 插值产生对数除数

对有限概率空间上的非零函数 $g$，令 $R=\|g\|_2/\|g\|_1\ge1$。对 $0\le u\le1$，令 $\theta=(1-u)/(1+u)$，则

$$
\frac1{1+u}=\theta+\frac{1-\theta}{2}.
$$

由 Hölder 插值，

$$
\|g\|_{1+u}^2\le\|g\|_1^{2\theta}\|g\|_2^{2(1-\theta)}
=\|g\|_2^2R^{-2(1-u)/(1+u)}.
$$

若 $a=\log R$，因 $a\ge0$ 且 $2/(1+u)\ge1$，右侧至多 $\|g\|_2^2e^{-a(1-u)}$。积分可精确估计：

$$
\int_0^1\|g\|_{1+u}^2du
\le\|g\|_2^2\frac{1-e^{-a}}a
\le\frac{2\|g\|_2^2}{1+a}.
$$

当 $a=0$ 时第一个比值按极限一解释；第二个不等式来自 $(1-e^{-a})/a\le\min(1,1/a)\le2/(1+a)$ 当 $a>0$。对 $g=0$，积分和最终上界都定义为零，无需取对数。

将其逐项用于 74.2，得到 Talagrand 型方差不等式

$$
\boxed{\operatorname{Var}(f)
\le 2\sum_{i:\|D_i f\|_2>0}
\frac{\|D_i f\|_2^2}{1+\log(\|D_i f\|_2/\|D_i f\|_1)}.}
$$

只要一个方向的 $D_i f$ 在很少的点上非零，绝对平均量就相对于均方根小，对数除数随之增加。该结论对任意实函数成立，不要求取值只有两个。

## 74.4 对布尔影响度的应用

若 $f$ 取值于 $\{-1,1\}$，$|D_i f|$ 只取零或一。记 $I_i=\mathbb P(f(x)\ne f(x^i))$，则 $\|D_i f\|_1=I_i$、$\|D_i f\|_2^2=I_i$，故对于 $I_i>0$，

$$
\operatorname{Var}(f)
\le2\sum_i\frac{I_i}{1+\tfrac12\log(1/I_i)}
\le 4\sum_i\frac{I_i}{1+\log(1/I_i)}.
$$

零影响度项按零理解。令 $\delta=\max_i I_i$、$I=\sum_i I_i$，对非恒定布尔函数 $\delta>0$，则

$$
I\ge\frac{\operatorname{Var}(f)}2
\left(1+\frac12\log(1/\delta)\right)
\ge\frac{\operatorname{Var}(f)}4\log(1/\delta).
$$

结合 $I\le n\delta$，可另行给出维数形式。若 $n\ge2$、$\delta\ge n^{-1/2}$，则 $\log n\le\sqrt n$、$\operatorname{Var}(f)\le1$ 给 $\delta\ge\operatorname{Var}(f)\log n/n$。若 $\delta<n^{-1/2}$，由上式 $n\delta\ge I\ge(\operatorname{Var}(f)/8)\log n$。故统一为

$$
\max_i I_i\ge\frac{\operatorname{Var}(f)}{8n}\log n.
$$

常数未作最优化，但证明不需选取 Fourier 截断频率。其逐坐标加权形式也保留了各影响度不相等时的额外信息，而不仅仅由最大的影响度主控。

## 74.5 习题

<div data-mb-exercise="ch74-ex01">

由 Fourier 乘子证明方差的半群能量积分恒等式，并用噪声在奇坐标上的额外因子推导 $\int_0^1\|D_i f\|_{1+u}^2du$ 上界。

</div>

<div data-mb-exercise="ch74-ex02">

用 Hölder 插值证明 74.3 的对数除数不等式，处理 $R=1$ 及零函数的情形。

</div>

<div data-mb-exercise="ch74-ex03">

结合前两题证明 Talagrand 型方差不等式；用单坐标函数 $f=x_1$ 检验积分上界与最终常数界的差别。

</div>

<div data-mb-exercise="ch74-ex04">

对取值 $\{-1,1\}$ 的布尔函数推导逐影响度对数界、总影响度下界与维数形式的 KKL 下界。

</div>

<div data-mb-exercise="ch74-ex05">

设 $f=2\mathbf1_A-1$，$A$ 为固定 $r$ 个坐标符号的子立方体，其他坐标自由。计算其方差、所有非零影响度及 Talagrand 上界（使用第一个常数形式），比较当 $r\to\infty$ 时两者的阶。

</div>

[本章习题解答](SOLUTIONS.md#第七十四章)
