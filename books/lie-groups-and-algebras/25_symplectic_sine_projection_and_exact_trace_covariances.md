# 第二十五章　正弦投影怎样精确数出紧辛群的迹波动

上一章给出的联合密度看起来需要 $n$ 重积分。如果只关心某段中有几个特征角，或者想比较 $\operatorname{tr}(U^m)$ 的涨落，真正需要的却只有一个有限秩投影。对于紧辛群，这个投影的基恰好是区间上的前 $n$ 个正弦函数。用二倍角和频移公式，能把各次迹的方差及协方差化成几项整数计数，甚至不必让矩阵大小趋于无穷。

## 25.1 从所有角的联合密度提取一个角、两个角

保持 $\mathrm{Sp}(n)$ 的复矩阵大小为 $2n$。记
$$
 \phi_r(\theta)=\sqrt{2/\pi}\,\sin(r\theta)\quad(r\ge1),\qquad
 K_n(\theta,\eta)=\sum_{r=1}^n\phi_r(\theta)\phi_r(\eta).
$$
其中 $K_n$ 是 $L^2(0,\pi)$ 上投影到前 $n$ 个正弦的积分核：正交性直接给 $\int_0^\pi K_n(\theta,s)K_n(s,\eta)\,ds=K_n(\theta,\eta)$。

令 $\theta_1,\dots,\theta_n$ 具有上章的对称联合密度。为研究单角与两角的**无标号计数**，定义 $R_1$ 与 $R_2$ 使
$$
 \begin{aligned}
 \mathbb E\sum_a f(\theta_a)&=\int_0^\pi f(x)R_1(x)\,dx,\\
 \mathbb E\sum_{a\ne b}h(\theta_a,\theta_b)
 &=\int_0^\pi\!\int_0^\pi h(x,y)R_2(x,y)\,dx\,dy .
 \end{aligned}
$$
第二个和按有序的异指标计数，不把同一个角和自己配对。

**命题 25.1（一次与两次计数密度）。** 有
$$
 R_1(x)=K_n(x,x),\qquad
 R_2(x,y)=K_n(x,x)K_n(y,y)-K_n(x,y)^2 .
 \tag{25.1}
$$

**证明。** 上章 (24.3) 就是 $\frac1{n!}\det[\phi_r(\theta_a)]^2$。把两个行列式分别用置换展开，并将除第一角外其余角全部积分。正交性使两份置换在其余的角上逐项相同，故在第一角也相同。固定第一角对应的指标有 $(n-1)!$ 种置换，再乘上选第一角的 $n$ 倍计数，恰给 $\sum_r\phi_r(x)^2$。若留下两角，两份置换在其余位置仍相同，在留下的两个不同指标上则可能同序或交换；交换贡献负号。固定两个有序指标后有 $(n-2)!$ 种余下置换，乘上 $n(n-1)$ 有序计数正好抵掉归一化。于是
$$
 R_2(x,y)=\sum_{r\ne s}\bigl(
  \phi_r(x)^2\phi_s(y)^2-\phi_r(x)\phi_s(x)\phi_r(y)\phi_s(y)\bigr).
$$
和式中的同指标差本来也为零，所以可对所有指标求和，得到 (25.1)。$n=1$ 时没有异指标，式 (25.1) 的右侧也恒零。

## 25.2 任何线性统计量的协方差只看投影外的部分

给有界实函数 $f,g$，写 $L_f=\sum_a f(\theta_a)$。以 $P_n$ 为上述正交投影，内积采用区间的 Lebesgue 测度。

**定理 25.2（对称投影的协方差公式）。** 这些统计量满足
$$
 \begin{aligned}
 \operatorname{Cov}(L_f,L_g)
 &=\int_0^\pi f(x)g(x)K_n(x,x)\,dx\\
 &\quad-\int_0^\pi\!\int_0^\pi f(x)g(y)K_n(x,y)^2\,dx\,dy\\
 &=\sum_{r=1}^n
   \langle (I-P_n)(f\phi_r),(I-P_n)(g\phi_r)\rangle .
 \end{aligned}
 \tag{25.2}
$$

**证明。** 展开 $L_f L_g$，分开相同指标与不同指标的两种项。相同指标给第一行的积分；不同指标用 (25.1)，其中的 $K_n(x,x)K_n(y,y)$ 恰被两均值之积消去。再展开投影核，第一积分为 $\sum_r\langle f\phi_r,g\phi_r\rangle$，第二积分为 $\sum_{r,s}\langle f\phi_r,\phi_s\rangle\langle\phi_s,g\phi_r\rangle$，正是两投影部分的内积和。以正交直和拆分每个 $f\phi_r$ 和 $g\phi_r$，即得最后一行。它尤其说明方差是一些平方范数，不需依赖随机变量间的独立性假设。

## 25.3 各次迹的均值及方差在什么频率后变样

记 $T_m(U)=\operatorname{tr}(U^m)$，其中 $m$ 为正整数。前一章的成对谱给 $T_m=2\sum_a\cos(m\theta_a)$，它是实随机变量。令 $f_m(x)=2\cos(mx)$。

**推论 25.3（所有正整数次迹的均值）。** 
$$
 \mathbb E T_m=
 \begin{cases}
  -1,&m\text{ 为偶数且 }2\le m\le2n,\\
  0,&\text{其余正整数 }m.
 \end{cases}
 \tag{25.3}
$$

**证明。** 由 $2\sin^2(rx)=1-\cos(2rx)$ 得
$$
 K_n(x,x)=\frac{n}{\pi}-\frac1\pi\sum_{r=1}^n\cos(2rx).
$$
在 $[0,\pi]$ 上与 $2\cos(mx)$ 相乘积分，常数部分为零；若存在 $r$ 使 $m=2r$，该项余弦平方的积分为 $\pi/2$，系数给负一，其余由余弦正交而为零。零次迹另为确定的 $2n$。

**定理 25.4（有限维的精确方差及异次协方差）。** 对所有 $m\ge1$，
$$
 \operatorname{Var}(T_m)=
 \min(m,n)+\max\{0,\min(n,m-n-1)\}.
 \tag{25.4}
$$
对 $1\le m<\ell$，令 $h=(\ell-m)/2$，则
$$
 \operatorname{Cov}(T_m,T_\ell)=
 \begin{cases}
 -1,&h\in\mathbb Z,\ 1\le h\le n,\ (\ell+m)/2>n,\\
 0,&\text{其他情况}.
 \end{cases}
 \tag{25.5}
$$
特别地，当两个指数都不超过 $n$ 时，方差为指数本身，不同指数协方差为零。

**证明。** 为简化正弦频移，定义 $\phi_0=0,\phi_{-r}=-\phi_r$。乘余弦的恒等式给
$$
 f_m\phi_r=\phi_{r+m}+\phi_{r-m}.
$$
对 $1\le r\le n$，投影外只剩频率绝对值大于 $n$ 的项。第一项在 $r+m>n$ 时留下，系数正一，这样的 $r$ 有 $\min(m,n)$ 个。第二项只能在 $m-r>n$ 时留下，此时频率为 $m-r$、系数负一，有 $\max\{0,\min(n,m-n-1)\}$ 个。对同一个 $r$，若两项都留下，它们频率不同，因为 $r>0$。于是由 (25.2) 的平方范数数出 (25.4)。

再令 $m<\ell$，对同一个基指标 $r$，两个第一项频率 $r+m,r+\ell$ 不同；两个第二项若存在，频率 $m-r,\ell-r$ 也不同。$m-r=r+\ell$ 不可能成立。唯一可能的非零内积来自短指数的第一项与长指数的第二项：$r+m=\ell-r$，即 $r=h$。它只有在 $h$ 是 $1$ 到 $n$ 之间的整数且这个公共频率 $h+m=(\ell+m)/2>n$ 时才留下。两个系数符号相反，内积恰为负一。无其他项，得 (25.5)。计算没有把矩阵大小取极限，也没有把零协方差读成独立；例如即使小指数满足无相关，它们仍是同一组角的函数。

## 习题

<div data-mb-exercise="ch25-ex01">

取 $\mathrm{Sp}(2)$。列出 $m=1,\ldots,6$ 的迹均值与方差，指出方差何时饱和；再说明为何饱和值不是 $n$。

</div>

<div data-mb-exercise="ch25-ex02">

令 $n=3$。不只代入 (25.5)，还通过频移解释 $\operatorname{Cov}(T_1,T_5)$、$\operatorname{Cov}(T_2,T_6)$、$\operatorname{Cov}(T_3,T_7)$ 和 $\operatorname{Cov}(T_2,T_5)$ 的区别。

</div>

<div data-mb-exercise="ch25-ex03">

在 $n=1$ 时只用上一章的单角密度及三角恒等式，独立计算 $\operatorname{Var}(T_1),\operatorname{Var}(T_2),\operatorname{Cov}(T_1,T_3)$。

</div>

<div data-mb-exercise="ch25-ex04">

记 $N_\epsilon$ 为在 $[0,\epsilon]$ 内的上半圆角个数。固定 $n$，从 $K_n$ 的平方和求出 $\epsilon\downarrow0$ 时 $\mathbb E N_\epsilon$ 的首个非零项及误差阶。

</div>

<div data-mb-exercise="ch25-ex05">

令 $N$ 为在 $[0,\pi/2]$ 内的上半圆角个数。证明 $\mathbb EN=n/2$；在 $n=2$ 时用 (25.2) 的有限积分矩阵精确计算其方差。

</div>
