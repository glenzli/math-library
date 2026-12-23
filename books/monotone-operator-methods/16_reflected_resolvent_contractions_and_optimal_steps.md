# 第十六章　取完两次反射，为什么这一次可以真正缩短距离

把一个点投影到直线后再反射，长度未必变短。对带恢复力的算子，反射预解虽然叫反射，却会把两点之间的距离压下来。压缩多少不只取决于恢复力最小有多强，还取决于算子能把位移转向多少。先看任意强单调算子，再看梯度的情形，就能分辨两种不同的步长规则。一个带直角旋转的线性例子会精确达到第一种界，说明这个区别不是估计时少算了一步。

## 16.1　不用假设箭头一定来自某个势函数

设 $H$ 为非零实 Hilbert 空间，$A:H\to H$ 单值且全域定义，满足
$$
\langle Au-Av,u-v\rangle\ge\mu\|u-v\|^2,\qquad
\|Au-Av\|\le L\|u-v\|,\qquad 0<\mu\le L .
\tag{16.1}
$$
前者叫 $\mu$ 强单调，后者叫 $L$-Lipschitz。$A$ 是极大单调：若 $(u,a)$ 与其图上每个点都满足单调不等式，和 $(u+t h,A(u+t h))$ 比较并令 $t\downarrow0$，得 $\langle a-Au,h\rangle\le0$。把 $h$ 换成 $-h$ 即得 $a=Au$。因此[第四章的 Minty 定理](04_minty_surjectivity.md)保证 $J_A=(I+\gamma A)^{-1}$ 在每个输入上有定义。固定 $\gamma>0$，写 $R_A=2J_A-I$，省略了共同使用的步长。

**定理 16.1（反射预解的严格收缩）。** 在 (16.1) 下，
$$
\|R_Ax-R_Ay\|\le q_{\mathrm{gen}}(\gamma)\|x-y\|,
\qquad
q_{\mathrm{gen}}(\gamma)=
\sqrt{\frac{1-2\gamma\mu+\gamma^2L^2}{1+2\gamma\mu+\gamma^2L^2}}<1 .
\tag{16.2}
$$
此上界在满足 (16.1) 的算子类中已不能统一降低，实平面上就能达到。该保证的最优步长为 $\gamma=1/L$，因子为 $\sqrt{(L-\mu)/(L+\mu)}$。

**证明。** 令 $u=J_Ax,v=J_Ay$，$d=u-v$、$e=Au-Av$。$x-y=d+\gamma e$ 而 $R_Ax-R_Ay=d-\gamma e$；$x\ne y$ 时，由单值性有 $d\ne0$。设 $a=1+\gamma^2\|e\|^2/\|d\|^2$、$c=\langle d,e\rangle/\|d\|^2$。两差的范数平方比为
$$
\frac{\|d-\gamma e\|^2}{\|d+\gamma e\|^2}
=\frac{a-2\gamma c}{a+2\gamma c}.
$$
它在 $a>0,c>0$ 上随 $a$ 增大而增大、随 $c$ 增大而减小（分别把比值写成 $1-4\gamma c/(a+2\gamma c)$ 与 $-1+2a/(a+2\gamma c)$）。用 $a\le1+\gamma^2L^2$、$c\ge\mu$ 得到 (16.2)。根号内分子为 $(1-\gamma\mu)^2+\gamma^2(L^2-\mu^2)$，非负；分母与它的差为 $4\gamma\mu>0$。

令 $\mathcal J(s,t)=(-t,s)$，取 $A=\mu I+\sqrt{L^2-\mu^2}\,\mathcal J$。$\langle d,\mathcal Jd\rangle=0$、$\|\mathcal Jd\|=\|d\|$，使两个代换同时取等。再写 $q_{\mathrm{gen}}^2=(1-h)/(1+h)$，其中 $h=2\gamma\mu/(1+\gamma^2L^2)$。由 $1+(\gamma L)^2\ge2\gamma L$，$h$ 在 $\gamma=1/L$ 达到最大值 $\mu/L$，即得最优读数。

## 16.2　若箭头是梯度，可以用同一张对称矩阵比较

**定理 16.2（有 Hessian 谱界的梯度）。** 在有限维实内积空间设 $A=\nabla f$，$f$ 二次连续可微，且对所有 $z$ 的实对称 Hessian 有 $\mu I\preceq\nabla^2 f(z)\preceq LI$，其中 $0<\mu\le L$。则反射预解的更精细上界为
$$
q_{\mathrm{grad}}(\gamma)=
\max_{\lambda\in\{\mu,L\}}
\left|\frac{1-\gamma\lambda}{1+\gamma\lambda}\right|.
\tag{16.3}
$$
它在这个梯度类中也是最优的一致界。使该界最小的步长为 $\gamma=1/\sqrt{\mu L}$，而最小因子为
$$
\frac{\sqrt L-\sqrt\mu}{\sqrt L+\sqrt\mu}.
\tag{16.4}
$$

**证明。** 像上节一样取 $u,v$。沿连线积分 Hessian 得
$$
Au-Av=M(u-v),\qquad
M=\int_0^1\nabla^2 f(v+\tau(u-v))\,d\tau .
$$
因此 $M$ 对称且有同样的二次型界 $\mu I\preceq M\preceq LI$。这也推出 (16.1)，所以预解存在。对这对输入，
$$
R_Ax-R_Ay=(I-\gamma M)(I+\gamma M)^{-1}(x-y).
$$
按 $M$ 的正交特征基计算，作用系数正是 $(1-\gamma\lambda)/(1+\gamma\lambda)$。它随 $\lambda$ 递减，绝对值在闭区间 $[\mu,L]$ 的最大值必出现在某端点，给 (16.3)。取常 Hessian 为 $\mu I$ 或 $LI$，任选达到较大值的那个，便知界最优；二维对角矩阵 $\operatorname{diag}(\mu,L)$ 则同时备有两个方向。

若 $\mu<L$，在 $\gamma\le1/L$ 时两端点读数均非负，最大者是 $\mu$ 端且递减；在 $\gamma\ge1/\mu$ 时两端点读数均非正，绝对值最大者是 $L$ 端且递增。中间区间里最大者是一个递减的正分支与一个递增的正分支的较大值，最优处只能相等。解
$$
\frac{1-\gamma\mu}{1+\gamma\mu}=\frac{\gamma L-1}{1+\gamma L}
$$
得 $\gamma^2\mu L=1$；代入得到 (16.4)。若 $\mu=L$，直接令绝对值内为零，仍是同一个公式。一般强单调算子未必有这样的对称 $M$，所以不能用 (16.3) 替代 (16.2)。

**例 16.3（同是斜率一到九，区分两种保证）。** 当 $\mu=1,L=9$，梯度类用 $\gamma=1/3$ 得到 $q_{\mathrm{grad}}=1/2$。若只知道强单调和 Lipschitz 条件，则其最优统一保证是 $\sqrt{4/5}$，步长为 $1/9$。两者不是在同一个算子上做了两遍调参：第一类排除了由正交分量造成的大角度偏转，第二类必须为它留余量。下一章把这种单次反射的压缩用于完整的两算子分裂。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 在 $\mathbb R$ 取 $A(u)=c u-b$、$c>0$。求 $J_A$、$R_A$、反射的准确 Lipschitz 常数；说明 $\gamma=1/c$ 时反射把所有输入送到哪里。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 取 $A=\begin{pmatrix}3&-4\\4&3\end{pmatrix}$。直接验证 $\mu=3,L=5$ 及其对每对不同输入达到 (16.2) 的等号，再求最优步长和因子。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 对 $A=\operatorname{diag}(1,9)$，逐坐标算在 $\gamma=1/9$ 与 $\gamma=1/3$ 时的反射矩阵和算子范数。哪一个步长由对称信息支持，哪一个来自一般类保证？

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 在 $\mathbb R$ 取 $A(u)=u+u^3$。说明它强单调，但若没有统一的 Lipschitz 上界，任意固定 $\gamma>0$ 都不能让 $R_A$ 成为严格的全域收缩。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 取 $f(u)=5u^2/4-(3/2)\cos u$、$A=f'$。用 (16.3) 选择步长，并通过预解输入 $x=u+\gamma Au$ 的差商，检查所报的最优因子恰好是这个非二次函数的全域 Lipschitz 常数。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
