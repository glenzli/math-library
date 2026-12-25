# 第一百四十七章 极大单调关系的 Yosida 流与非线性收缩半群

前几章讨论了极大单调关系的预解及近端算法。本章从同一预解构造连续时间演化：即使原关系多值或无界，也能通过 Yosida 单值近似的常微分方程形成非线性收缩半群。关键是近似流的速度界与两种正则化参数之间的统一 Cauchy 估计，而不是对无界原关系直接调用常微分方程存在定理。

## 147.1 Yosida 近似的全局常微分方程

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 为极大单调关系，记 $D(A)=\{x:A x\ne\varnothing\}$。第139、140章建立了
$$
J_\lambda=(I+\lambda A)^{-1},\quad A_\lambda=(I-J_\lambda)/\lambda,\quad
A_\lambda x\in A(J_\lambda x),\quad J_\lambda x=x-\lambda A_\lambda x
$$
对每个 $\lambda>0$ 和 $x\in H$ 成立；$J_\lambda$ 坚定非扩张，$A_\lambda$ 单值、单调、全局 $1/\lambda$-Lipschitz。特别对 $x\in D(A),a\in A x$，与图上的 $(J_\lambda x,A_\lambda x)$ 作单调比较，
$$
\langle A_\lambda x-a,J_\lambda x-x\rangle
=-\lambda\langle A_\lambda x-a,A_\lambda x\rangle\ge0,
$$
所以 $\|A_\lambda x\|\le\|a\|$。

考虑正则化初值问题
$$
u_\lambda'(t)=-A_\lambda u_\lambda(t),\qquad u_\lambda(0)=x.
$$
由于右端全局 Lipschitz，Hilbert 空间的 Picard 迭代构造唯一全时间的 $C^1$ 解：可以在长度小于 Lipschitz 常数倒数的时间段中用 Banach 不动点定理，逐段接续得到任意有限时间的解。记 $S_\lambda(t)x=u_\lambda(t)$。自治与唯一性给 $S_\lambda(t+s)=S_\lambda(t)S_\lambda(s)$，$S_\lambda(0)=I$。由单调性，
$$
\frac12\frac d{dt}\|S_\lambda(t)x-S_\lambda(t)y\|^2
=-\langle A_\lambda S_\lambda(t)x-A_\lambda S_\lambda(t)y,S_\lambda(t)x-S_\lambda(t)y\rangle\le0 .
$$
因此 $S_\lambda(t)$ 为收缩映射。

单个正则化流的速度也不会增长。对 $t,h\ge0$，半群及收缩性给
$$
\|S_\lambda(t+h)x-S_\lambda(t)x\|
\le\|S_\lambda(h)x-x\|.
$$
除以 $h$，令正 $h\downarrow0$，得到
$$
\|A_\lambda S_\lambda(t)x\|\le\|A_\lambda x\|.
$$
若初点 $x\in D(A)$，取任意 $a\in A x$ 并令 $M=\|a\|$，于是所有时间与所有 $\lambda>0$ 的速度统一不超过 $M$。

## 147.2 两种正则化参数的 Cauchy 估计

固定 $x\in D(A)$，取参数 $\lambda,\mu>0$，记 $u_\lambda=S_\lambda(\cdot)x,\ u_\mu=S_\mu(\cdot)x$，以及 $p=A_\lambda u_\lambda,\ q=A_\mu u_\mu$。两组图元素为 $(u_\lambda-\lambda p,p)$、$(u_\mu-\mu q,q)$，由原关系的单调性，
$$
\langle p-q,u_\lambda-u_\mu\rangle
\ge\langle p-q,\lambda p-\mu q\rangle
=\lambda\|p\|^2+\mu\|q\|^2-(\lambda+\mu)\langle p,q\rangle .
$$
由上节 $\|p\|,\|q\|\le M$，右侧至少为 $-(\lambda+\mu)M^2$。又
$$
\frac12\frac d{dt}\|u_\lambda-u_\mu\|^2
=-\langle u_\lambda-u_\mu,p-q\rangle
\le(\lambda+\mu)M^2.
$$
初值相同，积分得到
$$
\boxed{\|S_\lambda(t)x-S_\mu(t)x\|\le M\sqrt{2t(\lambda+\mu)}.}
$$
所以在每个紧时间区间，正则化轨道一致 Cauchy，存在连续极限 $S(t)x$。令 $\mu\downarrow0$ 还直接获得近似误差界
$$
\|S_\lambda(t)x-S(t)x\|\le M\sqrt{2t\lambda}.
$$
并且 $S(t)x$ 关于时间为 $M$-Lipschitz 连续。因 $J_\lambda u_\lambda(t)\in D(A)$ 且 $\|J_\lambda u_\lambda(t)-u_\lambda(t)\|\le\lambda M$，极限值属于 $\overline{D(A)}$。

## 147.3 从正则化轨道得到原包含的强解

要识别极限为真实演化，必须处理原关系的多值与弱闭性。固定 $T>0$，$p_\lambda=A_\lambda u_\lambda$ 在 Bochner 空间 $L^2(0,T;H)$ 有界，取 $\lambda_j\downarrow0$ 子列使 $p_{\lambda_j}\rightharpoonup p$ 于该 Hilbert 空间。由轨道一致收敛及 $u_{\lambda_j}'=-p_{\lambda_j}$，分布求导得 $u'=-p$，其中 $u=S(\cdot)x$。$u$ 为 $M$-Lipschitz（也可通过 $L^2$ 弱极限归属闭凸集合 $\{v:\|v(t)\|\le M\ {\rm a.e.}\}$ 得速度界），因而绝对连续。

记 $v_j=u_{\lambda_j}-\lambda_j p_{\lambda_j}$，则 $v_j\to u$ 于 $L^2$，且 $p_{\lambda_j}(t)\in A(v_j(t))$。为了从这些图元素的强弱收敛推出极限图关系，不需要对不可数多个常图点分别剔除零测集。用实际依赖于时间的测试图元素
$$
z(t)=J_1(u(t)+p(t)),\qquad b(t)=u(t)+p(t)-z(t)\in A(z(t)).
$$
它们 Bochner 可测且在 $L^2$：预解 Lipschitz，$u,p\in L^2$，时间区间有限。对每个 $j$ 由单调性积分得
$$
\int_0^T\langle v_j-z,p_{\lambda_j}-b\rangle dt\ge0.
$$
第一项强收敛、第二项弱收敛，故极限给 $\int\langle u-z,p-b\rangle\ge0$。可是 $p-b=z-u$，所以该积分恰为 $-\|u-z\|_{L^2}^2$。必有 $u=z$ 几乎处处，由定义 $p=b\in A u$ 几乎处处。这就严格证明
$$
u'(t)+A u(t)\ni0\quad\text{a.e. }t,\qquad u(0)=x .
$$
这种绝对连续、满足包含几乎处处的解称为强解。

任意两条有相同初点的绝对连续强解 $u,v$，由 $-u'\in Au,-v'\in Av$ 与单调性，$\tfrac12(\|u-v\|^2)'=-\langle u-v,(-u')-(-v')\rangle\le0$ 几乎处处。积分得唯一性，也给不同初点的收缩不等式。若 $A$ 为 $\alpha$-强单调关系（$\alpha>0$），同理导数至多 $-2\alpha\|u-v\|^2$，用积分因子得
$$
\|S(t)x-S(t)y\|\le e^{-\alpha t}\|x-y\|\quad(x,y\in D(A)).
$$
不需要原关系是可微映射。

## 147.4 延拓到定义域闭包与半群律

记 $X=\overline{D(A)}$。第2节只直接控制初点在定义域的情形。对一般 $x\in X$，取 $x_m\in D(A)$、$x_m\to x$。由 $S_\lambda$ 的收缩性，对 $0\le t\le T$，
$$
\|S_\lambda(t)x-S_\mu(t)x\|
\le2\|x-x_m\|+\|S_\lambda(t)x_m-S_\mu(t)x_m\|.
$$
先选 $m$ 充分大，再令 $\lambda,\mu$ 趋零，得一致 Cauchy 性。因此 $S(t)x$ 在紧时间区间对所有 $x\in X$ 都有定义，为连续轨道，$S(0)x=x$。由极限及收缩性，$S(t)$ 为收缩；又 $S(t)x_m\in X$ 且收敛到 $S(t)x$，故值域在 $X$。

证明半群律时，不能假定 $S_\lambda(s)x$ 本身在 $X$。但 $S_\lambda(t)$ 在全 Hilbert 空间定义且收缩，所以
$$
\begin{aligned}
\|S_\lambda(t)S_\lambda(s)x-S(t)S(s)x\|
&\le\|S_\lambda(s)x-S(s)x\|\\
&\quad+\|S_\lambda(t)S(s)x-S(t)S(s)x\|\to0.
\end{aligned}
$$
左侧首项组合等于 $S_\lambda(t+s)x$，取极限得到 $S(t+s)=S(t)S(s)$。强单调时的指数收缩也由定义域初点稠密推广至 $X$。本节对一般 $X$ 初点只证明连续收缩半群（又称延拓解）；不从定义直接宣称它在初时刻具有有界速度，或对所有时间属于 $D(A)$。

例如 $H=\mathbb R$、$A=\partial|x|$，当 $x\ne0$ 时 $Ax=\{\operatorname{sgn}x\}$，当 $x=0$ 时为 $[-1,1]$。其流为
$$
S(t)x=\operatorname{sgn}(x)\max(|x|-t,0).
$$
直接核对除进入零点的时刻外，衰减段速度为 $-\operatorname{sgn}x$、停住时速度零，故为强解；唯一性保证与 Yosida 极限相同。这个例子包含有限时间到达停滞态的非光滑演化，而一般 Bounded Lipschitz 线性向量场不会产生这种图关系。

## 习题

<div data-mb-exercise="ch147-ex01">

证明 Yosida 正则化的全局流、收缩性与速度不增，特别在初值属于 $D(A)$ 时获得统一速度界。

</div>
<div data-mb-exercise="ch147-ex02">

从原关系图上的单调性证明两种正则化流的统一 Cauchy 估计，并给出单参数相对极限的误差界。

</div>
<div data-mb-exercise="ch147-ex03">

证明正则化极限是强包含解，使用依赖时间的预解图测试处理图关系传递，并给出唯一性。

</div>
<div data-mb-exercise="ch147-ex04">

把半群延拓至 $\overline{D(A)}$ 并证明半群律；若原关系强单调，证明指数收缩。

</div>
<div data-mb-exercise="ch147-ex05">

求 $\partial|x|$ 的一维流，推导其 Yosida 近似的显式公式并核对有限时间到达零点的极限。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十七章)
