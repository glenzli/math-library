# 第五十八章　上下解怎样围出半线性椭圆方程的极小解

线性 Dirichlet 问题的右端给定后，可以通过 Lax–Milgram 定理直接求出弱解。若右端本身依赖于未知的函数，单纯调用线性理论还不能解决问题。一个有效思路是先找到两个彼此有序的候选函数，使真正的方程在上、下两个函数处分别具有相反方向的不等式；再恰当地加入一个零阶线性项，使每轮线性求解保持次序。这样得到的不只是存在性，而且能准确指出在给定上下解之间所构造的是哪个极端解，并分辨什么时候可以保证唯一性。

## 58.1 弱上下解和移位比较原理

设 $\Omega\subset\mathbb R^d$ 是有界 Lipschitz 域，考虑零 Dirichlet 边界问题
$$
 -\Delta u=F(x,u),\qquad u|_{\partial\Omega}=0.
$$
以下在实函数空间中讨论。假设 $F(x,t)$ 对每个 $t$ 关于 $x$ 可测，并存在实区间 $[a,b]$ 包含零及下面两个函数的本质值域，使 $F(x,\cdot)$ 在此区间对几乎处处 $x$ 都具有统一 Lipschitz 常数 $M\ge0$。再假设 $F(\cdot,0)\in L^2(\Omega)$。这些条件保证在该有界值域中代入可测函数后右端平方可积。

称 $\underline u,\overline u\in H^1(\Omega)\cap L^\infty(\Omega)$ 为有序弱下解、上解，若 $\underline u\le\overline u$ 几乎处处，边界迹满足 $\underline u|_{\partial\Omega}\le0\le\overline u|_{\partial\Omega}$，并且对每个非负 $\phi\in H^1_0(\Omega)$，
$$
 \int_\Omega\nabla\underline u\cdot\nabla\phi
 \le\int_\Omega F(x,\underline u)\phi,\qquad
 \int_\Omega\nabla\overline u\cdot\nabla\phi
 \ge\int_\Omega F(x,\overline u)\phi .
$$
下解和上解本身不必具有齐次边界值，只需在边界正确的一侧。最终目标则是一个具有零边界迹的常规弱解。

**引理 58.1（线性比较）**　固定 $c\ge0$。若 $v,w\in H^1(\Omega)$，迹满足 $v|_{\partial\Omega}\le w|_{\partial\Omega}$，并对所有非负 $\phi\in H^1_0(\Omega)$，
$$
 \int_\Omega\nabla(v-w)\cdot\nabla\phi+
 c\int_\Omega(v-w)\phi\le0 ,
$$
则 $v\le w$ 几乎处处。

**证明。** 令 $\phi=(v-w)_+=\max(v-w,0)$。Sobolev 截断性质和迹不等式保证 $\phi\in H^1_0$，且 $\nabla\phi=\mathbf1_{\{v>w\}}\nabla(v-w)$ 几乎处处。代入即得
$$
 \|\nabla\phi\|_2^2+c\|\phi\|_2^2\le0.
$$
两项非负，从而 $\|\nabla\phi\|_2=0$。由 Poincaré 不等式 $\phi=0$，故结论成立。证毕。

利用 $M$ 的 Lipschitz 条件，定义修正右端
$$
 G(x,t)=F(x,t)+Mt .
$$
若 $s<t$，则 $F(x,t)-F(x,s)\ge-M(t-s)$，所以 $G(x,\cdot)$ 在 $[a,b]$ 非减，且其 Lipschitz 常数不超过 $2M$。这个线性项同时加到方程两侧，不会改变原问题，却会使迭代保持次序。

## 58.2 由下解出发的单调序列

对值域位于上下解之间的可测函数 $v$，定义 $S(v)$ 为满足
$$
 -\Delta S(v)+M S(v)=G(x,v),\qquad S(v)\in H^1_0(\Omega)
$$
的弱解。第十一章的 Lax–Milgram 定理与 Poincaré 不等式给出唯一解，因为双线性形式 $\int\nabla u\cdot\nabla\phi+M\int u\phi$ 连续且强制。

**命题 58.2（区间不变和保序）**　当 $\underline u\le v\le w\le\overline u$ 时，
$$
 \underline u\le S(v)\le S(w)\le\overline u .
$$

**证明。** 由下解不等式，
$$
 (-\Delta+M)\underline u\le G(x,\underline u)\le G(x,v)
 =(-\Delta+M)S(v),
$$
且下解迹不大于 $S(v)$ 的零迹；引理 58.1 得 $\underline u\le S(v)$。保序关系由 $G(x,v)\le G(x,w)$ 和两份线性解的同边界值同样推出。上解给出 $(-\Delta+M)S(w)=G(x,w)\le G(x,\overline u)\le(-\Delta+M)\overline u$，连同迹条件又得最后一个不等式。证毕。

**定理 58.3（区间内的极小和极大弱解）**　若存在上述上下解，则方程在它们之间至少有一个弱解，事实上有一个点态次序意义下的极小弱解 $u_*$ 和极大弱解 $u^*$。具体地，
$$
 u_0=\underline u,\quad u_{n+1}=S(u_n),
 \qquad
 v_0=\overline u,\quad v_{n+1}=S(v_n)
$$
分别递增、递减，并在 $L^2$ 中收敛，在第一步以后还在 $H^1_0$ 中强收敛。极限满足
$$
 \underline u\le u_*\le w\le u^*\le\overline u
$$
对每个落在这个区间内的弱解 $w$ 成立。

**证明。** 命题 58.2 先给出 $\underline u\le u_1\le v_1\le\overline u$，再递推得所有层保持同一顺序，且两列分别单调。因上下解有界，单调点态极限存在，支配收敛给出 $u_n\to u_*$、$v_n\to u^*$ 于 $L^2$。

不能只凭点态收敛就把弱方程中的梯度项取极限。由 $G$ 的 Lipschitz 条件，$G(x,u_n)\to G(x,u_*)$ 于 $L^2$。设 $w_*=S(u_*)$，将两份线性弱方程相减并取测试函数 $u_{n+1}-w_*$，由 Poincaré 不等式得
$$
 \|\nabla(u_{n+1}-w_*)\|_2
 \le C_P\|G(x,u_n)-G(x,u_*)\|_2.
$$
故 $u_{n+1}\to w_*$ 于 $H^1_0$，尤其 $L^2$，从而 $w_*=u_*$。由不动点方程得到 $u_*$ 的原半线性弱方程。同理处理 $v_n$。若 $w$ 是任一位于上下解之间的弱解，则 $w=S(w)$。从 $u_0\le w\le v_0$ 开始保序递推，得 $u_n\le w\le v_n$，取极限即得极端次序。证毕。

这里的极小与极大是函数的几乎处处序，而不是某个能量泛函的极小值。若有多个弱解，两个迭代极限可以不同。

## 58.3 谱间隙给出的唯一性

设 $\lambda_1>0$ 是 Dirichlet Laplacian 的第一变分特征值，
$$
 \lambda_1=\inf_{h\in H^1_0,\ h\ne0}
       \frac{\int_\Omega|\nabla h|^2}{\int_\Omega|h|^2}.
$$
在本章有界域条件下，Poincaré 不等式保证它严格正。

**命题 58.4（一个唯一性充分条件）**　若在上下解值域中有单侧斜率界
$$
 (F(x,s)-F(x,t))(s-t)\le L|s-t|^2
 \quad\text{且 }L<\lambda_1,
$$
则此区间内的弱解至多一个，定理 58.3 的两个极限相同。

**证明。** 取两解的差 $h=u-v\in H^1_0$ 并用 $h$ 作差方程测试，得到
$$
 \|\nabla h\|_2^2
 =\int_\Omega(F(x,u)-F(x,v))h
 \le L\|h\|_2^2.
$$
而第一特征值定义给出反向下界 $\|\nabla h\|_2^2\ge\lambda_1\|h\|_2^2$，于是 $h=0$。证毕。

例如在区间 $(-1,1)$ 考虑 $F(x,t)=\lambda e^t$，其中 $\lambda>0$。零函数是下解；取 $\overline u=A(1-x^2)$，$A>0$，它的边界值为零，且 $-\overline u''=2A$，因此只要 $\lambda e^A\le2A$ 就是上解。这给出了 $\lambda\le2/e$ 时必有非负解的充分判据，然而它未必是精确的存在阈值。下一章将把这个例子完整求解。

## 习题

<div data-mb-exercise="ch58-ex01">

**58.1** 证明引理 58.1 在 $c=0$ 时仍成立，并解释为何边界迹条件不可直接去掉。

</div>

<div data-mb-exercise="ch58-ex02">

**58.2** 在 $(-1,1)$ 上令 $F(x,t)\equiv2$，取下解零、上解 $2(1-x^2)$。用 $M=0$ 写出第一次单调迭代，求极小、极大解。

</div>

<div data-mb-exercise="ch58-ex03">

**58.3** 对 $F(x,t)=\lambda e^t$，在 $A>0$ 中最大化上解判据 $\lambda\le2Ae^{-A}$，并说明所得只是存在性充分条件。

</div>

<div data-mb-exercise="ch58-ex04">

**58.4** 对 $F(x,t)=a t+b$，在 $(-1,1)$ 上求命题 58.4 给出的唯一性斜率条件。该条件是否要求 $a$ 的绝对值小于第一特征值？

</div>

<div data-mb-exercise="ch58-ex05">

**58.5** 设 $0\le\lambda_1\le\lambda_2$，对于两个右端 $F_i(x,t)=\lambda_i e^t$，存在共同的有序非负上下解。证明由同一个下解构造出的两个极小解满足 $u_{*,1}\le u_{*,2}$。

</div>

[本章习题解答](SOLUTIONS.md#第五十八章)
